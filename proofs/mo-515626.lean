import OMAStatements.S_mo_515626

namespace OMA.MultiplicityProof

open Filter PowerSeries Function Nat Finset Polynomial

private abbrev Series := PowerSeries ℚ

private noncomputable def delta : Series := 1 - PowerSeries.X

private def geometric : Series := PowerSeries.mk fun _ => 1

private lemma coeff_delta_succ (F : Series) (n : ℕ) :
    coeff (n + 1) (delta * F) = coeff (n + 1) F - coeff n F := by
  rw [mul_comm delta F, delta, mul_sub, mul_one, map_sub, coeff_succ_mul_X]

private lemma delta_geometric : delta * geometric = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [mul_comm delta geometric, delta, mul_sub, mul_one, map_sub, coeff_zero_mul_X]
    simp [geometric, coeff_one]
  | succ n =>
    rw [coeff_delta_succ]
    simp [geometric, coeff_one]

private lemma coeff_geometric_mul (F : Series) (n : ℕ) :
    coeff n (geometric * F) = ∑ i ∈ Finset.range (n + 1), coeff i F := by
  rw [mul_comm, PowerSeries.coeff_mul,
    sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i F * coeff j geometric)]
  simp [geometric]

private lemma coeff_delta_pow (F : Series) (d k : ℕ) :
    coeff (k + d) (delta ^ d * F) =
      (fwdDiff 1)^[d] (fun n => coeff n F) k := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, pow_succ', mul_assoc, coeff_delta_succ,
      Function.iterate_succ_apply', fwdDiff]
    rw [show k + d + 1 = k + 1 + d by omega, ih, ih]

private lemma diff_eval (P : Polynomial ℚ) (F : Series) {N : ℕ}
    (h : ∀ k ≥ N, coeff k F = P.eval (k : ℚ)) (d : ℕ) :
    ∀ k ≥ N, (fwdDiff 1)^[d] (fun n => coeff n F) k =
      (fwdDiff 1)^[d] (fun x => P.eval x) (k : ℚ) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    intro k hk
    simp only [iterate_succ_apply', fwdDiff]
    rw [ih (k + 1) (by omega), ih k hk, cast_add, cast_one]

private lemma normalize (P : Polynomial ℚ) (F : Series)
    (h : ∀ᶠ k : ℕ in atTop, P.eval (k : ℚ) =
      ∑ i ∈ range (k + 1), coeff i F) :
    ∃ U : Polynomial ℚ, (U : Series) = delta ^ P.natDegree * F ∧
      U.eval 1 = OMA.S_mo_515626.multiplicity P := by
  let Z := delta ^ P.natDegree * (geometric * F)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hc : ∀ k ≥ N + P.natDegree,
      coeff k Z = OMA.S_mo_515626.multiplicity P := by
    intro k hk
    have hs : k - P.natDegree + P.natDegree = k := by omega
    change coeff k (delta ^ P.natDegree * (geometric * F)) = _
    rw [← hs, coeff_delta_pow,
      diff_eval P (geometric * F) (fun n hn => (coeff_geometric_mul F n).trans (hN n hn).symm)
        P.natDegree (k - P.natDegree) (by omega)]
    rw [P.fwdDiff_iter_degree_eq_factorial]
    simp [OMA.S_mo_515626.multiplicity, mul_comm]
  let U := trunc (N + P.natDegree + 1) (delta * Z)
  have hU : (U : Series) = delta * Z := by
    apply PowerSeries.ext
    intro k
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · rfl
    · obtain ⟨j, rfl⟩ := exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [coeff_delta_succ, hc (j + 1) (by omega), hc j (by omega), sub_self]
  have hg : geometric * (U : Series) = Z := by
    rw [hU, ← mul_assoc, mul_comm geometric delta, delta_geometric, one_mul]
  refine ⟨U, ?_, ?_⟩
  · rw [hU]
    calc
      delta * Z = delta ^ P.natDegree * ((delta * geometric) * F) := by dsimp [Z]; ring
      _ = delta ^ P.natDegree * F := by rw [delta_geometric, one_mul]
  · let k := max U.natDegree (N + P.natDegree)
    have hd : U.natDegree < k + 1 := by dsimp [k]; omega
    have hl : N + P.natDegree ≤ k := le_max_right _ _
    calc
      U.eval 1 = ∑ i ∈ range (k + 1), coeff i (U : Series) := by
        rw [eval_eq_sum_range' hd]
        simp [Polynomial.coeff_coe]
      _ = coeff k (geometric * (U : Series)) := (coeff_geometric_mul _ _).symm
      _ = OMA.S_mo_515626.multiplicity P := by rw [hg, hc k hl]

private lemma order_le (F : Series) (U V : Polynomial ℚ) (m n : ℕ)
    (hU : (U : Series) = delta ^ m * F) (hV : (V : Series) = delta ^ n * F)
    (hne : V.eval 1 ≠ 0) : n ≤ m := by
  by_contra! hlt
  have hn : n = n - m + m := by omega
  have hp : V = (1 - Polynomial.X) ^ (n - m) * U := by
    apply Polynomial.coe_injective
    push_cast
    rw [hU, hV, ← delta, ← mul_assoc, ← pow_add]
    exact congrArg (fun e => delta ^ e * F) hn
  apply hne
  rw [hp, eval_mul, eval_pow, eval_sub,
    eval_one, eval_X, sub_self, zero_pow (by omega), zero_mul]

private lemma multiplicity_ne_zero (P : Polynomial ℚ) (hp : P ≠ 0) :
    OMA.S_mo_515626.multiplicity P ≠ 0 := by
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (factorial_ne_zero _))
    (Polynomial.leadingCoeff_ne_zero.mpr hp)

end OMA.MultiplicityProof

open Filter OMA.MultiplicityProof

theorem OMA.solution : type_of% @OMA.S_mo_515626.main := by
  intro a b P Q R hP hQ hR hPa hQb hRab
  let A : Series := PowerSeries.mk a
  let B : Series := PowerSeries.mk b
  obtain ⟨U, hU, hUe⟩ := normalize P A (by simpa [A] using hPa)
  obtain ⟨V, hV, hVe⟩ := normalize Q B (by simpa [B] using hQb)
  obtain ⟨W, hW, hWe⟩ := normalize R (A * B) (by
    filter_upwards [hRab] with k hk
    simpa [PowerSeries.coeff_mul, A, B] using hk)
  have hUV : ((U * V : Polynomial ℚ) : Series) =
      delta ^ (P.natDegree + Q.natDegree) * (A * B) := by
    rw [coe_mul, hU, hV, pow_add]
    ring
  have hw : W.eval 1 ≠ 0 := hWe ▸ multiplicity_ne_zero R hR
  have hu : (U * V).eval 1 ≠ 0 := by
    rw [eval_mul, hUe, hVe]
    exact mul_ne_zero (multiplicity_ne_zero P hP) (multiplicity_ne_zero Q hQ)
  have hd : R.natDegree = P.natDegree + Q.natDegree :=
    le_antisymm (order_le (A * B) (U * V) W _ _ hUV hW hw)
      (order_le (A * B) W (U * V) _ _ hW hUV hu)
  have e : W = U * V := by
    apply Polynomial.coe_injective
    rw [hW, hd, hUV]
  exact ⟨hd, by rw [← hWe, e, eval_mul, hUe, hVe]⟩
