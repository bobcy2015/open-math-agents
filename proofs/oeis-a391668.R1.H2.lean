import OMAReductions.R_oeis_a391668_R1

/-! A finite simultaneous-approximation bound for the least missing prime of a block. -/

namespace A391668PrimeBlocks

open OMA.S_oeis_a391668 Nat Real

private theorem T_spec (n k : ℕ) :
    2 ≤ T n k ∧ ∀ j ∈ Finset.Icc (n+1) (n+k), (T n k).Coprime j := by
  let S := {m : ℕ | 2 ≤ m ∧ ∀ j ∈ Finset.Icc (n+1) (n+k), m.Coprime j}
  change sInf S ∈ S
  apply sInf_mem
  obtain ⟨p, hbig, hp⟩ := exists_infinite_primes (n+k+1)
  refine ⟨p, hp.two_le, fun j hj => ?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hj' := Finset.mem_Icc.mp hj
  have := le_of_dvd (show 0 < j by omega) h
  omega

theorem lt_T_of_prime_cover (n k Y : ℕ)
    (cover : ∀ p ≤ Y, p.Prime → ∃ j ∈ Finset.Icc (n+1) (n+k), p ∣ j) :
    Y < T n k := by
  obtain ⟨ht, hc⟩ := T_spec n k
  by_contra! h
  let p := (T n k).minFac
  have hp : p.Prime := minFac_prime (by omega)
  have hd : p ∣ T n k := minFac_dvd _
  obtain ⟨j, hj, hdj⟩ := cover p ((minFac_le (by omega)).trans h) hp
  exact hp.dvd_iff_not_coprime.mp hdj ((hc j hj).coprime_dvd_left hd)

private theorem close_multiples {a b m p h : ℕ} (hab : a < b) (_hp : 0 < p)
    (hh : 0 < h) (hm : h ≤ m)
    (heq : ((m*b)%p)/h = ((m*a)%p)/h) :
    ∃ j ∈ Finset.Icc ((b-a)*m-h+1) ((b-a)*m-h+2*h), p ∣ j := by
  let j := p*((m*b)/p-(m*a)/p)
  refine ⟨j, ?_, ⟨_, rfl⟩⟩
  have hau : m*a ≤ m*b := mul_le_mul_left _ hab.le
  have hdiv := div_le_div_right hau (c := p)
  have hj : j + p*((m*a)/p) = p*((m*b)/p) := by
    dsimp [j]
    rw [← mul_add, sub_add_cancel hdiv]
  have ha := div_add_mod (m*a) p
  have hb := div_add_mod (m*b) p
  have hra := div_add_mod ((m*a)%p) h
  have hrb := div_add_mod ((m*b)%p) h
  rw [heq] at hrb
  have ha' := mod_lt ((m*a)%p) hh
  have hb' := mod_lt ((m*b)%p) hh
  have hprod : (b-a)*m + m*a = m*b := by
    rw [mul_comm (b-a), ← mul_add, sub_add_cancel hab.le]
  have hspace : h ≤ (b-a)*m :=
    hm.trans (le_mul_of_pos_left m (by omega))
  exact Finset.mem_Icc.mpr (by omega)

theorem bounded_block (h Q m Y : ℕ) (hh : 0 < h) (hm : h ≤ m) (hY : Y < Q*h) :
    ∃ t, 0 < t ∧ t ≤ Q^(primesLE Y).card ∧
      Y < T (t*m-h) (2*h) := by
  classical
  let S := primesLE Y
  let D := Q^S.card
  let box (i : Fin (D+1)) (p : S) : Fin Q :=
    ⟨((m*i.val)%p.val)/h, by
      have hprime := Nat.mem_primesLE.mp p.property
      exact (div_lt_iff_lt_mul hh).mpr
        ((mod_lt _ hprime.2.pos).trans (lt_of_le_of_lt hprime.1 hY))⟩
  obtain ⟨a,b,hab,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box
    (by simp [D])
  have ordered (a b : Fin (D+1)) (hab : a < b) (heq : box a = box b) :
      ∃ t, 0 < t ∧ t ≤ Q^(primesLE Y).card ∧ Y < T (t*m-h) (2*h) := by
    refine ⟨b.val-a.val, by exact sub_pos_of_lt hab, by dsimp [D,S] at *; omega, ?_⟩
    apply lt_T_of_prime_cover
    intro p hpy hp
    let pt : S := ⟨p, Nat.mem_primesLE.mpr ⟨hpy,hp⟩⟩
    exact close_multiples hab hp.pos hh hm
      (congrArg Fin.val (congrFun heq.symm pt))
  rcases lt_or_gt_of_ne hab with hl|hl
  · exact ordered _ _ hl heq
  · exact ordered _ _ hl heq.symm

open Filter

private theorem eventually_small_card (C Q : ℕ) (hC : 0 < C) :
    ∀ᶠ h : ℕ in atTop,
      ((primesLE (C*h)).card : ℝ) * log Q ≤ h := by
  have coarse := Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one
  obtain ⟨B,hB⟩ := (eventually_atTop.mp coarse)
  have large : Tendsto (fun h : ℕ => (C:ℝ)*h) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by exact_mod_cast hC)).mpr tendsto_natCast_atTop_atTop
  filter_upwards [large.eventually_ge_atTop B,
      (Real.tendsto_log_atTop.comp large).eventually_ge_atTop
        ((log 4+1)*(C:ℝ)*log Q + 1)] with h hbound hlog
  have hpi := hB ((C:ℝ)*h) hbound
  have hfloor : ⌊(C:ℝ)*h⌋₊ = C*h := by
    rw [← cast_mul, floor_natCast]
  rw [hfloor] at hpi
  rw [primesLE_card_eq_primeCounting]
  have hq : 0 ≤ log Q := by
    by_cases hq : Q = 0
    · simp [hq]
    · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq)
  have hfour : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hprod : 0 ≤ (log 4+1)*(C:ℝ)*log Q := by positivity
  change _ ≤ log ((C:ℝ)*h) at hlog
  have hpos : 0 < log ((C:ℝ)*h) := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right hpi hq)
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  calc
    (log 4 + 1) * (C * h) * log Q
      = (h:ℝ) * ((log 4+1)*(C:ℝ)*log Q) := by ring
    _ ≤ h * log ((C:ℝ)*h) := by gcongr; linarith

theorem frequently_large (L : ℕ) (hL : 0 < L) :
    ∃ᶠ n : ℕ in atTop, (L : ℝ)*log n ≤ (T n ⌊log n⌋₊ : ℝ) := by
  let C := 10*L
  let Q := C+1
  have hC : 0 < C := by dsimp [C]; omega
  have hQ : 0 < Q := by dsimp [Q]; omega
  have ev := eventually_small_card C Q hC
  rw [frequently_atTop]
  intro N
  obtain ⟨W, hw⟩ := eventually_atTop.mp ev
  let h := max (max N 1) W
  have hN : N ≤ h := (le_max_left N 1).trans (le_max_left _ W)
  have hh : 1 ≤ h := (le_max_right N 1).trans (le_max_left _ W)
  have hcard := hw h (le_max_right _ W)
  let m := 2^(8*h)
  have hpow : h ≤ 2^(4*h) := by
    have : 4*h < 2^(4*h) := lt_two_pow_self
    omega
  have hpow2 : 2^(4*h)+h ≤ m := by
    dsimp [m]
    rw [show 8*h = 4*h+4*h by omega, pow_add]
    have hone : 2 ≤ 2^(4*h) := by
      exact le_trans (by decide : 2 ≤ 2^1) (pow_le_pow_right (by decide) (by omega))
    nlinarith
  obtain ⟨t,ht,hD,hcover⟩ := bounded_block h Q m (C*h) (by omega) (by omega)
    (by dsimp [Q]; nlinarith)
  let n := t*m-h
  have hmul : m ≤ t*m := le_mul_of_pos_left m ht
  have hn : 2^(4*h) ≤ n := by dsimp [n]; omega
  have hn' : n ≤ Q^(primesLE (C*h)).card*m := by
    exact (sub_le _ _).trans (mul_le_mul_right _ hD)
  have hu := log_le_log (show 0 < (n:ℝ) by exact_mod_cast lt_of_lt_of_le (by positivity) hn)
    (show (n:ℝ) ≤ Q^(primesLE (C*h)).card*m by exact_mod_cast hn')
  have hl := log_le_log (show (0:ℝ) < 2^(4*h) by positivity)
    (show (2:ℝ)^(4*h) ≤ n by exact_mod_cast hn)
  have hmr : (m:ℝ) = 2^(8*h) := by simp [m]
  rw [hmr, log_mul (by positivity) (by positivity), log_pow, log_pow] at hu
  rw [log_pow] at hl
  push_cast at hu hl
  have hlg : (2*h : ℕ) ≤ ⌊log n⌋₊ := by
    apply le_floor
    push_cast
    nlinarith [log_two_gt_d9]
  have hcov' : C*h < T n ⌊log n⌋₊ := by
    apply lt_of_lt_of_le hcover
    apply sInf_le
    obtain ⟨ha,hb⟩ := T_spec n ⌊log n⌋₊
    refine ⟨ha, fun j hj => hb j ?_⟩
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (add_le_add_left hlg n)⟩
  refine ⟨n,hN.trans (hpow.trans hn), ?_⟩
  apply le_trans _ (by exact_mod_cast hcov'.le : (C*h : ℕ) ≤ (T n ⌊log n⌋₊ : ℝ))
  have hupper : log n ≤ 10*h := by nlinarith [log_two_lt_d9]
  simpa [C, cast_mul, mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left hupper (cast_nonneg L)

end A391668PrimeBlocks

theorem OMA.solution : OMA.R_oeis_a391668_R1.H2 :=
  A391668PrimeBlocks.frequently_large
