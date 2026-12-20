import OMAStatements.S_oeis_a088862

open Finset OMA.S_oeis_a088862 Function Nat Real

private theorem good_prime (n : ℕ) :
    ∃ p : Primes, ∀ d ≤ n, ∀ t : ℕ, 2 ^ t ≤ (p : ℕ) ^ d → 2 ^ t ≤ ((p : ℕ) - 1) ^ d := by
  classical
  by_contra! h
  choose d hd t hlo hhi using h
  let root (d t : ℕ) := sInf {q : ℕ | 2 ^ t ≤ q ^ d}
  have hr (p : Primes) : root (d p) (t p) = (p : ℕ) := IsLeast.csInf_eq
    ⟨hlo p, fun q hq => by
      by_contra! hh
      exact (not_lt_of_ge hq) ((pow_le_pow_left (by omega : q ≤ (p : ℕ) - 1) _).trans_lt (hhi p))⟩
  let f (p : Primes) : Fin (n + 1) × ℕ := (⟨d p, lt_succ_of_le (hd p)⟩, t p)
  have hf : Injective f := by
    intro p q he
    apply Subtype.ext
    have h1 : d p = d q := congrArg (fun x : Fin (n + 1) × ℕ => x.1.val) he
    have h2 : t p = t q := congrArg Prod.snd he
    rw [← hr p, ← hr q, h1, h2]
  let L := n + 1
  let c : ℝ := (L : ℝ)⁻¹
  let s : ℝ := ((2 : ℝ) ^ c)⁻¹
  let w (x : Fin (n + 1) × ℕ) : ℝ := s ^ x.2
  have hc : 0 < c := by dsimp [c, L]; positivity
  have hs : ‖s‖ < 1 := by
    rw [norm_eq_abs, abs_of_nonneg (by dsimp [s]; positivity)]
    exact inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num) hc)
  have hw : Summable w := (summable_prod_of_nonneg (fun x => by dsimp [w, s]; positivity)).2
    ⟨fun _ => summable_geometric_of_norm_lt_one hs, (hasSum_fintype _).summable⟩
  apply Nat.Primes.not_summable_one_div
  refine (hw.comp_injective hf).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
  have hnat := (hlo p).trans (pow_le_pow_right p.prop.pos (show d p ≤ L from (hd p).trans (le_succ _)))
  have hR : (2 : ℝ) ^ t p ≤ (p : ℝ) ^ L := by exact_mod_cast hnat
  have hLc : (L : ℝ) * c = 1 := mul_inv_cancel₀ (by dsimp [L]; positivity)
  have he := rpow_le_rpow (by positivity) hR hc.le
  rw [← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm ((t p : ℕ) : ℝ) c,
    rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← rpow_natCast_mul (by positivity : 0 ≤ (p : ℝ)), hLc, rpow_one] at he
  simpa [comp_def, w, f, s, one_div, inv_pow] using
    one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((2 : ℝ) ^ c) ^ t p) he

theorem OMA.solution : type_of% @OMA.S_oeis_a088862.main := by
  classical
  intro n
  obtain ⟨⟨p, hp⟩, hgap⟩ := good_prime n
  have hex : ∃ m, eligible n m := ⟨p ^ n, pow_pos hp.pos _, by simp [hp.primeFactorsList_pow], by
    intro a ha ha' b hb _ t hab
    obtain ⟨i, hi, rfl⟩ := (dvd_prime_pow hp).1 ha
    obtain ⟨j, hj, rfl⟩ := (dvd_prime_pow hp).1 hb
    have hij : i ≤ j := (pow_le_pow_iff_right hp.one_lt).1 (hab ▸ div_le_self _ _)
    obtain ⟨d, rfl⟩ := exists_eq_add_of_le hij
    cases d with
    | zero => simp
    | succ d =>
      have hpos : 0 < 2 ^ t := by positivity
      have h₁ := (le_div_iff_mul_le hpos).1 hab.ge
      have h₂ := (div_lt_iff_lt_mul hpos).1 (lt_succ_of_le hab.le)
      rw [pow_add] at h₁ h₂
      have hcut := hgap (d + 1) (by omega) t (le_of_mul_le_mul_left h₁ (pow_pos hp.pos _))
      have hi0 : i ≠ 0 := by rintro rfl; simp at ha'
      have hpi : p ≤ p ^ i := le_self_pow hi0 p
      have hstep : (p ^ i + 1) * (p - 1) ≤ p ^ i * p := by
        nlinarith [congrArg (p ^ i * ·) (sub_add_cancel hp.pos)]
      have hmul : (p ^ i + 1) * (p - 1) ^ (d + 1) ≤ p ^ i * p ^ (d + 1) := by
        simp only [pow_succ', ← mul_assoc]
        exact mul_le_mul hstep (pow_le_pow_left (sub_le _ _) _)
      exact False.elim (not_lt_of_ge ((mul_le_mul_left _ hcut).trans hmul) h₂)⟩
  exact ⟨find hex, find_spec hex, fun _ hm => find_min' hex hm⟩
