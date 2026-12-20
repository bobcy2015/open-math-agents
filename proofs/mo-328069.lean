import OMAStatements.S_mo_328069

open Function Nat Finset Real Complex

namespace OMA.P_mo_328069

/-- Binomial expansion of a power of a cosine into complex exponentials. -/
lemma cos_pow_expand (x : ℝ) (a : ℕ) :
    ((cos x ^ a : ℝ) : ℂ) =
      ∑ j ∈ range (a + 1), (((a.choose j : ℝ) / 2 ^ a : ℝ) : ℂ) *
        exp ((((2 * (j : ℝ) - a) * x : ℝ) : ℂ) * I) := by
  have h1 : ((cos x : ℝ) : ℂ) =
      (exp (x * I) + exp (-(x * I))) / 2 := by
    rw [ofReal_cos, cos]
    simp only [neg_mul]
  rw [ofReal_pow, h1, div_pow, add_pow, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : exp (x * I) ^ j * exp (-(x * I)) ^ (a - j) =
      exp ((((2 * (j : ℝ) - a) * x : ℝ) : ℂ) * I) := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast [cast_sub hj']
    ring
  rw [hexp]
  push_cast
  ring

/-- The integral of the zero-frequency exponential. -/
lemma integral_exp_zero (T : ℝ) :
    ∫ t in T..(2 * T), exp (((t * (0 : ℝ) : ℝ) : ℂ) * I) = (T : ℂ) := by
  simp only [mul_zero, ofReal_zero, zero_mul, exp_zero]
  rw [intervalIntegral.integral_const, real_smul, mul_one]
  push_cast
  ring

/-- The integral of a nonzero-frequency exponential is at most `2 / |μ|`. -/
lemma integral_exp_ne (T μ : ℝ) (hμ : μ ≠ 0) :
    ‖∫ t in T..(2 * T), exp (((t * μ : ℝ) : ℂ) * I)‖ ≤ 2 / |μ| := by
  have hc : ((μ : ℂ) * I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ) I_ne_zero
  have hfun : (fun t : ℝ => exp (((t * μ : ℝ) : ℂ) * I)) =
      fun t : ℝ => exp (((μ : ℂ) * I) * (t : ℂ)) := by
    funext t
    congr 1
    push_cast
    ring
  rw [hfun, integral_exp_mul_complex hc, norm_div]
  have hn : ‖(μ : ℂ) * I‖ = |μ| := by simp
  have e1 : ((μ : ℂ) * I) * ((2 * T : ℝ) : ℂ) = ((μ * (2 * T) : ℝ) : ℂ) * I := by
    push_cast
    ring
  have e2 : ((μ : ℂ) * I) * (T : ℂ) = ((μ * T : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hn, e1, e2]
  have h3 : ‖exp (((μ * (2 * T) : ℝ) : ℂ) * I) -
      exp (((μ * T : ℝ) : ℂ) * I)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]
    norm_num
  exact div_le_div_of_nonneg_right h3 (abs_nonneg μ)

/-- If `B < A` and `A * B ≤ N` then `log A - log B ≥ 1 / N`. -/
lemma gap (A B N : ℕ) (hB : 0 < B) (hAB : B < A) (hN : A * B ≤ N) :
    (1 : ℝ) / N ≤ log A - log B := by
  have hA : (0 : ℝ) < A := by exact_mod_cast (lt_trans hB hAB)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : (1 : ℝ) ≤ (A : ℝ) - B := by
    have h' : ((B + 1 : ℕ) : ℝ) ≤ A := by exact_mod_cast hAB
    push_cast at h'
    linarith
  have hlog := one_sub_inv_le_log_of_pos (div_pos hA hB')
  rw [log_div hA.ne' hB'.ne'] at hlog
  have heq : 1 - ((A : ℝ) / B)⁻¹ = ((A : ℝ) - B) / A := by field_simp
  have hAN : (A : ℝ) ≤ N := by exact_mod_cast le_trans (le_mul_of_pos_right A hB) hN
  calc (1 : ℝ) / N ≤ 1 / A := one_div_le_one_div_of_le hA hAN
    _ ≤ ((A : ℝ) - B) / A := by gcongr
    _ = 1 - ((A : ℝ) / B)⁻¹ := heq.symm
    _ ≤ _ := hlog

lemma gap_abs (A B N : ℕ) (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B) (hN : A * B ≤ N) :
    (1 : ℝ) / N ≤ |log A - log B| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]
    exact (gap B A N hA h (by rwa [mul_comm] at hN)).trans (le_abs_self _)
  · exact (gap A B N hB h hN).trans (le_abs_self _)

section Main

variable {ι : Type} [Fintype ι]

/-- The coefficient of the exponential indexed by `l`. -/
noncomputable def coef (a : ι → ℕ) (l : ι → ℕ) : ℝ :=
  ∏ i, ((a i).choose (l i) : ℝ) / 2 ^ a i

/-- The frequency of the exponential indexed by `l`. -/
noncomputable def freq (p a : ι → ℕ) (l : ι → ℕ) : ℝ :=
  ∑ i, (2 * (l i : ℝ) - a i) * log (p i)

/-- The constant `f` for an exponent vector. -/
noncomputable def fR (a : ι → ℕ) : ℝ :=
  if ∀ i, Even (a i) then
    ∏ i, (1 / 2 ^ a i) * (((a i).factorial : ℝ) / (((a i / 2).factorial : ℝ) ^ 2))
  else 0

lemma prod_expand [DecidableEq ι] (p a : ι → ℕ) (t : ℝ) :
    (((∏ i, cos (t * log (p i)) ^ a i : ℝ)) : ℂ) =
      ∑ l ∈ Fintype.piFinset (fun i => range (a i + 1)),
        ((coef a l : ℝ) : ℂ) * exp (((t * freq p a l : ℝ) : ℂ) * I) := by
  rw [ofReal_prod]
  simp_rw [cos_pow_expand]
  rw [prod_univ_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [prod_mul_distrib, ← exp_sum]
  simp only [coef, ofReal_prod]
  congr 2
  have hsum : ∑ i, ((2 * (l i : ℝ) - a i) * (t * log (p i))) = t * freq p a l := by
    rw [freq, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [← sum_mul, ← ofReal_sum, hsum]

lemma sum_coef [DecidableEq ι] (a : ι → ℕ) :
    ∑ l ∈ Fintype.piFinset (fun i => range (a i + 1)), coef a l = 1 := by
  simp only [coef]
  rw [← prod_univ_sum (fun i => range (a i + 1))
    (fun i j => ((a i).choose j : ℝ) / 2 ^ a i)]
  apply prod_eq_one
  intro i _
  rw [← sum_div]
  have h : ∑ j ∈ range (a i + 1), ((a i).choose j : ℝ) = 2 ^ a i := by
    exact_mod_cast sum_range_choose (a i)
  rw [h]
  exact div_self (by positivity)

lemma choose_half (b : ℕ) (hb : Even b) :
    ((b.choose (b / 2) : ℕ) : ℝ) = (b.factorial : ℝ) / ((b / 2).factorial : ℝ) ^ 2 := by
  obtain ⟨m, rfl⟩ := hb
  have h2 : (m + m) / 2 = m := by omega
  rw [h2]
  have h := choose_mul_factorial_mul_factorial (show m ≤ m + m by omega)
  rw [add_sub_cancel_left] at h
  rw [eq_div_iff (by positivity)]
  have h' : (((m + m).choose m * m.factorial * m.factorial : ℕ) : ℝ) = ((m + m).factorial : ℝ) := by
    exact_mod_cast h
  rw [← h']
  push_cast
  ring

lemma main_sum [DecidableEq ι] (a : ι → ℕ) :
    ∑ l ∈ Fintype.piFinset (fun i => range (a i + 1)),
      (if ∀ i, 2 * l i = a i then coef a l else 0) = fR a := by
  by_cases h : ∀ i, Even (a i)
  · rw [fR, if_pos h]
    rw [sum_eq_single (fun i => a i / 2)]
    · have hz : ∀ i, 2 * (a i / 2) = a i := fun i => by
        obtain ⟨m, hm⟩ := h i
        omega
      rw [if_pos hz, coef]
      refine prod_congr rfl fun i _ => ?_
      rw [choose_half _ (h i)]
      ring
    · intro l _ hne
      rw [if_neg]
      intro hz
      apply hne
      funext i
      have := hz i
      omega
    · intro hnot
      exfalso
      apply hnot
      rw [Fintype.mem_piFinset]
      intro i
      rw [mem_range]
      omega
  · rw [fR, if_neg h]
    apply sum_eq_zero
    intro l _
    rw [if_neg]
    intro hz
    apply h
    intro i
    exact ⟨l i, by have := hz i; omega⟩

lemma fact_prod [DecidableEq ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (e : ι → ℕ) (i : ι) : (∏ j, p j ^ e j).factorization (p i) = e i := by
  rw [factorization_prod (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
  rw [Finsupp.finsetSum_apply]
  simp only [(hp _).factorization_pow, Finsupp.single_apply, hinj.eq_iff]
  simp

lemma freq_eq (p a l : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    freq p a l = log ((∏ i, p i ^ (2 * l i - a i) : ℕ) : ℝ) -
      log ((∏ i, p i ^ (a i - 2 * l i) : ℕ) : ℝ) := by
  have hne : ∀ e : ι → ℕ, ∀ i ∈ (univ : Finset ι), ((p i : ℝ) ^ e i) ≠ 0 := fun e i _ =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp i).ne_zero)
  push_cast
  rw [log_prod (hne _), log_prod (hne _), freq, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [log_pow, log_pow, ← sub_mul]
  congr 1
  rcases le_total (2 * l i) (a i) with h | h
  · rw [sub_eq_zero_of_le h, cast_sub h]
    push_cast
    ring
  · rw [sub_eq_zero_of_le h, cast_sub h]
    push_cast
    ring

lemma AB_le (p a l : ι → ℕ) (hp : ∀ i, (p i).Prime) (hl : ∀ i, l i ≤ a i) :
    (∏ i, p i ^ (2 * l i - a i)) * (∏ i, p i ^ (a i - 2 * l i)) ≤ ∏ i, p i ^ a i := by
  rw [← prod_mul_distrib]
  refine prod_le_prod (fun i _ => zero_le _) fun i _ => ?_
  rw [← pow_add]
  exact pow_le_pow_right (hp i).pos (by have := hl i; omega)

lemma freq_zero (p a l : ι → ℕ) (hz : ∀ i, 2 * l i = a i) : freq p a l = 0 := by
  unfold freq
  apply sum_eq_zero
  intro i _
  have h0 : (2 * (l i : ℝ) - a i) = 0 := by
    have h : ((2 * l i : ℕ) : ℝ) = a i := by exact_mod_cast hz i
    push_cast at h
    linarith
  rw [h0, zero_mul]

lemma freq_ge [DecidableEq ι] (p a l : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Injective p)
    (hl : ∀ i, l i ≤ a i) (hz : ¬ ∀ i, 2 * l i = a i) :
    (1 : ℝ) / ((∏ i, p i ^ a i : ℕ) : ℝ) ≤ |freq p a l| := by
  have hApos : 0 < ∏ i, p i ^ (2 * l i - a i) := prod_pos fun i _ => pow_pos (hp i).pos _
  have hBpos : 0 < ∏ i, p i ^ (a i - 2 * l i) := prod_pos fun i _ => pow_pos (hp i).pos _
  have hAB := AB_le p a l hp hl
  have hne : (∏ i, p i ^ (2 * l i - a i)) ≠ ∏ i, p i ^ (a i - 2 * l i) := by
    intro h
    apply hz
    intro i
    have h1 := fact_prod p hp hinj (fun j => 2 * l j - a j) i
    have h2 := fact_prod p hp hinj (fun j => a j - 2 * l j) i
    have h3 : 2 * l i - a i = a i - 2 * l i :=
      calc 2 * l i - a i = (∏ j, p j ^ (2 * l j - a j)).factorization (p i) := h1.symm
        _ = (∏ j, p j ^ (a j - 2 * l j)).factorization (p i) := by rw [h]
        _ = a i - 2 * l i := h2
    omega
  rw [freq_eq p a l hp]
  exact gap_abs _ _ _ hApos hBpos hne hAB

lemma main_bound [DecidableEq ι] (p a : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Injective p) (T : ℝ) :
    |(∫ t in T..(2 * T), ∏ i, cos (t * log (p i)) ^ a i) - T * fR a|
      ≤ 2 * ((∏ i, p i ^ a i : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((∏ i, p i ^ a i : ℕ) : ℝ) := by
    exact_mod_cast prod_pos fun i _ => pow_pos (hp i).pos _
  have hcoef0 : ∀ l, 0 ≤ coef a l := fun l => prod_nonneg fun i _ => by positivity
  have h1 : (((∫ t in T..(2 * T), ∏ i, cos (t * log (p i)) ^ a i : ℝ)) : ℂ) =
      ∑ l ∈ Fintype.piFinset (fun i => range (a i + 1)), ((coef a l : ℝ) : ℂ) *
        ∫ t in T..(2 * T), exp (((t * freq p a l : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [prod_expand]
    rw [intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl fun l _ => intervalIntegral.integral_const_mul _ _
    · intro l _
      apply Continuous.intervalIntegrable
      fun_prop
  have hmain : (((T * fR a : ℝ)) : ℂ) =
      ∑ l ∈ Fintype.piFinset (fun i => range (a i + 1)),
        ((coef a l : ℝ) : ℂ) * (if ∀ i, 2 * l i = a i then (T : ℂ) else 0) := by
    rw [← main_sum a]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [mul_comm]
  have hJ : ∀ l ∈ Fintype.piFinset (fun i => range (a i + 1)),
      ‖(∫ t in T..(2 * T), exp (((t * freq p a l : ℝ) : ℂ) * I)) -
        (if ∀ i, 2 * l i = a i then (T : ℂ) else 0)‖ ≤ 2 * ((∏ i, p i ^ a i : ℕ) : ℝ) := by
    intro l hl
    have hl' : ∀ i, l i ≤ a i := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hl i))
    by_cases hz : ∀ i, 2 * l i = a i
    · rw [if_pos hz, freq_zero p a l hz, integral_exp_zero, sub_self, norm_zero]
      positivity
    · rw [if_neg hz, sub_zero]
      have hge := freq_ge p a l hp hinj hl' hz
      have hμ : freq p a l ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hge
        have : (0 : ℝ) < 1 / ((∏ i, p i ^ a i : ℕ) : ℝ) := by positivity
        linarith
      refine (integral_exp_ne T _ hμ).trans ?_
      rw [div_le_iff₀ (abs_pos.mpr hμ)]
      have h2 : 1 ≤ ((∏ i, p i ^ a i : ℕ) : ℝ) * |freq p a l| := by
        have := mul_le_mul_of_nonneg_left hge hNpos.le
        rwa [mul_one_div_cancel hNpos.ne'] at this
      nlinarith
  have key : ‖(((∫ t in T..(2 * T), ∏ i, cos (t * log (p i)) ^ a i : ℝ)) : ℂ) -
      (((T * fR a : ℝ)) : ℂ)‖ ≤ 2 * ((∏ i, p i ^ a i : ℕ) : ℝ) := by
    rw [h1, hmain, ← sum_sub_distrib]
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (sum_le_sum
      (g := fun l => coef a l * (2 * ((∏ i, p i ^ a i : ℕ) : ℝ))) fun l hl => ?_) ?_
    · rw [← mul_sub, norm_mul, norm_real, norm_of_nonneg (hcoef0 l)]
      exact mul_le_mul_of_nonneg_left (hJ l hl) (hcoef0 l)
    · rw [← sum_mul, sum_coef, one_mul]
  rwa [← ofReal_sub, norm_real, norm_eq_abs] at key

end Main

lemma f_eq (n : ℕ) :
    (OMA.S_mo_328069.f n : ℝ) = fR (fun i : n.primeFactors => n.factorization i) := by
  unfold OMA.S_mo_328069.f fR
  by_cases h : ∀ p ∈ n.primeFactors, Even (n.factorization p)
  · have h' : ∀ i : n.primeFactors, Even (n.factorization i) := fun i => h i i.2
    rw [if_pos h, if_pos h']
    push_cast
    exact (prod_coe_sort n.primeFactors (fun p => (1 / 2 ^ n.factorization p : ℝ) *
      (((n.factorization p).factorial : ℝ) / (((n.factorization p / 2).factorial : ℝ) ^ 2)))).symm
  · have h' : ¬ ∀ i : n.primeFactors, Even (n.factorization i) :=
      fun hh => h fun p hp => hh ⟨p, hp⟩
    rw [if_neg h, if_neg h']
    simp

theorem controls :
    OMA.S_mo_328069.f 1 = 1 ∧ OMA.S_mo_328069.f 2 = 0 ∧ OMA.S_mo_328069.f 4 = 1 / 2 ∧
      OMA.S_mo_328069.f 16 = 3 / 8 ∧ OMA.S_mo_328069.f 36 = 1 / 4 := by
  decide +kernel

end OMA.P_mo_328069

theorem OMA.solution : type_of% @OMA.S_mo_328069.main := by
  refine ⟨2, 0, fun T _ n hn => ?_⟩
  have hp : ∀ i : n.primeFactors, ((i : ℕ)).Prime := fun i => prime_of_mem_primeFactors i.2
  have hmain := OMA.P_mo_328069.main_bound (fun i : n.primeFactors => (i : ℕ))
    (fun i : n.primeFactors => n.factorization i) hp Subtype.val_injective T
  have hN : ((∏ i : n.primeFactors, (i : ℕ) ^ n.factorization i : ℕ) : ℝ) = n := by
    rw [prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p)]
    exact_mod_cast (prod_primeFactors_pow_factorization hn.ne').symm
  have hprod : ∀ t : ℝ, ∏ p ∈ n.primeFactors, cos (t * log p) ^ n.factorization p =
      ∏ i : n.primeFactors, cos (t * log ((i : ℕ) : ℝ)) ^ n.factorization i :=
    fun t => (prod_coe_sort n.primeFactors
      (fun p => cos (t * log p) ^ n.factorization p)).symm
  simp_rw [hprod]
  rw [OMA.P_mo_328069.f_eq, ← hN]
  exact hmain
