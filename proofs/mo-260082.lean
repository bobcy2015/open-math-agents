import OMAStatements.S_mo_260082

/-!
# Disproof of universal stretched-exponential score concentration for exponential families

Counterexample to `OMA.S_mo_260082.main`:
`c(x) = exp (-x^2 / 2 - cos (exp (x^2 / 8)))`, `θ = 0`, `b(η) = log (∫ c(x) exp(x η) dx)`.
This defines a smooth (`C^∞`) strictly positive one-parameter exponential family on all of `ℝ`
with `𝔼[S(X)] = 0` and finite Fisher information `I_p = ∫ S(x)^2 p(x) dx < ∞`, yet
`P(S(X) > k) ≥ c₀ * k^(-6)` along `k → ∞`, contradicting `exp (-C * k^α)` for every `C, α > 0`.
-/

namespace OMA.P_mo_260082

open MeasureTheory Filter Real

private noncomputable def cFn (x : ℝ) : ℝ :=
  exp (-x ^ 2 / 2 - cos (exp (x ^ 2 / 8)))

private noncomputable def bFn (η : ℝ) : ℝ :=
  log (∫ x : ℝ, cFn x * exp (x * η))

private lemma cFn_contDiff : ContDiff ℝ ⊤ cFn := by
  unfold cFn
  have h1 : ContDiff ℝ ⊤ (fun x : ℝ => -x ^ 2 / 2) :=
    ((contDiff_id.pow 2).neg).div_const 2
  have h2 : ContDiff ℝ ⊤ (fun x : ℝ => cos (exp (x ^ 2 / 8))) :=
    (((contDiff_id.pow 2).div_const 8).exp).cos
  exact (h1.sub h2).exp

private lemma cFn_pos (x : ℝ) : 0 < cFn x := exp_pos _

private lemma cFn_le (x : ℝ) : cFn x ≤ exp 1 * exp (-(1 / 2 : ℝ) * x ^ 2) := by
  unfold cFn
  rw [← exp_add]
  apply Real.exp_le_exp.2
  linarith [neg_one_le_cos (exp (x ^ 2 / 8))]

private lemma cFn_exp_integrable (η : ℝ) :
    Integrable (fun x : ℝ => cFn x * exp (x * η)) := by
  let g : ℝ → ℝ := fun x => exp (1 + η ^ 2 / 2) * exp (-(1 / 2 : ℝ) * (x - η) ^ 2)
  have hg : Integrable g :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right η).const_mul _
  refine hg.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (cFn_contDiff.continuous.mul
      (by fun_prop : Continuous fun x : ℝ => exp (x * η))).aestronglyMeasurable
  · have hpos : 0 ≤ cFn x * exp (x * η) := mul_nonneg (cFn_pos x).le (exp_pos _).le
    rw [norm_of_nonneg hpos]
    calc
      cFn x * exp (x * η)
      _ ≤ (exp 1 * exp (-(1 / 2 : ℝ) * x ^ 2)) * exp (x * η) :=
            mul_le_mul_of_nonneg_right (cFn_le x) (exp_pos _).le
      _ = g x := by
            simp only [g, ← exp_add]
            congr 1
            ring

private lemma cFn_exp_integral_pos (η : ℝ) :
    0 < ∫ x : ℝ, cFn x * exp (x * η) := by
  rw [integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (cFn_pos x).le (exp_pos _).le) (cFn_exp_integrable η)]
  have hsupp : Function.support (fun x : ℝ => cFn x * exp (x * η)) = Set.univ := by
    ext x
    simp [(cFn_pos x).ne']
  rw [hsupp]
  simp

private lemma cFn_normalized (η : ℝ) :
    ∫ x : ℝ, cFn x * exp (x * η - bFn η) = 1 := by
  have hIpos := cFn_exp_integral_pos η
  have heq : (fun x : ℝ => cFn x * exp (x * η - bFn η)) =
      fun x => (cFn x * exp (x * η)) / ∫ y : ℝ, cFn y * exp (y * η) := by
    ext x
    rw [exp_sub, bFn, exp_log hIpos, mul_div_assoc]
  rw [heq, integral_div, div_self hIpos.ne']

private lemma score_formula (Z : ℝ) (hZ : 0 < Z) :
    let p : ℝ → ℝ := fun x => cFn x / Z
    ∀ x : ℝ,
      HasDerivAt p
          (p x * (-x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8)))) x ∧
        deriv (fun y => log (p y)) x =
          -x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8)) := by
  intro p x
  have hu : HasDerivAt (fun y : ℝ => exp (y ^ 2 / 8))
      ((x / 4) * exp (x ^ 2 / 8)) x := by
    have ha : HasDerivAt (fun y : ℝ => y ^ 2 / 8) (x / 4) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 8).congr_deriv (by ring)
    exact (ha.exp).congr_deriv (by ring)
  have hcos : HasDerivAt (fun y : ℝ => cos (exp (y ^ 2 / 8)))
      (-(sin (exp (x ^ 2 / 8)) * ((x / 4) * exp (x ^ 2 / 8)))) x := by
    refine hu.cos.congr_deriv ?_
    ring
  have hexp_arg : HasDerivAt (fun y : ℝ => -y ^ 2 / 2 - cos (exp (y ^ 2 / 8)))
      (-x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8))) x := by
    have hq : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x :=
      (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
    exact (hq.sub hcos).congr_deriv (by ring)
  have hc : HasDerivAt cFn
      (cFn x * (-x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8)))) x :=
    hexp_arg.exp
  have hp : HasDerivAt p
      (p x * (-x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8)))) x :=
    (hc.div_const Z).congr_deriv (by simp only [p]; ring)
  refine ⟨hp, ?_⟩
  have hlog : HasDerivAt (fun y => log (p y))
      (-x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8))) x :=
    (hp.log (div_pos (cFn_pos x) hZ).ne').congr_deriv (by
      have hp0 : p x ≠ 0 := (div_pos (cFn_pos x) hZ).ne'
      field_simp [hp0])
  exact hlog.deriv

private lemma abs_le_sixteen_exp (x : ℝ) : |x| ≤ 16 * exp (x ^ 2 / 16) := by
  have h1 : x ^ 2 / 16 + 1 ≤ exp (x ^ 2 / 16) := add_one_le_exp _
  have h2 : |x| ≤ 16 + x ^ 2 := by
    have hsq : 0 ≤ (|x| - 1 / 2 : ℝ) ^ 2 := sq_nonneg _
    have hax : |x| ^ 2 = x ^ 2 := sq_abs x
    linarith
  linarith

private lemma score_bound (x : ℝ) :
    |-x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8))| ≤
      20 * exp (3 * x ^ 2 / 16) := by
  have hsin : |sin (exp (x ^ 2 / 8))| ≤ 1 := abs_sin_le_one _
  have hex : |x| ≤ 16 * exp (x ^ 2 / 16) := abs_le_sixteen_exp x
  have h1 : exp (x ^ 2 / 16) ≤ exp (3 * x ^ 2 / 16) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg x])
  have h2 : exp (x ^ 2 / 16) * exp (x ^ 2 / 8) = exp (3 * x ^ 2 / 16) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    |-x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8))|
    _ ≤ |-x| + |(x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8))| :=
          abs_add_le _ _
    _ = |x| + (|x| / 4) * exp (x ^ 2 / 8) * |sin (exp (x ^ 2 / 8))| := by
          rw [abs_neg, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (exp_pos _)]
    _ ≤ 16 * exp (x ^ 2 / 16) + (16 * exp (x ^ 2 / 16) / 4) * exp (x ^ 2 / 8) * 1 := by
          gcongr
    _ ≤ 16 * exp (3 * x ^ 2 / 16) + 4 * exp (3 * x ^ 2 / 16) := by
          rw [show 16 * exp (x ^ 2 / 16) / 4 * exp (x ^ 2 / 8) * 1 =
            4 * (exp (x ^ 2 / 16) * exp (x ^ 2 / 8)) by ring, h2]
          gcongr
    _ = 20 * exp (3 * x ^ 2 / 16) := by ring

private lemma sin_ge_half_of_Icc {y : ℝ} {k : ℕ}
    (hlo : 2 * pi * k + pi / 6 ≤ y)
    (hhi : y ≤ 2 * pi * k + 5 * pi / 6) :
    1 / 2 ≤ sin y := by
  let θ := y - (k : ℕ) * (2 * pi)
  have hy : y = θ + (k : ℕ) * (2 * pi) := by simp only [θ]; ring
  rw [hy, sin_add_nat_mul_two_pi]
  have hθ_lo : pi / 6 ≤ θ := by simp only [θ]; linarith
  have hθ_hi : θ ≤ 5 * pi / 6 := by simp only [θ]; linarith
  by_cases hhalf : θ ≤ pi / 2
  · rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hhalf hθ_lo
  · rw [← sin_pi_sub θ, ← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) (by linarith) (by linarith)

private lemma rpow_tail_absurd {c₀ C α : ℝ} (hc₀_pos : 0 < c₀) (hC : 0 < C) (hα : 0 < α)
    (htail : ∀ k : ℕ, 16 ≤ k → c₀ * (k : ℝ) ^ (-6 : ℤ) ≤ exp (-C * (k : ℝ) ^ α)) :
    False := by
  have hlog_o := (_root_.isLittleO_log_rpow_atTop hα).bound (by positivity : (0 : ℝ) < C / 7)
  rw [Filter.eventually_atTop] at hlog_o
  obtain ⟨K₀, hK₀⟩ := hlog_o
  have hlog_neg_o : ∃ K₁ : ℝ, ∀ x : ℝ, K₁ ≤ x →
      -log c₀ + 6 * log x < C * x ^ α := by
    let M : ℝ := max 2 (((7 * (|-log c₀| + 1)) / C) ^ (1 / α))
    refine ⟨max K₀ M, fun x hx => ?_⟩
    have hKM : K₀ ≤ x ∧ M ≤ x := max_le_iff.1 hx
    have hx1 : K₀ ≤ x := hKM.1
    have hM : 2 ≤ M ∧ ((7 * (|-log c₀| + 1)) / C) ^ (1 / α) ≤ M :=
      ⟨le_max_left _ _, le_max_right _ _⟩
    have hx2 : 2 ≤ x := le_trans hM.1 hKM.2
    have hx3 : ((7 * (|-log c₀| + 1)) / C) ^ (1 / α) ≤ x := le_trans hM.2 hKM.2
    have hbx := hK₀ x hx1
    have hlog_pos : 0 < log x := log_pos (by linarith)
    have hxα_pos : 0 < x ^ α := rpow_pos_of_pos (by linarith) α
    rw [norm_of_nonneg hlog_pos.le, norm_of_nonneg hxα_pos.le] at hbx
    have hbase : (7 * (|-log c₀| + 1)) / C ≤ x ^ α := by
      have hnn : 0 ≤ (7 * (|-log c₀| + 1)) / C := by positivity
      calc
        (7 * (|-log c₀| + 1)) / C
        _ = (((7 * (|-log c₀| + 1)) / C) ^ (1 / α)) ^ α := by
              rw [← rpow_mul hnn, one_div_mul_cancel hα.ne', rpow_one]
        _ ≤ x ^ α := rpow_le_rpow (by positivity) hx3 hα.le
    have h1 : |-log c₀| < C / 7 * x ^ α := by
      rw [div_le_iff₀ hC] at hbase
      linarith
    have h2 : -log c₀ ≤ |-log c₀| := le_abs_self _
    linarith
  obtain ⟨K₁, hK₁⟩ := hlog_neg_o
  obtain ⟨k, hk⟩ := exists_nat_ge (max 16 K₁)
  have hk16 : 16 ≤ k := by
    exact_mod_cast le_trans (le_max_left _ _) hk
  have hkK1 : K₁ ≤ (k : ℝ) := le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlt := hK₁ (k : ℝ) hkK1
  have h1 := htail k hk16
  have hlt_exp : exp (-C * (k : ℝ) ^ α) < c₀ * (k : ℝ) ^ (-6 : ℤ) := by
    rw [← exp_log (by positivity : 0 < c₀ * (k : ℝ) ^ (-6 : ℤ))]
    apply Real.exp_lt_exp.2
    rw [log_mul hc₀_pos.ne' (zpow_ne_zero _ hk_pos.ne'),
      show (-6 : ℤ) = -((6 : ℕ) : ℤ) by rfl, log_zpow]
    push_cast
    linarith
  linarith

end OMA.P_mo_260082

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260082.main) := by
  intro hmain
  have hZ_pos : 0 < ∫ x : ℝ, OMA.P_mo_260082.cFn x := by
    simpa using OMA.P_mo_260082.cFn_exp_integral_pos 0
  let Z : ℝ := ∫ x : ℝ, OMA.P_mo_260082.cFn x
  let p : ℝ → ℝ := fun x => OMA.P_mo_260082.cFn x * exp (x * 0 - OMA.P_mo_260082.bFn 0)
  let S : ℝ → ℝ := fun x => deriv (fun y => log (p y)) x
  have hp_eq : p = fun x => OMA.P_mo_260082.cFn x / Z := by
    ext x
    simp only [p, mul_zero, zero_sub, exp_neg, OMA.P_mo_260082.bFn,
      exp_zero, mul_one, exp_log hZ_pos, div_eq_mul_inv, Z]
  have hp_pos : ∀ x : ℝ, 0 < p x := fun x => by
    rw [hp_eq]
    exact div_pos (OMA.P_mo_260082.cFn_pos x) hZ_pos
  have hp_le : ∀ x : ℝ, p x ≤ (exp 1 / Z) * exp (-(1 / 2 : ℝ) * x ^ 2) := fun x => by
    rw [hp_eq]
    have hc := OMA.P_mo_260082.cFn_le x
    calc
      OMA.P_mo_260082.cFn x / Z
      _ ≤ (exp 1 * exp (-(1 / 2 : ℝ) * x ^ 2)) / Z :=
            div_le_div_of_nonneg_right hc hZ_pos.le
      _ = (exp 1 / Z) * exp (-(1 / 2 : ℝ) * x ^ 2) := by ring
  have hscore := fun x => OMA.P_mo_260082.score_formula Z hZ_pos x
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (S x * p x) x := by
    intro x
    have hs := hscore x
    rw [hp_eq]
    have hS : S x = -x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8)) := by
      simpa [S, hp_eq] using hs.2
    rw [hS, mul_comm]
    exact hs.1
  have hS_val : ∀ x : ℝ,
      S x = -x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8)) := by
    intro x
    simpa [S, hp_eq] using (hscore x).2
  have hSp_cont : Continuous (fun x => S x * p x) := by
    have hS_cont : Continuous S := by
      rw [show S = fun x => -x + (x / 4) * exp (x ^ 2 / 8) *
        sin (exp (x ^ 2 / 8)) from funext hS_val]
      fun_prop
    have hp_cont : Continuous p := by
      rw [hp_eq]
      exact OMA.P_mo_260082.cFn_contDiff.continuous.div_const Z
    exact hS_cont.mul hp_cont
  have hSp_int : Integrable (fun x : ℝ => S x * p x) := by
    have hg : Integrable
        (fun x : ℝ => (20 * exp 1 / Z) * exp (-(5 / 16 : ℝ) * x ^ 2)) :=
      (_root_.integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 5 / 16)).const_mul _
    refine hg.mono' hSp_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_eq_abs, abs_mul, abs_of_pos (hp_pos x), hS_val x]
    calc
      |-x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8))| * p x
      _ ≤ (20 * exp (3 * x ^ 2 / 16)) * ((exp 1 / Z) * exp (-(1 / 2 : ℝ) * x ^ 2)) :=
            mul_le_mul (OMA.P_mo_260082.score_bound x) (hp_le x) (hp_pos x).le (by positivity)
      _ = (20 * exp 1 / Z) * exp (-(5 / 16 : ℝ) * x ^ 2) := by
            rw [show (20 * exp (3 * x ^ 2 / 16)) *
                ((exp 1 / Z) * exp (-(1 / 2 : ℝ) * x ^ 2)) =
                (20 * exp 1 / Z) *
                  (exp (3 * x ^ 2 / 16) * exp (-(1 / 2 : ℝ) * x ^ 2)) by ring,
              ← exp_add]
            congr 2
            ring
  have hSp_zero : ∫ x : ℝ, S x * p x = 0 := by
    have hint_lim : Filter.Tendsto (fun R : ℝ => ∫ x in (-R)..R, S x * p x) Filter.atTop
        (nhds (∫ x : ℝ, S x * p x)) :=
      intervalIntegral_tendsto_integral hSp_int Filter.tendsto_neg_atTop_atBot
        Filter.tendsto_id
    have hp_lim : Filter.Tendsto p Filter.atTop (nhds 0) := by
      have hexp0 : Filter.Tendsto (fun R : ℝ => (exp 1 / Z) * exp (-(1 / 2 : ℝ) * R))
          Filter.atTop (nhds 0) := by
        have h := Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp
            (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
        simpa [mul_zero] using (h.const_mul (exp 1 / Z))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
        (Filter.Eventually.of_forall fun R => (hp_pos R).le) ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      refine (hp_le R).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      nlinarith
    have hpn_lim : Filter.Tendsto (fun R : ℝ => p (-R)) Filter.atTop (nhds 0) := by
      have hp_even : ∀ R : ℝ, p (-R) = p R := by
        intro R
        simp only [hp_eq, OMA.P_mo_260082.cFn, neg_sq]
      simp_rw [hp_even]
      exact hp_lim
    have hval_lim : Filter.Tendsto (fun R : ℝ => ∫ x in (-R)..R, S x * p x) Filter.atTop
        (nhds (0 - 0)) := by
      have hsub : ∀ R : ℝ, ∫ x in (-R)..R, S x * p x = p R - p (-R) := fun R =>
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp_deriv x)
          hSp_int.intervalIntegrable
      simp_rw [hsub]
      exact hp_lim.sub hpn_lim
    simpa using tendsto_nhds_unique hint_lim hval_lim
  have hS2p_int : Integrable (fun x : ℝ => S x ^ 2 * p x) := by
    have hg : Integrable
        (fun x : ℝ => (400 * exp 1 / Z) * exp (-(1 / 8 : ℝ) * x ^ 2)) :=
      (_root_.integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
    have hcont : Continuous (fun x => S x ^ 2 * p x) := by
      have hS_cont : Continuous S := by
        rw [show S = fun x => -x + (x / 4) * exp (x ^ 2 / 8) *
          sin (exp (x ^ 2 / 8)) from funext hS_val]
        fun_prop
      have hp_cont : Continuous p := by
        rw [hp_eq]
        exact OMA.P_mo_260082.cFn_contDiff.continuous.div_const Z
      exact (hS_cont.pow 2).mul hp_cont
    refine hg.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_eq_abs, abs_mul, abs_sq, abs_of_pos (hp_pos x), hS_val x, ← sq_abs]
    have hsb := OMA.P_mo_260082.score_bound x
    have hsb2 : |-x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8))| ^ 2 ≤
        (20 * exp (3 * x ^ 2 / 16)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsb 2
    calc
      |-x + (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8))| ^ 2 * p x
      _ ≤ (20 * exp (3 * x ^ 2 / 16)) ^ 2 *
            ((exp 1 / Z) * exp (-(1 / 2 : ℝ) * x ^ 2)) :=
            mul_le_mul hsb2 (hp_le x) (hp_pos x).le (by positivity)
      _ = (400 * exp 1 / Z) * exp (-(1 / 8 : ℝ) * x ^ 2) := by
            rw [mul_pow, show (exp (3 * x ^ 2 / 16)) ^ 2 = exp (3 * x ^ 2 / 8) by
              rw [← exp_nat_mul]; congr 1; ring]
            rw [show (20 : ℝ) ^ 2 * exp (3 * x ^ 2 / 8) *
                ((exp 1 / Z) * exp (-(1 / 2 : ℝ) * x ^ 2)) =
                (400 * exp 1 / Z) *
                  (exp (3 * x ^ 2 / 8) * exp (-(1 / 2 : ℝ) * x ^ 2)) by ring,
              ← exp_add]
            congr 2
            ring
  obtain ⟨C, hC, α, hα, hbound⟩ := hmain OMA.P_mo_260082.cFn 0 OMA.P_mo_260082.bFn
    OMA.P_mo_260082.cFn_contDiff OMA.P_mo_260082.cFn_pos
    OMA.P_mo_260082.cFn_exp_integrable OMA.P_mo_260082.cFn_normalized
    hSp_int hSp_zero hS2p_int
  let μ₀ := OMA.S_mo_260082.densityMeasure p
  have hp_int : Integrable p := by
    simpa only [hp_eq, mul_zero, exp_zero, mul_one] using
      (OMA.P_mo_260082.cFn_exp_integrable 0).div_const Z
  have hp_one : ∫ x : ℝ, p x = 1 := OMA.P_mo_260082.cFn_normalized 0
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    simp only [μ₀, OMA.S_mo_260082.densityMeasure]
    rw [withDensity_apply _ MeasurableSet.univ,
      MeasureTheory.Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int
        (Filter.Eventually.of_forall fun x => (hp_pos x).le),
      hp_one, ENNReal.ofReal_one]
  let c₀ : ℝ := exp (-1) / (Z * 32 * 8 ^ 4)
  have hc₀_pos : 0 < c₀ := by positivity
  have htail : ∀ k : ℕ, 16 ≤ k →
      c₀ * (k : ℝ) ^ (-6 : ℤ) ≤ exp (-C * (k : ℝ) ^ α) := by
    intro k hk
    have hkR : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    let y₁ : ℝ := 2 * pi * (k : ℝ) + pi / 6
    let y₂ : ℝ := 2 * pi * (k : ℝ) + 5 * pi / 6
    have hy₁_gt : exp 2 < y₁ := by
      have hpi3 : (3 : ℝ) < pi := pi_gt_three
      have he2 : exp 2 < 9 := by
        have h1 : exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, exp_nat_mul]
        nlinarith [exp_pos 1]
      simp only [y₁]
      nlinarith [pi_pos]
    have hy₂_le : y₂ ≤ 8 * (k : ℝ) := by
      have hpi4 : pi < 3.15 := pi_lt_d2
      simp only [y₂]
      nlinarith [pi_pos]
    have hy₁_lt : y₁ < y₂ := by simp only [y₁, y₂]; linarith [pi_pos]
    let a : ℝ := sqrt (8 * log y₁)
    let b : ℝ := sqrt (8 * log y₂)
    have hlog1 : 2 < log y₁ := by
      rw [← log_exp 2]
      exact log_lt_log (exp_pos 2) hy₁_gt
    have ha_ge4 : 4 ≤ a := by
      have : (4 : ℝ) ^ 2 ≤ 8 * log y₁ := by linarith
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact sqrt_le_sqrt this
    have ha_lt_b : a < b := by
      apply sqrt_lt_sqrt (by linarith)
      exact mul_lt_mul_of_pos_left (log_lt_log (by linarith [exp_pos 2]) hy₁_lt)
        (by norm_num)
    have hexp_a : exp (a ^ 2 / 8) = y₁ := by
      rw [sq_sqrt (by linarith), show 8 * log y₁ / 8 = log y₁ by ring,
        exp_log (by linarith [exp_pos 2])]
    have hexp_b : exp (b ^ 2 / 8) = y₂ := by
      have hlog2 : 0 ≤ 8 * log y₂ := by
        linarith [log_lt_log (by linarith [exp_pos 2]) hy₁_lt]
      rw [sq_sqrt hlog2, show 8 * log y₂ / 8 = log y₂ by ring,
        exp_log (by linarith [exp_pos 2])]
    have hIcc_bound : ∀ x ∈ Set.Icc a b,
        (k : ℝ) < S x ∧ (exp (-1) / Z) * (8 * (k : ℝ)) ^ (-4 : ℤ) ≤ p x := by
      intro x hx
      have hx_nonneg : 0 ≤ x := by linarith [hx.1]
      have hx_a : a ≤ x := hx.1
      have hx_b : x ≤ b := hx.2
      have hx_sq1 : a ^ 2 / 8 ≤ x ^ 2 / 8 := by nlinarith
      have hx_sq2 : x ^ 2 / 8 ≤ b ^ 2 / 8 := by nlinarith
      have hu_lo : y₁ ≤ exp (x ^ 2 / 8) := by rw [← hexp_a]; exact Real.exp_le_exp.2 hx_sq1
      have hu_hi : exp (x ^ 2 / 8) ≤ y₂ := by rw [← hexp_b]; exact Real.exp_le_exp.2 hx_sq2
      have hsin_ge : 1 / 2 ≤ sin (exp (x ^ 2 / 8)) :=
        OMA.P_mo_260082.sin_ge_half_of_Icc hu_lo hu_hi
      refine ⟨?_, ?_⟩
      · rw [hS_val x]
        have hx4 : 4 ≤ x := le_trans ha_ge4 hx_a
        have hu_k : 2 * pi * (k : ℝ) ≤ exp (x ^ 2 / 8) := by
          simp only [y₁] at hu_lo
          linarith [pi_pos]
        have hprod : (x / 4) * exp (x ^ 2 / 8) * (1 / 2) ≤
            (x / 4) * exp (x ^ 2 / 8) * sin (exp (x ^ 2 / 8)) := by
          apply mul_le_mul_of_nonneg_left hsin_ge
          positivity
        have hstep : -x + (x / 4) * exp (x ^ 2 / 8) * (1 / 2) =
            (x / 8) * (exp (x ^ 2 / 8) - 8) := by ring
        have hpi3 : (3 : ℝ) < pi := pi_gt_three
        have hk_prod : (4 / 8 : ℝ) * (2 * pi * (k : ℝ) - 8) ≤
            (x / 8) * (exp (x ^ 2 / 8) - 8) := by
          apply mul_le_mul (by linarith) (by linarith) (by nlinarith) (by positivity)
        nlinarith
      · simp only [hp_eq, OMA.P_mo_260082.cFn]
        have hcos : cos (exp (x ^ 2 / 8)) ≤ 1 := cos_le_one _
        have hexp_sq : exp (-x ^ 2 / 2) = (exp (x ^ 2 / 8)) ^ (-4 : ℤ) := by
          rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
            ← exp_nat_mul, ← exp_neg]
          congr 1
          ring
        have hzpow : (8 * (k : ℝ)) ^ (-4 : ℤ) ≤ (exp (x ^ 2 / 8)) ^ (-4 : ℤ) := by
          rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_neg, zpow_natCast,
            zpow_natCast]
          exact inv_anti₀ (pow_pos (exp_pos _) 4)
            (pow_le_pow_left₀ (exp_pos _).le (hu_hi.trans hy₂_le) 4)
        calc
          (exp (-1) / Z) * (8 * (k : ℝ)) ^ (-4 : ℤ)
          _ ≤ (exp (-1) / Z) * exp (-x ^ 2 / 2) := by
                rw [hexp_sq]
                exact mul_le_mul_of_nonneg_left hzpow (by positivity)
          _ = (exp (-1) * exp (-x ^ 2 / 2)) / Z := by ring
          _ ≤ exp (-x ^ 2 / 2 - cos (exp (x ^ 2 / 8))) / Z := by
                apply div_le_div_of_nonneg_right _ hZ_pos.le
                rw [← exp_add]
                apply Real.exp_le_exp.2
                linarith
    have hba_len : 1 / (32 * (k : ℝ) ^ 2) ≤ b - a := by
      have hu_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => exp (t ^ 2 / 8))
          ((x / 4) * exp (x ^ 2 / 8)) x := fun x => by
        have ha : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x :=
          ((hasDerivAt_pow 2 x).div_const 8).congr_deriv (by ring)
        exact ha.exp.congr_deriv (by ring)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => exp (t ^ 2 / 8))
        (fun x => (x / 4) * exp (x ^ 2 / 8)) ha_lt_b
        (by fun_prop : Continuous fun t : ℝ => exp (t ^ 2 / 8)).continuousOn
        (fun x _ => hu_deriv x)
      have hξ_pos : 0 < ξ := by linarith [hξ.1, ha_ge4]
      have hξ4_le : ξ / 4 ≤ exp (ξ ^ 2 / 8) := by
        linarith [add_one_le_exp (ξ ^ 2 / 8), sq_nonneg (ξ - 1)]
      have huξ_le : exp (ξ ^ 2 / 8) ≤ 8 * (k : ℝ) := by
        have hsq : ξ ^ 2 / 8 ≤ b ^ 2 / 8 := by nlinarith [hξ.1, hξ.2, ha_ge4]
        exact (Real.exp_le_exp.2 hsq).trans (by rw [hexp_b]; exact hy₂_le)
      have hderiv_le : (ξ / 4) * exp (ξ ^ 2 / 8) ≤ 64 * (k : ℝ) ^ 2 := by
        calc
          (ξ / 4) * exp (ξ ^ 2 / 8)
          _ ≤ exp (ξ ^ 2 / 8) * exp (ξ ^ 2 / 8) :=
                mul_le_mul hξ4_le le_rfl (exp_pos _).le (exp_pos _).le
          _ ≤ (8 * (k : ℝ)) * (8 * (k : ℝ)) :=
                mul_le_mul huξ_le huξ_le (exp_pos _).le (by positivity)
          _ = 64 * (k : ℝ) ^ 2 := by ring
      have hdiff_ge : 2 ≤ exp (b ^ 2 / 8) - exp (a ^ 2 / 8) := by
        rw [hexp_b, hexp_a]
        simp only [y₂, y₁]
        linarith [pi_gt_three]
      have hslope_mul : exp (b ^ 2 / 8) - exp (a ^ 2 / 8) =
          (ξ / 4 * exp (ξ ^ 2 / 8)) * (b - a) := by
        rw [hslope]
        field_simp [(sub_pos.2 ha_lt_b).ne']
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 32 * (k : ℝ) ^ 2)]
      nlinarith [sub_pos.2 ha_lt_b]
    have hμ₀_Icc : ENNReal.ofReal (c₀ * (k : ℝ) ^ (-6 : ℤ)) ≤ μ₀ (Set.Icc a b) := by
      let L : ℝ := (exp (-1) / Z) * (8 * (k : ℝ)) ^ (-4 : ℤ)
      have hL_nn : 0 ≤ L := by positivity
      have hc₀_eq : c₀ * (k : ℝ) ^ (-6 : ℤ) = L * (1 / (32 * (k : ℝ) ^ 2)) := by
        simp only [c₀, L]
        rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by rfl, show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl,
          zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        field_simp [hk_pos.ne']
      have hle_meas : ENNReal.ofReal (c₀ * (k : ℝ) ^ (-6 : ℤ)) ≤
          ENNReal.ofReal L * volume (Set.Icc a b) := by
        rw [volume_Icc, ← ENNReal.ofReal_mul hL_nn, hc₀_eq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hba_len hL_nn)
      refine hle_meas.trans ?_
      rw [show μ₀ (Set.Icc a b) = ∫⁻ x in Set.Icc a b, ENNReal.ofReal (p x) from
        withDensity_apply _ measurableSet_Icc]
      calc
        ENNReal.ofReal L * volume (Set.Icc a b)
        _ = ∫⁻ _ in Set.Icc a b, ENNReal.ofReal L := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Set.Icc a b, ENNReal.ofReal (p x) := by
              refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
              exact ENNReal.ofReal_le_ofReal (hIcc_bound x hx).2
    have : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩
    let μn := MeasureTheory.Measure.pi (fun _ : Fin 1 => μ₀)
    have hsub : Set.univ.pi (fun _ : Fin 1 => Set.Icc a b) ⊆
        {ω : Fin 1 → ℝ | (k : ℝ) < ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, S (ω i)} := by
      intro ω hω
      have h0 : ω 0 ∈ Set.Icc a b := hω 0 (Set.mem_univ 0)
      simpa using (hIcc_bound (ω 0) h0).1
    have hμn_lb : ENNReal.ofReal (c₀ * (k : ℝ) ^ (-6 : ℤ)) ≤
        μn {ω : Fin 1 → ℝ | (k : ℝ) < ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, S (ω i)} := by
      refine hμ₀_Icc.trans (le_trans ?_ (measure_mono hsub))
      simp only [μn, MeasureTheory.Measure.pi_pi, Fin.prod_univ_one]
      exact le_rfl
    have hreal_lb : c₀ * (k : ℝ) ^ (-6 : ℤ) ≤
        μn.real {ω : Fin 1 → ℝ | (k : ℝ) < ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, S (ω i)} := by
      rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ c₀ * (k : ℝ) ^ (-6 : ℤ))]
      exact ENNReal.toReal_mono (measure_ne_top μn _) hμn_lb
    have hub := hbound 1 le_rfl (k : ℝ) hk_pos
    have hfin : c₀ * (k : ℝ) ^ (-6 : ℤ) ≤ exp (-((1 : ℕ) : ℝ) * C * (k : ℝ) ^ α) :=
      hreal_lb.trans hub
    simpa using hfin
  exact OMA.P_mo_260082.rpow_tail_absurd hc₀_pos hC hα htail
