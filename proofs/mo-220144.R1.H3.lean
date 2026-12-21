import OMAReductions.R_mo_220144_R1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros

-- Credit: @bigdegenenergy

open MeasureTheory Set Filter Complex Real
open scoped Topology

namespace OMA.GammaLaplace

private noncomputable def integrand (q : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  exp (-z * t) * ((t ^ q : ℝ) : ℂ)

private lemma norm_integrand (q : ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖integrand q z t‖ = t ^ q * exp (-z.re * t) := by
  rw [integrand, norm_mul, norm_exp, norm_real, norm_eq_abs,
    abs_of_nonneg (rpow_nonneg ht.le _), mul_comm]
  simp [mul_re]

private lemma real_integrable {q r : ℝ} (hq : -1 < q) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ q * exp (-r * t)) (Ioi 0) := by
  simpa only [rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow hq one_pos hr)

private lemma integrable_integrand {q : ℝ} (hq : -1 < q) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (integrand q z) (Ioi 0) := by
  apply (real_integrable hq hz).mono'
  · unfold integrand
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact (norm_integrand q z ht).le

private lemma differentiable_transform {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => ∫ t in Ioi (0 : ℝ), integrand (p - 1) w t) z := by
  let U : Set ℂ := {w | z.re / 2 < w.re}
  have hU : U ∈ 𝓝 z := (isOpen_lt continuous_const continuous_re).mem_nhds
    (show z.re / 2 < z.re by linarith)
  let D : ℂ → ℝ → ℂ := fun w t => integrand (p - 1) w t * (-(t : ℂ))
  have hm (w : ℂ) : AEStronglyMeasurable (integrand (p - 1) w)
      (volume.restrict (Ioi (0 : ℝ))) := by
    unfold integrand
    fun_prop
  have hDm : AEStronglyMeasurable (D z) (volume.restrict (Ioi (0 : ℝ))) := by
    unfold D integrand
    fun_prop
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ U,
      ‖D w t‖ ≤ t ^ p * exp (-(z.re / 2) * t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    intro w hw
    change 0 < t at ht
    change z.re / 2 < w.re at hw
    have he : t ^ (p - 1) * t = t ^ p := by
      calc
        _ = t ^ (p - 1) * t ^ (1 : ℝ) := by rw [rpow_one]
        _ = _ := by rw [← rpow_add ht, sub_add_cancel]
    change ‖integrand (p - 1) w t * (-(t : ℂ))‖ ≤ _
    rw [norm_mul, norm_neg, norm_real, norm_eq_abs, abs_of_pos ht,
      norm_integrand _ _ ht, mul_right_comm, he]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) ht.le))
      (rpow_nonneg ht.le _)
  have hd (w : ℂ) (t : ℝ) : HasDerivAt (fun v => integrand (p - 1) v t) (D w t) w := by
    have hlin : HasDerivAt (fun v : ℂ => -v * (t : ℂ)) (-(t : ℂ)) w := by
      simpa only [mul_neg, neg_mul] using (hasDerivAt_mul_const (x := w) (-(t : ℂ)))
    change HasDerivAt (fun v : ℂ => exp (-v * t) * ((t ^ (p - 1) : ℝ) : ℂ))
      ((exp (-w * t) * ((t ^ (p - 1) : ℝ) : ℂ)) * (-(t : ℂ))) w
    convert hlin.cexp.mul_const ((t ^ (p - 1) : ℝ) : ℂ) using 1 <;> first | rfl | ring
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (Eventually.of_forall hm) (integrable_integrand (by linarith : -1 < p - 1) hz) hDm hb
    (real_integrable (by linarith : -1 < p) (half_pos hz))
    (Eventually.of_forall fun t w _ => hd w t)
  exact hi.2.differentiableAt

private lemma positive_real_transform {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), integrand (p - 1) (r : ℂ) t) =
      exp (-(p : ℂ) * log (r : ℂ)) * (Gamma p : ℂ) := by
  calc
    _ = (↑(∫ t in Ioi (0 : ℝ), t ^ (p - 1) * exp (-(r * t))) : ℂ) := by
      rw [← integral_complex_ofReal]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp [integrand, mul_comm]
    _ = _ := by
      rw [integral_rpow_mul_exp_neg_mul_Ioi hp hr,
        rpow_def_of_pos (one_div_pos.mpr hr), one_div, log_inv,
        ofReal_mul, ofReal_exp, ofReal_mul, ofReal_neg,
        ofReal_log hr.le]
      congr 2
      ring

private lemma complex_transform {p : ℝ} (hp : 0 < p) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), integrand (p - 1) s t) =
      exp (-(p : ℂ) * log s) * (Gamma p : ℂ) := by
  let U : Set ℂ := {w | 0 < w.re}
  let F : ℂ → ℂ := fun w => ∫ t in Ioi (0 : ℝ), integrand (p - 1) w t
  let G : ℂ → ℂ := fun w => exp (-(p : ℂ) * log w) * (Gamma p : ℂ)
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hF : AnalyticOnNhd ℂ F U := DifferentiableOn.analyticOnNhd
    (fun _ hw => (differentiable_transform hp hw).differentiableWithinAt) ho
  have hG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro w hw
    have hlog := differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hw))
    exact ((hlog.const_mul (-(p : ℂ))).cexp.mul_const (Gamma p : ℂ)).differentiableWithinAt
  have hlim : Tendsto ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [ofReal_one] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (1 : ℝ))
          (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with r hr
      change (r : ℂ) ≠ (1 : ℂ)
      exact_mod_cast (ne_of_gt (show 1 < r from hr))
  have he : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    apply hlim.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with r hr
    exact positive_real_transform hp (lt_trans zero_lt_one hr)
  exact hF.eqOn_of_preconnected_of_frequently_eq hG
    (convex_halfSpace_re_gt (r := 0)).isPreconnected (by simp [U]) he hs

end OMA.GammaLaplace

open OMA.GammaLaplace

theorem OMA.solution : OMA.R_mo_220144_R1.H3 := by
  intro p hp s hs
  simp only [ofReal_div, ← mul_div_assoc]
  change (∫ t in Ioi (0 : ℝ), integrand (p - 1) s t / (Gamma p : ℂ)) = _
  have hG : (Gamma p : ℂ) ≠ 0 := by exact_mod_cast (Gamma_pos_of_pos hp).ne'
  rw [integral_div, complex_transform hp hs, mul_div_cancel_right₀ _ hG]
