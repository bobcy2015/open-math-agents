import OMAStatements.S_mo_459359

open OMA.S_mo_459359 Set Finset Metric Real Complex

private noncomputable def pm {k : ℕ} (x y : Src k) : Dst k :=
  (inner ℝ x.1 y.1 - ∑ i, inner ℝ (x.2 i) (y.2 i), fun i => 2 * x.1 * y.2 i)

private lemma pm_diag {k : ℕ} (z : ℂ) (v : Fin k → ℂ) :
    pm (z, v) (z, v) = (normSq z - ∑ i, normSq (v i), fun i => 2 * z * v i) := by
  simp [pm, sq_norm]

private lemma pm_bilin (k : ℕ) : IsBilinearMap ℝ (@pm k) := by
  constructor <;> intros <;> apply Prod.ext
  case smul_left.fst c x y =>
    change inner ℝ (c • x.1) y.1 - (∑ i, inner ℝ (c • x.2 i) (y.2 i)) =
      c * (inner ℝ x.1 y.1 - ∑ i, inner ℝ (x.2 i) (y.2 i))
    simp only [real_inner_smul_left, mul_sub, mul_sum]
  case smul_right.fst c x y =>
    change inner ℝ x.1 (c • y.1) - (∑ i, inner ℝ (x.2 i) (c • y.2 i)) =
      c * (inner ℝ x.1 y.1 - ∑ i, inner ℝ (x.2 i) (y.2 i))
    simp only [real_inner_smul_right, mul_sub, mul_sum]
  all_goals first
    | solve | simp [pm, inner_add_left, inner_add_right, sum_add_distrib]; ring
    | solve | funext i; simp [pm, real_smul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_459359.main := by
  intro k; refine ⟨?_, fun hk => ⟨(pm_bilin k).toLinearMap, ?_⟩⟩
  · rintro ⟨B, h⟩
    by_contra! hz; obtain rfl : k = 0 := by omega
    let g (z : ℂ) := (B (z, 0) (z, 0)).1
    have hg : Continuous g := by
      change Continuous fun z : ℂ => (B.toContinuousBilinearMap (z, 0) (z, 0)).1; fun_prop
    have hit (t : ℝ) (ht : t ^ 2 = 1) : ∃ z ∈ sphere (0 : ℂ) 1, g z = t := by
      obtain ⟨⟨z, v⟩, hz1, hb⟩ := h ▸ (by simpa [targetSphere] using ht : (t, 0) ∈ targetSphere 0)
      rw [Subsingleton.elim v 0] at hz1 hb
      have hz2 : ‖z‖ ^ 2 = 1 := by simpa [sourceSphere, normSq_eq_norm_sq] using hz1
      exact ⟨z, by rw [mem_sphere, dist_zero_right]; nlinarith [norm_nonneg z], congrArg Prod.fst hb⟩
    obtain ⟨a, ha, hga⟩ := hit (-1) (by norm_num)
    obtain ⟨b, hb, hgb⟩ := hit 1 (by norm_num)
    obtain ⟨z, hz, hgz⟩ := (isPreconnected_sphere (E := ℂ) (by rw [rank_real_complex]; norm_num) 0 1).intermediate_value
      ha hb hg.continuousOn (by simp [hga, hgb] : (0 : ℝ) ∈ Icc (g a) (g b))
    have hm : B (z, 0) (z, 0) ∈ targetSphere 0 := h ▸ mem_image_of_mem _ (by
      rw [mem_sphere, dist_zero_right] at hz; simp [sourceSphere, normSq_eq_norm_sq, hz])
    change (B (z, 0) (z, 0)).1 ^ 2 + _ = 1 at hm
    rw [show (B (z, 0) (z, 0)).1 = 0 from hgz] at hm; simp at hm
  · have h4 : normSq 2 = 4 := by norm_num [normSq_apply]
    ext ⟨t, v⟩; refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨⟨z, w⟩, hx, he⟩
      change normSq z + _ = 1 at hx
      change pm (z, w) (z, w) = (t, v) at he
      rw [pm_diag] at he; cases he
      change (_ - _) ^ 2 + ∑ i, normSq (2 * z * w i) = 1
      simp only [map_mul, h4, ← mul_sum]
      nlinarith [congrArg (· ^ 2) hx]
    · change t ^ 2 + ∑ i, normSq (v i) = 1 at hy
      have hn : 0 ≤ ∑ i, normSq (v i) := sum_nonneg fun i _ => normSq_nonneg _
      by_cases ht : t = -1
      · subst ht
        have hv : v = 0 := funext fun i => Complex.normSq_eq_zero.mp
          ((sum_eq_zero_iff_of_nonneg fun j _ => normSq_nonneg _).mp (by linarith) i (mem_univ _))
        subst hv; classical
        refine ⟨(0, Pi.single ⟨0, hk⟩ 1), by simp [sourceSphere, Pi.single_apply], ?_⟩
        change pm _ _ = _; rw [pm_diag]; ext <;> simp [Pi.single_apply]
      · have ht' : 0 < (1 + t) / 2 := by
          have : -1 ≤ t := by nlinarith [sq_nonneg (t + 1)]
          rcases this.eq_or_lt with e | e; · exact (ht e.symm).elim
          · linarith
        let a := sqrt ((1 + t) / 2)
        have ha : 0 < a := Real.sqrt_pos.2 ht'
        have ha2 : a ^ 2 = (1 + t) / 2 := sq_sqrt ht'.le
        let w (i : Fin k) : ℂ := v i / (2 * a)
        have hw : (∑ i, normSq (w i)) = (1 - t) / 2 := by
          simp only [w, normSq_div, map_mul, h4, normSq_ofReal, ← sum_div]
          exact (div_eq_iff (by positivity)).2 (by nlinarith [congrArg ((1 - t) * ·) ha2])
        refine ⟨(a, w), by change normSq (a : ℂ) + _ = 1; rw [normSq_ofReal, hw]; nlinarith, ?_⟩
        change pm (a, w) (a, w) = _; rw [pm_diag]
        refine Prod.ext (by simp [normSq_ofReal, hw]; nlinarith) (funext fun i => ?_)
        have hne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
        dsimp [w]; field_simp
