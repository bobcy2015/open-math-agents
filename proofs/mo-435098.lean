import OMAStatements.S_mo_435098
import Mathlib

namespace OMA.W238

open Polynomial Matrix in Finset Real
theorem detU_ne (m : ℕ) (c : Fin m → ℝ) (hc : Function.Injective c) :
    (of fun i j : Fin m => (Chebyshev.U ℝ (j : ℕ)).eval (c i)).det ≠ 0 := by
  rw [eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials c
    (fun j : Fin m => Chebyshev.U ℝ (j : ℕ)) (fun i => by simp)]
  rw [det_mul]
  refine mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hc) ?_
  rw [det_of_isUpperTriangular]
  · rw [prod_ne_zero_iff]
    intro i _
    simp only [of_apply]
    have h1 := Chebyshev.leadingCoeff_U_natCast ℝ (i : ℕ)
    have h2 := Chebyshev.natDegree_U_natCast ℝ (i : ℕ)
    rw [leadingCoeff, h2] at h1
    rw [h1]; positivity
  · intro i j hij
    simp only [of_apply]
    apply coeff_eq_zero_of_natDegree_lt
    rw [Chebyshev.natDegree_U_natCast]
    exact hij

theorem sum_two (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (2 * m), f i = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih, sum_range_succ]
    ring

theorem sum_fin_two (m : ℕ) (g : Fin (2 * m) → ℝ) :
    ∑ k, g k = ∑ a : Fin m, (g ⟨2 * a.val, by omega⟩ + g ⟨2 * a.val + 1, by omega⟩) := by
  let f : ℕ → ℝ := fun k => if h : k < 2 * m then g ⟨k, h⟩ else 0
  have h1 : ∑ k, g k = ∑ k : Fin (2 * m), f k := by
    refine sum_congr rfl fun k _ => ?_
    simp [f, k.isLt]
  have h2 : ∑ a : Fin m, (g ⟨2 * a.val, by omega⟩ + g ⟨2 * a.val + 1, by omega⟩)
      = ∑ a : Fin m, (f (2 * a) + f (2 * a + 1)) := by
    refine sum_congr rfl fun a _ => ?_
    have := a.isLt
    simp [f, show 2 * a.val < 2 * m by omega, show 2 * a.val + 1 < 2 * m by omega]
  rw [h1, h2, Fin.sum_univ_eq_sum_range (fun k => f k),
    Fin.sum_univ_eq_sum_range (fun a => f (2 * a) + f (2 * a + 1)), sum_two]

theorem det_ne (m : ℕ) : (OMA.S_mo_435098.dstVSub m).det ≠ 0 := by
  set θ : Fin m → ℝ := fun b => 2 * (2 * (b : ℝ) + 1) * pi / (2 * (m : ℝ) + 1 / 2) with hθ
  have hN : (0 : ℝ) < 2 * (m : ℝ) + 1 / 2 := by positivity
  have hpi := pi_pos
  have key : OMA.S_mo_435098.dstVSub m =
      transpose (of fun i j : Fin m =>
        (Polynomial.Chebyshev.U ℝ (j : ℕ)).eval (cos (θ i))) *
        diagonal (fun b => sin (θ b)) := by
    ext a b
    rw [mul_diagonal]
    simp only [transpose_apply, of_apply]
    have := Polynomial.Chebyshev.U_real_cos (θ b) (a : ℕ)
    simp only [Int.cast_natCast] at this
    rw [this]
    simp only [OMA.S_mo_435098.dstVSub, OMA.S_mo_435098.dstV, of_apply]
    congr 1
    simp only [hθ]
    push_cast
    field_simp
    ring
  rw [key, det_mul, det_transpose, det_diagonal]
  refine mul_ne_zero (detU_ne m _ ?_) ?_
  · intro b c hbc
    simp only at hbc
    obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp hbc
    have hb := b.isLt
    have hc := c.isLt
    apply Fin.ext
    rcases hk with hk | hk
    · have e : 4 * ((c : ℝ) - b) = k * (4 * m + 1) := by
        simp only [hθ] at hk
        field_simp at hk
        nlinarith
      have e' : 4 * ((c : ℤ) - b) = k * (4 * m + 1) := by exact_mod_cast e
      rcases lt_trichotomy k 0 with h | h | h
      · have : k * (4 * (m : ℤ) + 1) ≤ -(4 * m + 1) := by nlinarith
        omega
      · subst h; omega
      · have : k * (4 * (m : ℤ) + 1) ≥ (4 * m + 1) := by nlinarith
        omega
    · have e : 4 * ((c : ℝ) + b + 1) = k * (4 * m + 1) := by
        simp only [hθ] at hk
        field_simp at hk
        nlinarith
      have e' : 4 * ((c : ℤ) + b + 1) = k * (4 * m + 1) := by exact_mod_cast e
      rcases lt_trichotomy k 1 with h | h | h
      · have : k * (4 * (m : ℤ) + 1) ≤ 0 := by nlinarith
        omega
      · subst h; omega
      · have : k * (4 * (m : ℤ) + 1) ≥ 2 * (4 * m + 1) := by nlinarith
        omega
  · rw [prod_ne_zero_iff]
    intro b _ h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    have hb := b.isLt
    have e : k * (4 * (m : ℝ) + 1) = 4 * (2 * b + 1) := by
      simp only [hθ] at hk
      field_simp at hk
      nlinarith
    have e' : k * (4 * (m : ℤ) + 1) = 4 * (2 * b + 1) := by exact_mod_cast e
    rcases lt_trichotomy k 1 with h | h | h
    · have : k * (4 * (m : ℤ) + 1) ≤ 0 := by nlinarith
      omega
    · subst h; omega
    · have : k * (4 * (m : ℤ) + 1) ≥ 2 * (4 * m + 1) := by nlinarith
      omega

end OMA.W238

theorem OMA.solution : type_of% @OMA.S_mo_435098.main := by
  intro m hm
  refine ⟨OMA.W238.det_ne m, ?_⟩
  set S := OMA.S_mo_435098.dstV (2 * m) with hS
  set N := OMA.S_mo_435098.dstVSub m with hNdef
  let w : Fin (2 * m) → ℝ := fun j =>
    sin (2 * ((j.val : ℝ) + 1) * pi / ((2 * m : ℝ) + 1 / 2))
  let r : Fin m → ℝ := fun b =>
    (if b.val = 0 then 1 else 0) -
      ∑ a : Fin m, w ⟨2 * a.val, by omega⟩ * S ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩
  let u : Fin m → ℝ := vecMul r N⁻¹
  have hu : vecMul u N = r := by
    simp only [u, vecMul_vecMul]
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (OMA.W238.det_ne m)), vecMul_one]
  refine ⟨fun k => if Even k.val then w k else u ⟨k.val / 2, by omega⟩, ?_, ?_⟩
  · intro j hj
    simp [hj, w]
  · intro l hl
    obtain ⟨lv, hlt⟩ := l
    obtain ⟨b, hb⟩ := hl
    simp only at hb
    have hb2 : lv = 2 * b := by omega
    subst hb2
    have hbm : b < m := by omega
    rw [OMA.W238.sum_fin_two]
    have h1 : ∀ a : Fin m, Even (2 * a.val) := fun a => even_two_mul _
    have h2 : ∀ a : Fin m, ¬ Even (2 * a.val + 1) := fun a => by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one _
    simp only [h1, h2, if_true, if_false]
    rw [sum_add_distrib]
    have h3 : ∀ a : Fin m, (⟨(2 * a.val + 1) / 2, by omega⟩ : Fin m) = a := fun a => by
      ext; simp only; omega
    simp only [h3]
    have h4 := congrFun hu ⟨b, hbm⟩
    simp only [vecMul, dotProduct, r] at h4
    have h5 : ∀ a : Fin m, N a ⟨b, hbm⟩ = S ⟨2 * a.val + 1, by omega⟩ ⟨2 * b, by omega⟩ := fun a => rfl
    simp only [h5] at h4
    rw [h4]
    split_ifs with h6 h7 h7
    · ring
    · omega
    · omega
    · ring
