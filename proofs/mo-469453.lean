import OMAStatements.S_mo_469453
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
open Complex Matrix

/-!
A four-dimensional counterexample. Let A=diag(0,1,-1,i), let U be the real
Sylvester Hadamard matrix divided by 2, and let B=UAU. Both matrices are normal
and their common spectrum is {0,1,-1,i}. The two commutator determinants are
-1 and 0, respectively, so their ranks differ.

The question was previously answered negatively by Jordan Payette (2024) in
the linked cross-post, using a different explicit real-matrix counterexample:
https://math.stackexchange.com/a/4902130
This proof verifies the Hadamard-conjugate witness against the full source.
-/

namespace OMA.S_mo_469453

open scoped Matrix

noncomputable def al : Fin 4 → ℂ := ![0, 1, -1, I]

noncomputable def av : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal al

noncomputable def ax : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, -1 / 2, 1 / 2, -1 / 2;
     1 / 2, 1 / 2, -1 / 2, -1 / 2;
     1 / 2, -1 / 2, -1 / 2, 1 / 2]

noncomputable def aw : Matrix (Fin 4) (Fin 4) ℂ :=
  ax * av * ax

lemma ao_aj : ax * ax = 1 ∧ axᴴ = ax := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [ax, mul_apply, Fin.sum_univ_succ, one_apply,
      conjTranspose_apply, map_ofNat]

lemma am : IsStarNormal av := by
  refine ⟨?_⟩
  change avᴴ * av = av * avᴴ
  simp [av, diagonal_conjTranspose, diagonal_mul_diagonal, mul_comm]

lemma ar (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    (ax * X * ax) * (ax * Y * ax) = ax * (X * Y) * ax := by
  have hu (Z : Matrix (Fin 4) (Fin 4) ℂ) : ax * (ax * Z) = Z := by
    rw [← mul_assoc, ao_aj.1, one_mul]
  simp only [mul_assoc, hu]

lemma an : IsStarNormal aw := by
  refine ⟨?_⟩
  change awᴴ * aw = aw * awᴴ
  have hb : awᴴ = ax * avᴴ * ax := by
    simp only [aw, conjTranspose_mul, ao_aj.2, mul_assoc]
  rw [hb, aw, ar, ar]
  exact congrArg (fun X => ax * X * ax) am.star_comm_self.eq

noncomputable def ay : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
  ⟨ax, ax, ao_aj.1, ao_aj.1⟩

lemma ai : spectrum ℂ aw = spectrum ℂ av := by
  exact spectrum.units_conjugate (u := ay)

lemma ag :
    ∀ z ∈ spectrum ℂ av, z.im = 0 ∨ ‖z‖ = 1 := by
  intro z hz
  rw [av, spectrum_diagonal] at hz
  obtain ⟨i, rfl⟩ := hz
  fin_cases i <;> simp [al]

lemma ah :
    ∀ z ∈ spectrum ℂ aw, z.im = 0 ∨ ‖z‖ = 1 := by
  rw [ai]
  exact ag

lemma au : aw =
    !![I/4, -1/2-I/4, 1/2-I/4, I/4;
       -1/2-I/4, I/4, I/4, 1/2-I/4;
       1/2-I/4, I/4, I/4, -1/2-I/4;
       I/4, 1/2-I/4, -1/2-I/4, I/4] := by
  ext i j
  change ((ax * diagonal al) * ax) i j = _
  rw [mul_apply]
  simp only [mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [ax, al,
      Fin.sum_univ_succ, ext_iff, mul_re, mul_im,
      div_re, div_im]

lemma aq : av * aw - aw * av =
    !![0, 1/2+I/4, 1/2-I/4, 1/4;
       -1/2-I/4, 0, I/2, 1/4-3*I/4;
       -1/2+I/4, -I/2, 0, 1/4+3*I/4;
       -1/4, -1/4+3*I/4, -1/4-3*I/4, 0] := by
  rw [au]
  ext i j
  simp only [sub_apply, av, diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [al, ext_iff, mul_re, mul_im,
      div_re, div_im]

lemma ae : avᴴ * aw - aw * avᴴ =
    !![0, 1/2+I/4, 1/2-I/4, -1/4;
       -1/2-I/4, 0, I/2, 3/4+I/4;
       -1/2+I/4, -I/2, 0, 3/4-I/4;
       1/4, -3/4-I/4, -3/4+I/4, 0] := by
  rw [au]
  ext i j
  simp only [sub_apply, av, diagonal_conjTranspose,
    diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [al, ext_iff, mul_re, mul_im,
      div_re, div_im, conjTranspose_apply]

lemma ap (i : Fin 4) (j : Fin 3) :
    i.succAbove j =
      (!![1, 2, 3; 0, 2, 3; 0, 1, 3; 0, 1, 2] : Matrix (Fin 4) (Fin 3) (Fin 4)) i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Both commutator determinants, computed by the same determinant expansion. -/
lemma ak_ad :
    (av * aw - aw * av).det = -1 ∧ (avᴴ * aw - aw * avᴴ).det = 0 := by
  rw [aq, ae]
  refine ⟨?_, ?_⟩ <;> rw [det_succ_row_zero] <;>
    simp only [det_fin_three, Fin.sum_univ_succ, submatrix_apply, ap] <;>
    norm_num [cons_val_two, cons_val_three, vecHead, vecTail, Fin.succ,
      ext_iff, mul_re, mul_im, div_re, div_im]

private theorem ab {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : A.rank = Fintype.card ι) : A.det ≠ 0 := by
  have hlin : LinearIndependent ℂ A.col := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    simpa only [Set.finrank, ← A.rank_eq_finrank_span_cols] using h.symm
  exact ((isUnit_iff_isUnit_det A).1
    (Matrix.linearIndependent_cols_iff_isUnit.1 hlin)).ne_zero

lemma af {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (h : A.det = 0) : A.rank < Fintype.card ι := by
  have hle := A.rank_le_card_width
  have hne : A.rank ≠ Fintype.card ι := by
    intro heq
    exact ab A heq h
  exact lt_of_le_of_ne hle hne

lemma aa
    (C D : Matrix (Fin 4) (Fin 4) ℂ) (hC : C.det = -1) (hD : D.det = 0) :
    D.rank < C.rank := by
  have hc : C.rank = 4 := by
    simpa only [Fintype.card_fin] using
      rank_of_det_ne_zero (A := C) (by rw [hC]; exact neg_ne_zero.2 one_ne_zero)
  rw [hc]
  simpa only [Fintype.card_fin] using af D hD

lemma ac :
    (avᴴ * aw - aw * avᴴ).rank <
      (av * aw - aw * av).rank :=
  aa _ _ ak_ad.1 ak_ad.2

end OMA.S_mo_469453

open OMA.S_mo_469453 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469453.main) := by
  intro h
  exact (ne_of_gt ac)
    (h 4 av aw am an ag ah)
