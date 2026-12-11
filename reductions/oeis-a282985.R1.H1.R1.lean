import OMAReductions.R_oeis_a282985_R1

/-!
Rule 541 has a simple quadrant parity formula away from the origin.  This
reduction isolates the finite generation-30 base case from the tail formula
for all later generations.  The same tail formula also covers the sibling
corner hypothesis H3.
-/

namespace OMA.R_oeis_a282985_R1_H1_R1

open OMA.S_oeis_a282985

/-- The closed generation-30 instance of the corner exclusion. -/
def H2 : Prop :=
  ¬ (cell 541 30 7 2 = true ∧ cell 541 30 8 3 = true)

/-- The quadrant parity formula for every later generation. -/
def H1 : Prop := ∀ (t x y : ℕ), 31 ≤ t → max x y ≤ t → (x, y) ≠ (0, 0) →
  cell 541 t (x : ℤ) (y : ℤ) = decide ((t + max x y) % 2 = 0)

theorem main : H1 → H2 → OMA.R_oeis_a282985_R1.H1 := by
  intro tail base t ht hodd
  by_cases h30 : t = 30
  · subst t
    exact base
  · have ht31 : 31 ≤ t := by omega
    have h7 := tail t 7 2 ht31 (by omega) (by decide)
    have h8 := tail t 8 3 ht31 (by omega) (by decide)
    have hp7 : (t + max 7 2) % 2 = 0 := by omega
    have hp8 : (t + max 8 3) % 2 ≠ 0 := by omega
    norm_num at h7 h8 hp7 hp8
    rw [h7, h8, hp7, hp8]
    simp

end OMA.R_oeis_a282985_R1_H1_R1
