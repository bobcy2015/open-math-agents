import OMAReductions.R_oeis_a279144_R1_H2_R2

/-! The transverse parity condition is the conjunction of three dark-cell
invariants.  Keeping them separate allows each local cone to be certified
independently. -/

namespace OMA.R_oeis_a279144_R1_H2_R2_H2_R1

open OMA.S_oeis_a279144

def H1 : Prop := ∀ t : ℕ, 12 ≤ t → cell 137 t 6 1 = false

def H2 : Prop := ∀ t : ℕ, 12 ≤ t → cell 137 t 8 1 = false

def H3 : Prop := ∀ t : ℕ, 12 ≤ t → cell 137 t 7 2 = false

theorem main : H1 → H2 → H3 → OMA.R_oeis_a279144_R1_H2_R2.H2 := by
  intro h6 h8 h7 t ht
  rw [h6 t ht, h8 t ht, h7 t ht]
  rfl

end OMA.R_oeis_a279144_R1_H2_R2_H2_R1
