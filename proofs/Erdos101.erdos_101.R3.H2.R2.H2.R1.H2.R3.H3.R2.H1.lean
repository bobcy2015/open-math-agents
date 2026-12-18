import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R2
-- Credit: @bobcy2015
-- H1 := ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → (A ∪ B).card = A.card + B.card

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2.H1 := by
  intro A B h
  exact Finset.card_union_of_disjoint h

