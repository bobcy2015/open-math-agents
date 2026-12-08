import OMAReductions.R_opg_2_accessibility_of_primes_R1_H1_R1

theorem OMA.solution : OMA.R_opg_2_accessibility_of_primes_R1_H1_R1.H1 := by
  intro ε hε
  refine ⟨{2}, fun _ => 1, ?_, ?_, ?_⟩
  · intro p hp
    have hp2 : p = 2 := by simpa using hp
    subst p
    exact Nat.prime_two
  · simp
  · intro θ
    simp only [Finset.sum_singleton]
    norm_num
    have hcos := Real.neg_one_le_cos (2 * Real.pi * θ)
    linarith
