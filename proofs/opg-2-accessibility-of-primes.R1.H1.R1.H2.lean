import OMAReductions.R_opg_2_accessibility_of_primes_R1_H1_R1

theorem OMA.solution : OMA.R_opg_2_accessibility_of_primes_R1_H1_R1.H2 := by
  intro ε hε _
  refine ⟨{2, 3}, fun p => if p = 2 then 2 / 3 else if p = 3 then 1 / 3 else 0, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · norm_num [Finset.sum_insert, Finset.sum_singleton]
  · intro θ
    simp only [Finset.sum_insert, Finset.sum_singleton]
    norm_num
    have hcos := Real.cos_two_mul (2 * Real.pi * θ)
    rw [show 2 * Real.pi * 2 * θ = 2 * (2 * Real.pi * θ) by ring, hcos]
    nlinarith [sq_nonneg (Real.cos (2 * Real.pi * θ) + 1 / 2)]
