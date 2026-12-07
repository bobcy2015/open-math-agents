import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4

private lemma full3_of_full2_sq_mul {A Y : ℕ} (hA : 0 < A) (hY : 0 < Y)
    (hf : Nat.Full 2 (A ^ 2 * Y)) : Nat.Full 3 (A ^ 3 * Y ^ 2) := by
  intro p hp
  obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpSq : p ∣ (A ^ 2 * Y) ^ 2 := by
    refine dvd_trans hpDvd ⟨A, ?_⟩
    ring
  have hpAY : p ∣ A ^ 2 * Y := hpPrime.dvd_of_dvd_pow hpSq
  have hp2 : p ^ 2 ∣ A ^ 2 * Y := hf p (hpPrime.mem_primeFactors hpAY (by positivity))
  have hp6 : (p ^ 3) ^ 2 ∣ (A ^ 3 * Y ^ 2) ^ 2 := by
    have h1 : (p ^ 2) ^ 3 ∣ (A ^ 2 * Y) ^ 3 := pow_dvd_pow_of_dvd hp2 3
    have h2 : (A ^ 2 * Y) ^ 3 ∣ (A ^ 3 * Y ^ 2) ^ 2 := ⟨Y, by ring⟩
    have h3 : (p ^ 3) ^ 2 = (p ^ 2) ^ 3 := by ring
    rw [h3]
    exact dvd_trans h1 h2
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hp6

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R4.H1 := by
  intro A Y hA hY hf
  exact full3_of_full2_sq_mul hA hY hf
