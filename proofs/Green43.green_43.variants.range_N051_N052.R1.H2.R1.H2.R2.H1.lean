import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R2

-- Source: https://github.com/vincentkoc/solved-conjectures/blob/main/proofs/open-math-agents/Green43.green_43.variants.range_N051_N052.R1.H2.R1.H2.R1.H1.lean

namespace Green43PrimePairWindow

theorem pair_budget (N : ℕ) (S : Set (ℕ × ℕ))
    (h : ∀ x ∈ S, 0 < x.1 ∧ x.1 ≤ x.2 ∧ x.2 ^ 100 < N ^ 52) :
    S.ncard ^ 25 ≤ N ^ 26 := by
  classical
  let K := (Finset.Icc 1 (N ^ 52)).filter fun q => q ^ 100 < N ^ 52
  have second (x : ℕ × ℕ) (hx : x ∈ S) : x.2 ∈ K := by
    obtain ⟨hp, hpq, hq⟩ := h x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp.trans_le hpq, (Nat.le_pow (by decide : 0 < 100)).trans hq.le⟩, hq⟩
  by_cases hK : K.Nonempty
  · let t := K.max' hK
    have ht : t ^ 100 < N ^ 52 := (Finset.mem_filter.mp (K.max'_mem hK)).2
    have hhalf : t ^ 50 ≤ N ^ 26 := by
      by_contra! hl
      have hh := Nat.pow_le_pow_left hl.le 2
      rw [← pow_mul, ← pow_mul] at hh
      exact ht.not_ge hh
    let I := Finset.Icc 1 t
    have inc : S ⊆ (↑(I ×ˢ I) : Set (ℕ × ℕ)) := by
      intro x hx
      obtain ⟨hp, hpq, _⟩ := h x hx
      have hqt := K.le_max' x.2 (second x hx)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp, hpq.trans hqt⟩,
         Finset.mem_Icc.mpr ⟨hp.trans_le hpq, hqt⟩⟩
    have hc : S.ncard ≤ t ^ 2 := by
      have bound := Set.ncard_le_ncard inc (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Finset.card_product] at bound
      simpa [I, pow_two] using bound
    calc
      S.ncard ^ 25 ≤ (t ^ 2) ^ 25 := Nat.pow_le_pow_left hc _
      _ = t ^ 50 := (pow_mul t 2 25).symm
      _ ≤ N ^ 26 := hhalf
  · have he : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hK ⟨x.2, second x hx⟩
    simp [he]

end Green43PrimePairWindow

theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R2.H1 := by
  refine ⟨1, ?_⟩
  intro N hN a
  let S : Set (ℕ × ℕ) := {pq | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
    N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
    ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
      (pq.2 : ℤ) ∣ n - a pq.2}
  exact Green43PrimePairWindow.pair_budget N S fun _ h =>
    ⟨h.1.pos, h.2.2.1.le, h.2.2.2.2.1⟩

