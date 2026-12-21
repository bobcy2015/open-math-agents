import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1

open Finset Nat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro c B S hc primes support bound
  let D (p r : ℕ) := r ∈ (1+p).primeFactors ∧ Odd r
  let f (p : ℕ) := if h : ∃ r, D p r then h.choose else 0
  have spec {p : ℕ} (h : ∃ r, D p r) : D p (f p) := by
    simpa [f, h] using h.choose_spec
  let P (A : Finset ℕ) := A.image f ⊆ S ∧ Disjoint A (A.image f) ∧
    Set.InjOn f A ∧ ∀ p ∈ A, D p (f p)
  let M := S.powerset.filter P
  have empty : ∅ ∈ M := by simp [M, P, Set.injOn_empty]
  obtain ⟨A, hA, maximal⟩ := exists_max_image M card ⟨_, empty⟩
  obtain ⟨sub, img, dis, inj, valid⟩ := Finset.mem_filter.mp hA
  have subS := Finset.mem_powerset.mp sub
  have size := bound A f subS img dis inj (fun p hp => dvd_of_mem_primeFactors (valid p hp).1)
  let E := A ∪ A.image f
  let K := c.primeFactors.filter (fun r => Odd r)
  let F := E.filter (fun p => ∃ r, D p r)
  refine ⟨K ∪ E ∪ F.image f, ?_, ?_, ?_⟩
  · have he : E.card ≤ 2*B := by
      have := card_union_le A (A.image f)
      have := Finset.card_image_le (s := A) (f := f)
      dsimp [E]
      omega
    have hk := card_le_card (show K ⊆ c.primeFactors from filter_subset _ _)
    have hf := card_le_card (show F ⊆ E from filter_subset _ _)
    have hi := Finset.card_image_le (s := F) (f := f)
    have h₁ := card_union_le K E
    have h₂ := card_union_le (K ∪ E) (F.image f)
    change K.card ≤ c.primeFactors.card at hk
    omega
  · intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · rcases Finset.mem_union.mp h with hk | he
      · exact ⟨prime_of_mem_primeFactors (Finset.mem_filter.mp hk).1,
          (Finset.mem_filter.mp hk).2⟩
      · exact primes r (union_subset subS img he)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      have hv := spec (Finset.mem_filter.mp hp).2
      exact ⟨prime_of_mem_primeFactors hv.1, hv.2⟩
  · intro p hp hex
    have hv := spec hex
    refine ⟨f p, ?_, dvd_of_mem_primeFactors hv.1⟩
    by_cases pe : p ∈ E
    · exact mem_union_right _ (mem_image_of_mem _ (Finset.mem_filter.mpr ⟨pe, hex⟩))
    by_cases fe : f p ∈ E
    · exact mem_union_left _ (mem_union_right _ fe)
    rcases support p hp (f p) hv.1 hv.2 with core | inside
    · exact mem_union_left _ (mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime_of_mem_primeFactors hv.1, core, hc.ne'⟩, hv.2⟩))
    have pa : p ∉ A := fun h => pe (mem_union_left _ h)
    have pi : p ∉ A.image f := fun h => pe (mem_union_right _ h)
    have fa : f p ∉ A := fun h => fe (mem_union_left _ h)
    have fi : f p ∉ A.image f := fun h => fe (mem_union_right _ h)
    have diff : p ≠ f p := by
      intro eq
      have hd := dvd_of_mem_primeFactors hv.1
      have hd' : p ∣ 1 + p := by rw [← eq] at hd; exact hd
      have hd1 : p ∣ 1 := (Nat.dvd_add_iff_left (dvd_refl p)).2 hd'
      exact (primes p hp).1.not_dvd_one hd1
    have more : insert p A ∈ M := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (insert_subset hp subS), ?_⟩
      dsimp [P]
      rw [image_insert]
      refine ⟨insert_subset inside img, ?_, ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro x hx hy
        rcases Finset.mem_insert.mp hx with rfl | hxa <;>
          rcases Finset.mem_insert.mp hy with eq | hy
        · exact diff eq
        · exact pi hy
        · exact fa (eq ▸ hxa)
        · exact Finset.disjoint_left.mp dis hxa hy
      · intro x hx y hy eq
        change x ∈ insert p A at hx
        change y ∈ insert p A at hy
        rcases Finset.mem_insert.mp hx with rfl | hxa <;>
          rcases Finset.mem_insert.mp hy with rfl | hy
        · rfl
        · exact (fi (eq.symm ▸ mem_image_of_mem f hy)).elim
        · exact (fi (eq ▸ mem_image_of_mem f hxa)).elim
        · exact inj hxa hy eq
      · simpa [forall_mem_insert] using And.intro hv valid
    have contra := maximal (insert p A) more
    rw [card_insert_of_notMem pa] at contra
    omega
