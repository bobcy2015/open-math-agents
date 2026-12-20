import OMAReductions.R_Erdos701_erdos_701_R1

/-! Relabel the support and compare the two finite families by injections. -/

open Cardinal Set Function Finset Subtype

private theorem size_of_map {X Y : Type} {A : Set X} {B : Set Y} (f : X → Y)
    (maps : MapsTo f A B) (inj : InjOn f A) : #A ≤ #B :=
  mk_le_of_injective (f := fun a : A => (⟨f a, maps a.2⟩ : B))
    (fun a b e => ext (inj a.2 b.2 (congrArg val e)))

theorem OMA.solution : OMA.R_Erdos701_erdos_701_R1.H1 := by
  classical
  intro h2 X _ _ F hF
  set s : Finset X := univ.filter (fun x => ({x} : Set X) ∈ F) with hs
  have hsupp : ∀ A ∈ F, ∀ y ∈ A, y ∈ s := by
    intro A hA y hy
    simp only [hs, mem_filter, mem_univ, true_and]
    exact hF (singleton_subset_iff.mpr hy) hA
  by_cases hm : 1 ≤ s.card
  · let g : Fin s.card → X := fun j => (s.equivFin.symm j : X)
    have hg : Injective g := val_injective.comp s.equivFin.symm.injective
    have hgs : ∀ j, g j ∈ s := fun j => (s.equivFin.symm j).2
    have hrange : ∀ y ∈ s, ∃ j, g j = y := by
      intro y hy
      exact ⟨s.equivFin ⟨y, hy⟩, by simp [g]⟩
    let φ : Finset (Fin s.card) → Set X := fun T => g '' (T : Set (Fin s.card))
    have hφinj : Injective φ := fun T T' h =>
      coe_injective ((image_injective.mpr hg) h)
    let ψ : Set X → Finset (Fin s.card) := fun A => univ.filter (fun j => g j ∈ A)
    have hφψ : ∀ A ∈ F, φ (ψ A) = A := by
      intro A hA
      ext y
      simp only [φ, ψ, coe_filter, mem_univ, true_and, mem_image,
        mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hy
        obtain ⟨j, rfl⟩ := hrange y (hsupp A hA y hy)
        exact ⟨j, hy, rfl⟩
    let Fc : Finset (Finset (Fin s.card)) := univ.filter (fun T => φ T ∈ F)
    have hmemFc : ∀ T, T ∈ Fc ↔ φ T ∈ F := by
      intro T
      simp [Fc]
    have hFc_down : ∀ A ∈ Fc, ∀ B, B ⊆ A → B ∈ Fc := by
      intro A hA B hBA
      rw [hmemFc] at hA ⊢
      exact hF (image_mono (coe_subset.mpr hBA)) hA
    have hFc_single : ∀ i : Fin s.card, ({i} : Finset (Fin s.card)) ∈ Fc := by
      intro i
      rw [hmemFc]
      simpa [φ, hs] using hgs i
    obtain ⟨i, hi⟩ := h2 s.card hm Fc hFc_down hFc_single
    refine ⟨g i, ?_⟩
    intro F' hF'F hint
    let G : Finset (Finset (Fin s.card)) := Fc.filter (fun T => ∃ A ∈ F', A ⊆ φ T)
    have hmemG : ∀ T, T ∈ G ↔ T ∈ Fc ∧ ∃ A ∈ F', A ⊆ φ T := by
      intro T
      simp [G]
    have hGsub : G ⊆ Fc := filter_subset _ _
    have hGint : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty := by
      intro T hT T' hT'
      rw [hmemG] at hT hT'
      obtain ⟨-, A, hA, hAT⟩ := hT
      obtain ⟨-, A', hA', hAT'⟩ := hT'
      obtain ⟨y, hyA, hyA'⟩ := not_disjoint_iff.1 (hint hA hA')
      obtain ⟨j, hj, rfl⟩ := hAT hyA
      obtain ⟨j', hj', hjj⟩ := hAT' hyA'
      have := hg hjj
      subst this
      exact ⟨j', mem_inter.mpr ⟨hj, hj'⟩⟩
    have hGup : ∀ A ∈ G, ∀ B ∈ Fc, A ⊆ B → B ∈ G := by
      intro T hT T' hT' hTT'
      rw [hmemG] at hT ⊢
      obtain ⟨-, A, hA, hAT⟩ := hT
      exact ⟨hT', A, hA, hAT.trans (image_mono (coe_subset.mpr hTT'))⟩
    have hcard := hi G hGsub hGint hGup
    have hψG : ∀ A ∈ F', ψ A ∈ G := by
      intro A hA
      rw [hmemG, hmemFc, hφψ A (hF'F hA)]
      exact ⟨hF'F hA, A, hA, le_rfl⟩
    have hfilt : ∀ T ∈ Fc.filter (fun A => i ∈ A), φ T ∈ {A : Set X | A ∈ F ∧ g i ∈ A} := by
      intro T hT
      rw [mem_filter, hmemFc] at hT
      exact ⟨hT.1, mem_image_of_mem g (mem_coe.mpr hT.2)⟩
    calc #F' ≤ #(G : Set _) := size_of_map ψ (by intro A hA; exact hψG A hA) (by
          intro A hA B hB e
          simpa only [hφψ A (hF'F hA), hφψ B (hF'F hB)] using congrArg φ e)
         _ = G.card := mk_coe_finset
         _ ≤ (Fc.filter fun T => i ∈ T).card := by exact_mod_cast hcard
         _ = #((Fc.filter fun T => i ∈ T) : Set _) := mk_coe_finset.symm
         _ ≤ _ := size_of_map φ (by intro T hT; exact hfilt T hT) hφinj.injOn
  · obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨x, ?_⟩
    intro F' hF'F hint
    have hempty : F' = ∅ := by
      ext A
      simp only [mem_empty_iff_false, iff_false]
      intro hA
      rcases eq_empty_or_nonempty A with h | ⟨y, hy⟩
      · subst h
        exact hint hA hA (disjoint_empty _)
      · exact hm (card_pos.mpr ⟨y, hsupp A (hF'F hA) y hy⟩)
    rw [hempty]
    simp

