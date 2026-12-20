import OMAStatements.S_mo_477765
import Mathlib

open Nat Finset

-- Problem: MO 477765, at most [G:H] automorphic images of H covering G force H = G.
-- Upstream: formal-conjectures statements/mo-477765.lean:0 (declaration OMA.S_mo_477765.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `t` be the finite set of images `a(H)`, `a ∈ A`, and `c = |t| ≤ [G:H]`. Each image has
`|H|` elements and contains `1`, and every `x ≠ 1` lies in some image, so
`|G| - 1 ≤ c (|H| - 1) ≤ [G:H] (|H| - 1) = |G| - [G:H]`. Hence `[G:H] ≤ 1`, i.e. `H = ⊤`. -/

namespace MO477765Aux

theorem solve : type_of% @OMA.S_mo_477765.main := by
  intro G _ _ A H hcov hc
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨s, hs⟩ : ∃ s : Subgroup G → Finset G, ∀ k x, x ∈ s k ↔ x ∈ k :=
    ⟨fun k => Finset.univ.filter (fun x => x ∈ k), fun k x => by simp⟩
  have hsc : ∀ k : Subgroup G, (s k).card = Nat.card k := by
    intro k
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => hs k x))
  obtain ⟨t, ht⟩ : ∃ t : Finset (Subgroup G),
      ∀ k, k ∈ t ↔ ∃ a : A, H.map a.val.toMonoidHom = k :=
    ⟨Finset.univ.image (fun a : A => H.map a.val.toMonoidHom), fun k => by simp⟩
  have htc : Nat.card {k : Subgroup G // ∃ a : A, H.map a.val.toMonoidHom = k} = t.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun k => (ht k).symm))
  have hck : ∀ a : A, Nat.card (H.map a.val.toMonoidHom) = Nat.Nat.card H := fun a =>
    Subgroup.card_map_of_injective a.val.injective
  have ke : Nat.card G - 1 ≤ t.card * (Nat.card H - 1) := by
    have hu : (Finset.univ.erase (1 : G)).card = Nat.card G - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ,
        Nat.card_eq_fintype_card]
    have hsb : Finset.univ.erase (1 : G) ⊆ t.biUnion (fun k => (s k).erase 1) := by
      intro x hx
      rw [mem_erase] at hx
      obtain ⟨a, h, hx'⟩ := hcov x
      rw [mem_biUnion]
      refine ⟨H.map a.val.toMonoidHom, (ht _).2 ⟨a, rfl⟩, ?_⟩
      rw [mem_erase, hs]
      exact ⟨hx.1, Subgroup.mem_map.2 ⟨h.val, h.2, hx'⟩⟩
    have hsm : ∑ k ∈ t, ((s k).erase 1).card = t.card * (Nat.card H - 1) := by
      rw [sum_congr rfl (g := fun _ => Nat.card H - 1), sum_const, smul_eq_mul]
      intro k hk
      obtain ⟨a, rfl⟩ := (ht k).1 hk
      rw [card_erase_of_mem ((hs _ _).2 (one_mem _)), hsc, hck]
    calc Nat.card G - 1 = (Finset.univ.erase (1 : G)).card := hu.symm
      _ ≤ (t.biUnion (fun k => (s k).erase 1)).card := card_le_card hsb
      _ ≤ ∑ k ∈ t, ((s k).erase 1).card := card_biUnion_le
      _ = t.card * (Nat.card H - 1) := hsm
  have a : t.card * (Nat.card H - 1) ≤ H.index * (Nat.card H - 1) :=
    mul_le_mul_right _ (htc ▸ hc)
  have b : H.index * (Nat.card H - 1) = H.index * Nat.card H - H.index := mul_sub_one _ _
  have c : H.index * Nat.card H = Nat.card G := Subgroup.index_mul_Nat.card H
  have hg : 0 < Nat.card G := card_pos
  have hi : H.index ≤ Nat.card G := le_of_dvd hg (Dvd.intro _ c)
  have hz : H.index ≠ 0 := by
    intro z
    rw [z, zero_mul] at c
    omega
  have d : Nat.card G - 1 ≤ Nat.card G - H.index := by
    calc Nat.card G - 1 ≤ t.card * (Nat.card H - 1) := ke
      _ ≤ H.index * (Nat.card H - 1) := a
      _ = H.index * Nat.card H - H.index := b
      _ = Nat.card G - H.index := by rw [c]
  exact Subgroup.index_eq_one.1 (by omega)

end MO477765Aux

theorem OMA.solution : type_of% @OMA.S_mo_477765.main := MO477765Aux.solve
