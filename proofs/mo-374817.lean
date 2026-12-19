import OMAStatements.S_mo_374817
open OMA.S_mo_374817
namespace EF
variable {K : Type*} [Field K] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] {S T : Submodule K (∀ i, V i)}
lemma df {n} (x y : ∀ i, V i) : Agree n (x-y) 0 ↔ Agree n x y := by simp [Agree,sub_eq_zero]
lemma ex (h : Full S) (f : S ≃ₗ[K] T) (hf : ∀ n (s : S), Agree n (f s).val 0 ↔ Agree n s.val 0) : ∃ g : (∀ i, V i) →ₗ[K] (∀ i, V i), ∀ n x (s : S), Agree n x s.val → Agree n (g x) (f s).val := by

 have hf' (n) (s t : S) (a : Agree n s.val t.val) : Agree n (f s).val (f t).val :=
  (df _ _).mp (by simpa only [map_sub,Submodule.coe_sub] using (hf n (s - t)).2 ((df _ _).2 a))
 choose p hp using fun i x => h (i+1) x
 let g x i := (f (p i x)).val i
 have sp (n) (x) (s : S) (a : Agree n x s.val) : Agree n (g x) (f s).val := by
  intro i hi
  exact hf' (i+1) _ _ (fun j hj => ((hp i x) j hj).trans (a j (by omega))) i (by omega)
 refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ }, sp⟩
 · intro x y
   funext i
   have a := sp (i+1) (x+y) (p i x + p i y) (fun j hj => congrArg₂ (·+·) ((hp i x) j hj).symm ((hp i y) j hj).symm) i (by omega)
   simpa [g] using a
 · intro c x
   funext i
   have a := sp (i+1) (c • x) (c • p i x) (fun j hj => congrArg (c • ·) ((hp i x) j hj).symm) i (by omega)
   simpa [g] using a
end EF
theorem OMA.solution : type_of% @OMA.S_mo_374817.main := by
 intro K _ V _ _ S T hS hT
 constructor
 · rintro ⟨b, rfl, hb⟩
   exact ⟨b.submoduleMap S, fun n s => hb n s.val⟩
 · rintro ⟨f,hf⟩
   obtain ⟨g,hg⟩ := EF.ex hS f hf
   obtain ⟨k,hk⟩ := EF.ex hT f.symm (fun n t => by simpa using (hf n (f.symm t)).symm)
   let b : (∀ i, V i) ≃ₗ[K] (∀ i, V i) := { g with
     invFun := k
     left_inv := by
      intro x; funext i
      obtain ⟨s,hs⟩ := hS (i+1) x
      have a := hk (i+1) (g x) (f s) (hg _ x s (fun j hj => (hs j hj).symm)) i (by omega)
      simpa using a.trans (by simpa using hs i (by omega))
     right_inv := by
      intro x; funext i
      obtain ⟨t,ht⟩ := hT (i+1) x
      have a := hg (i+1) (k x) (f.symm t) (hk _ x t (fun j hj => (ht j hj).symm)) i (by omega)
      simpa using a.trans (by simpa using ht i (by omega)) }
   have oS (s : S) : b s.val = (f s).val := funext fun i => hg (i+1) _ s (fun _ _ => rfl) i (by omega)
   refine ⟨b, ?_, ?_⟩
   · ext x; constructor
     · rintro ⟨y,hy,rfl⟩
       change b y ∈ T
       rw [oS ⟨y,hy⟩]; exact (f _).property
     · intro hx
       obtain ⟨s,hs⟩ := f.surjective ⟨x,hx⟩
       exact ⟨s.val,s.property,(oS s).trans (congrArg Subtype.val hs)⟩
   · intro n x
     obtain ⟨s,hs⟩ := hS n x
     have a := hg n x s (fun j hj => (hs j hj).symm)
     constructor
     · intro z
       have u := (hf n s).1 (fun j hj => (a j hj).symm.trans (z j hj))
       exact fun j hj => (hs j hj).symm.trans (u j hj)
     · intro z
       have u := (hf n s).2 (fun j hj => (hs j hj).trans (z j hj))
       exact fun j hj => (a j hj).trans (u j hj)
