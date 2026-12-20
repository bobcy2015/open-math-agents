import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2
import Mathlib.NumberTheory.Bertrand

open Nat Finset

/-! Lifting cyclic progressions from an interval of length less than half the modulus. -/
private lemma noLift {S : Finset ℕ} {N p k : ℕ} [NeZero p]
    (hk : 5 ≤ k) (hp : 2*N < p) (hS : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) (a d : ZMod p)
    (hd : d ≠ 0) (hs : 2*d.val ≤ p)
    (h : ∀ i < k, (a + (i : ZMod p)*d).val ∈ S) : False := by
  classical
  let f (i : ℕ) := a.val + i*d.val
  have hv (i : ℕ) (hi : i < k) : (a + (i : ZMod p)*d).val = f i := by
    induction i with
    | zero => simp [f]
    | succ i ih =>
      have hi' : i < k := by omega
      have hb := (mem_Icc.mp (hS (h i hi'))).2
      rw [cast_succ, add_mul, one_mul, ← add_assoc, ZMod.val_add_of_lt (by omega),
        ih hi']
      simp [f, succ_mul, add_assoc]
  let U := (range k).image f
  have hinj : Function.Injective f := by
    have hdv : d.val ≠ 0 := by simpa using hd
    intro i j hij
    simpa [f, hdv] using hij
  have hc : U.card = k := by simp [U, card_image_of_injective _ hinj]
  have hu : (U : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [← hv i (mem_range.mp hi)]
    exact h i (mem_range.mp hi)
  have ha := hf U hu ⟨a.val, d.val, by simpa using hc, by
    ext x
    simp [U, f]⟩
  have : k ≤ 1 := by exact_mod_cast ha
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2.H2 := by
  classical
  intro k N S hk hN hS hf
  obtain ⟨p, hp, hlo, hhi⟩ := exists_prime_lt_and_le_two_mul (2*N) (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  let T := S.image (fun n : ℕ => (n : ZMod p))
  have small {n} (hn : n ∈ S) : n < p := by
    have := (mem_Icc.mp (hS hn)).2
    omega
  have liftMem {x : ZMod p} (hx : x ∈ T) : x.val ∈ S := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    rwa [ZMod.val_natCast_of_lt (small hn)]
  have hc : T.card = S.card := by
    apply card_image_of_injOn
    intro i hi j hj he
    simpa only [ZMod.val_natCast_of_lt (small hi), ZMod.val_natCast_of_lt (small hj)] using congrArg ZMod.val he
  refine ⟨p, inferInstance, hlo, by omega, T, hc, ?_⟩
  let diag (a : ZMod p) := (a, (0 : ZMod p))
  have he : ((univ : Finset (ZMod p × ZMod p)).filter
      (fun z => ∀ i ∈ range k, z.1 + (i : ZMod p)*z.2 ∈ T)) = T.image diag := by
    ext ⟨a,d⟩
    simp only [mem_filter, mem_univ, true_and, mem_range]
    constructor
    · intro h
      have ha : a ∈ T := by simpa using h 0 (by omega)
      suffices d = 0 by subst d; exact mem_image.mpr ⟨a, ha, rfl⟩
      by_contra hd
      by_cases hs : 2*d.val ≤ p
      · exact noLift hk hlo hS hf a d hd hs fun i hi => liftMem (h i hi)
      · let _ : NeZero d := ⟨hd⟩
        apply noLift hk hlo hS hf (a + ((k-1 : ℕ) : ZMod p)*d) (-d) (neg_ne_zero.mpr hd)
        · rw [ZMod.val_neg_of_ne_zero]
          have := ZMod.val_lt d
          omega
        · intro i hi
          have hle : i ≤ k-1 := by omega
          have ht := h (k-1-i) (by omega)
          rw [cast_sub hle] at ht
          apply liftMem
          convert ht using 1 <;> ring
    · intro hx
      obtain ⟨b, hb, heq⟩ := mem_image.mp hx
      cases heq
      intro i hi
      simpa [diag] using hb
  rw [he, Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e), hc]
