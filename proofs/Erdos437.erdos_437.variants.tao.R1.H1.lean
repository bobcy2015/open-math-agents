import OMAReductions.R_Erdos437_erdos_437_variants_tao_R1
import Mathlib

/-!
The smooth-number blocking argument of Bui, Pratt and Zaharescu, as used in
Tao's treatment of Erdős 437. In each block, linear dependence of exponent
parities supplies a nonempty subcollection whose product is a square.
-/

namespace SmoothSquareBlocks

open Erdos437 Function Nat Finset List Embedding

lemma square_selection (y : ℕ) (A : Finset ℕ) (hsize : y.primesBelow.card < A.card)
    (hsmooth : ∀ n ∈ A, n ∈ smoothNumbers y) :
    ∃ B ⊆ A, B.Nonempty ∧ IsSquare (B.prod id) := by
  classical
  let v (n : A) : y.primesBelow → ZMod 2 := fun p => (n.val.factorization p.val : ZMod 2)
  have dep : ¬ LinearIndependent (ZMod 2) v := by
    intro h
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_pi] at this
    omega
  obtain ⟨c, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  let T : Finset A := univ.filter (fun i => c i ≠ 0)
  let B := T.map (subtype (· ∈ A))
  have hsub : B ⊆ A := by
    intro n hn
    obtain ⟨j, _, rfl⟩ := mem_map.mp hn
    exact j.property
  refine ⟨B, hsub, ⟨i, mem_map.mpr ⟨i, by simpa [T] using hi, rfl⟩⟩, ?_⟩
  let N := B.prod id
  have hNZ : N ≠ 0 := prod_ne_zero_iff.mpr fun n hn => (hsmooth n (hsub hn)).1
  have hpar (p : ℕ) (hp : p ∈ N.primeFactors) : Even (N.factorization p) := by
    have hNsmooth : N ∈ factoredNumbers y.primesBelow := by
      apply prod_induction _ _ (fun a b ha hb => mul_mem_factoredNumbers ha hb)
        (show 1 ∈ factoredNumbers y.primesBelow from ⟨one_ne_zero, by simp⟩)
      intro n hn
      simpa [smoothNumbers_eq_factoredNumbers_primesBelow] using hsmooth n (hsub hn)
    let p' : y.primesBelow := ⟨p, primeFactors_subset_of_mem_factoredNumbers hNsmooth hp⟩
    have he := congrFun hsum p'
    change (∑ j : A, c j • v j) p' = 0 at he
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul] at he
    have hcoeff (j : A) : (if c j ≠ 0 then v j p' else 0) = c j * v j p' := by
      by_cases h : c j = 0
      · simp [h]
      · have h1 : c j = (1 : ZMod 2) := Fin.eq_one_of_ne_zero (c j) h
        rw [if_pos h, h1, one_mul]
    apply ZMod.natCast_eq_zero_iff_even.mp
    dsimp only [N]
    rw [factorization_prod (g := id) (fun n hn => (hsmooth n (hsub hn)).1)]
    simp only [Finsupp.finsetSum_apply, cast_sum]
    change (∑ j ∈ B, ((j.factorization p : ℕ) : ZMod 2)) = 0
    simpa only [B, T, sum_map, subtype_apply, sum_filter,
      ← hcoeff] using he
  change IsSquare N
  rw [prod_primeFactors_pow_factorization hNZ]
  exact isSquare_prod _ (fun p hp => (hpar p hp).isSquare_pow p)

lemma count_prepend {b s : List ℕ} (hb : b ≠ []) (hsq : IsSquare b.prod) :
    squarePartialProducts s + 1 ≤ squarePartialProducts (b ++ s) := by
  classical
  let I (a : List ℕ) := (range a.length).filter (fun i => IsSquare (a.take (i + 1)).prod)
  let shift : ℕ ↪ ℕ := ⟨fun i => b.length + i, fun _ _ => add_left_cancel⟩
  have hlen : 0 < b.length := length_pos_iff.mpr hb
  have hnot : b.length - 1 ∉ (I s).map shift := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    change b.length + i = b.length - 1 at hi
    omega
  have hsub : insert (b.length - 1) ((I s).map shift) ⊆ I (b ++ s) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · refine mem_filter.mpr ⟨by simp; omega, ?_⟩
      simpa only [sub_add_cancel hlen, take_append_length] using hsq
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      obtain ⟨hlt, hi⟩ := mem_filter.mp hi
      have hi' := mem_range.mp hlt
      refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
      · change b.length + i < (b ++ s).length
        simpa using add_lt_add_left hi' b.length
      · change IsSquare (((b ++ s).take (b.length + i + 1)).prod)
        rw [add_assoc, take_length_add_append, prod_append]
        exact hsq.mul hi
  have := card_le_card hsub
  simpa [hnot, I, squarePartialProducts] using this

lemma extract_blocks (y : ℕ) (hy : y.primesBelow.card < y) (k : ℕ)
    (l : List ℕ) (ordered : l.Pairwise (· < ·)) (smooth : ∀ n ∈ l, n ∈ smoothNumbers y)
    (len : k * y ≤ l.length) :
    ∃ a : List ℕ, a.Pairwise (· < ·) ∧ (∀ n ∈ a, n ∈ l) ∧ k ≤ squarePartialProducts a := by
  classical
  induction k generalizing l with
  | zero => exact ⟨[], by simp, by simp, zero_le _⟩
  | succ k ih =>
    let front := l.take y
    let rest := l.drop y
    have split : front ++ rest = l := take_append_drop _ _
    have hpair := pairwise_append.mp (show (front ++ rest).Pairwise (· < ·) by simpa only [split] using ordered)
    have hle : y ≤ l.length := by rw [succ_mul] at len; omega
    have card : front.toFinset.card = y := by
      rw [toFinset_card_of_nodup (hpair.1.imp fun h => ne_of_lt h)]
      simp [front, hle]
    have frontMem (n : ℕ) (h : n ∈ front) : n ∈ l := mem_of_mem_take h
    have restMem (n : ℕ) (h : n ∈ rest) : n ∈ l := mem_of_mem_drop h
    obtain ⟨B, hB, hBne, hBsq⟩ := square_selection y front.toFinset (by simpa only [card] using hy)
      (fun n hn => smooth n (frontMem n (mem_toFinset.mp hn)))
    let b := B.sort (· ≤ ·)
    have bs : b.Pairwise (· < ·) := (sortedLT_sort B).pairwise
    have bm (n : ℕ) (hn : n ∈ b) : n ∈ front := mem_toFinset.mp (hB (by simpa [b] using hn))
    have bn : b ≠ [] := by
      obtain ⟨n, hn⟩ := hBne
      intro he
      have mem : n ∈ b := by simpa [b] using hn
      simp [he] at mem
    have bp : IsSquare b.prod := by
      have he := prod_toFinset id (bs.imp fun h => ne_of_lt h)
      have e : B.prod id = b.prod := by simpa [b] using he
      exact e ▸ hBsq
    obtain ⟨s, hs, hm, hc⟩ := ih rest hpair.2.1 (fun n hn => smooth n (restMem n hn))
      (by rw [succ_mul] at len; simp only [rest, length_drop]; omega)
    refine ⟨b ++ s, pairwise_append.mpr ⟨bs, hs, ?_⟩, ?_, ?_⟩
    · exact fun n hn m h => hpair.2.2 _ (bm n hn) _ (hm m h)
    · intro n hn
      rcases mem_append.mp hn with h | h
      · exact frontMem n (bm n h)
      · exact restMem n (hm n h)
    · exact (add_le_add_right hc 1).trans (count_prepend bn bp)

end SmoothSquareBlocks

theorem OMA.solution : OMA.R_Erdos437_erdos_437_variants_tao_R1.H1 := by
  classical
  intro x y hy
  let A := x.smoothNumbersUpTo y
  have py : y.primesBelow.card < y := by
    have h : y.primesBelow ⊂ range y := by
      refine ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
      intro eq
      have : 0 ∈ y.primesBelow := by rw [eq]; exact mem_range.mpr hy
      exact not_prime_zero (mem_primesBelow.mp this).2
    simpa using card_lt_card h
  have hL (a : List ℕ) (ha : a.Pairwise (· < ·)) (hm : ∀ n ∈ a, n ∈ A) :
      Erdos437.squarePartialProducts a ≤ Erdos437.L x := by
    unfold Erdos437.L
    apply le_csSup
    · refine ⟨x, ?_⟩
      rintro _ ⟨s, hsort, hmem, rfl⟩
      have subset : s.toFinset ⊆ Icc 1 x := fun n hn => hmem n (mem_toFinset.mp hn)
      have card := card_le_card subset
      rw [toFinset_card_of_nodup (hsort.imp fun h => ne_of_lt h), card_Icc] at card
      exact (card_filter_le _ _).trans (by simpa using card)
    · refine ⟨a, ha, ?_, rfl⟩
      intro n hn
      obtain ⟨hbound, hsm⟩ := mem_smoothNumbersUpTo.mp (hm n hn)
      exact mem_Icc.mpr ⟨pos_of_ne_zero hsm.1, hbound⟩
  obtain ⟨a, ha, hmem, hcount⟩ := SmoothSquareBlocks.extract_blocks y py (A.card / y)
    (A.sort (· ≤ ·)) (sortedLT_sort A).pairwise
    (fun n hn => (mem_smoothNumbersUpTo.mp (by simpa using hn : n ∈ A)).2)
    (by simpa using div_mul_le_self A.card y)
  have hq := hcount.trans (hL a ha fun n hn => by simpa using hmem n hn)
  have hlt : A.card < (Erdos437.L x + 1) * y :=
    (div_lt_iff_lt_mul hy).mp (lt_succ_of_le hq)
  exact_mod_cast hlt.le
