import OMAStatements.S_mo_444959
import Mathlib

/-!
# The signed composition sum and the prefix-constrained occupancy sum

* `signedSum t n` satisfies `S 0 = 1` and
  `S (n + 1) = ∑ j ≤ n, -(-1)^(n+1-j) * C(n+1, j) * (t + j)^(n+1-j) * S j`
  (split a composition by its last block). With `S j = t * (t + j)^(j-1)` every term becomes
  `-(-1)^(n+1-j) * C(n+1, j) * t * (t + j)^n`, and the full alternating sum over `j ≤ n + 1`
  vanishes because it is the `(n+1)`-st finite difference of a polynomial of degree `n`.
* `prefixSum n k` satisfies `U 0 k = [k = 0]` and, for `k ≤ n + 1`,
  `U (n + 1) k = ∑ j ≤ k, C(k, j) * U n j`. By induction
  `(n + 1) * U n k = (n + 1 - k) * (n + 1)^k` for `k ≤ n + 1`, using the binomial theorem and
  `∑ j, C(k, j) * j * x^j = k * x * (1 + x)^(k-1)`.
-/

namespace OMA.B444959

open OMA.S_mo_444959 Function Nat Finset List

theorem sum_map_flatMap {α β M : Type} [AddCommMonoid M] (l : List β) (g : β → List α)
    (f : α → M) :
    ((l.flatMap g).map f).sum = (l.map (fun b => ((g b).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [flatMap_cons, map_append, sum_append, ih]

theorem sum_map_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_succ, map_append, sum_append, ih, sum_range_succ]
    simp

/-- The alternating binomial sum of a polynomial of smaller degree vanishes. -/
theorem alt (t : ℤ) {n m : ℕ} (h : n < m) :
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m - k) * (m.choose k : ℤ) * (t + k) ^ n = 0 := by
  have h1 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) h) t
  rw [fwdDiff_iter_eq_sum_shift] at h1
  simpa [smul_eq_mul] using h1

theorem signed_zero (t : ℤ) : signedSum t 0 = 1 := by
  simp [signedSum, blocks, blockWeight]

theorem signed_rec (t : ℤ) (n : ℕ) :
    signedSum t (n + 1) = ∑ j ∈ range (n + 1),
      (-((-1 : ℤ) ^ (n + 1 - j))) * ((n + 1).choose j : ℤ) * (t + (j : ℤ)) ^ (n + 1 - j) *
        signedSum t j := by
  unfold signedSum
  rw [blocks, sum_map_flatMap, ← Fin.sum_univ_def]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (-((-1 : ℤ) ^ (n + 1 - j))) *
    ((n + 1).choose j : ℤ) * (t + (j : ℤ)) ^ (n + 1 - j) *
      ((blocks j).map (blockWeight t j)).sum) (n + 1)]
  apply sum_congr rfl
  intro j _
  have hj : n + 1 - (n + 1 - j.val) = j.val := by omega
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply map_congr_left
  intro ks _
  simp only [comp, blockWeight, hj]

theorem signed_closed (t : ℤ) : ∀ n : ℕ, signedSum t (n + 1) = t * (t + n + 1) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [signed_rec]
    have key : ∀ j ∈ range (n + 1),
        (-((-1 : ℤ) ^ (n + 1 - j))) * ((n + 1).choose j : ℤ) * (t + (j : ℤ)) ^ (n + 1 - j) *
          signedSum t j =
        t * (-((-1 : ℤ) ^ (n + 1 - j) * ((n + 1).choose j : ℤ) * (t + (j : ℤ)) ^ n)) := by
      intro j hj
      have hj' : j < n + 1 := Finset.mem_range.mp hj
      rcases eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [signed_zero]
        simp only [sub_zero, cast_zero, add_zero]
        ring
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [ih i (by omega)]
        have e : (t + ((i + 1 : ℕ) : ℤ)) ^ (n + 1 - (i + 1)) * (t + (i : ℤ) + 1) ^ i =
            (t + ((i + 1 : ℕ) : ℤ)) ^ n := by
          rw [show t + (i : ℤ) + 1 = t + ((i + 1 : ℕ) : ℤ) by push_cast; ring, ← pow_add]
          congr 1
          omega
        linear_combination
          (-((-1 : ℤ) ^ (n + 1 - (i + 1))) * ((n + 1).choose (i + 1) : ℤ) * t) * e
    rw [sum_congr rfl key, ← mul_sum, sum_neg_distrib]
    have h := alt t (lt_succ_self n)
    rw [sum_range_succ] at h
    simp only [sub_self, pow_zero, choose_self, cast_one, one_mul] at h
    push_cast at h
    have h2 : ∑ j ∈ range (n + 1),
        (-1 : ℤ) ^ (n + 1 - j) * ((n + 1).choose j : ℤ) * (t + (j : ℤ)) ^ n =
        -(t + n + 1) ^ n := by
      linear_combination h
    rw [h2]
    ring

theorem prefix_zero (k : ℕ) : prefixSum 0 k = if k = 0 then 1 else 0 := by
  unfold prefixSum
  rw [occupancy]
  split_ifs <;> simp [labelings]

theorem prefix_big (n k : ℕ) (hk : ¬ k ≤ n + 1) : prefixSum (n + 1) k = 0 := by
  unfold prefixSum
  rw [occupancy, if_neg hk]
  simp

theorem prefix_rec (n k : ℕ) (hk : k ≤ n + 1) :
    prefixSum (n + 1) k = ∑ j ∈ range (k + 1), k.choose j * prefixSum n j := by
  unfold prefixSum
  rw [occupancy, if_pos hk, sum_map_flatMap, sum_map_range]
  apply sum_congr rfl
  intro j hj
  have hj' : k - (k - j) = j := by
    have := Finset.mem_range.mp hj
    omega
  rw [map_map, ← sum_map_mul_left]
  congr 1
  apply map_congr_left
  intro as _
  simp only [comp, labelings, hj']

/-- `∑ j, C(m+1, j) * j * x^j = (m+1) * x * (x+1)^m`. -/
theorem choose_mul_sum (x : ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℤ) * (j : ℤ) * x ^ j =
      ((m : ℤ) + 1) * x * (x + 1) ^ m := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have hb : (x + 1) ^ m = ∑ j ∈ range (m + 1), x ^ j * 1 ^ (m - j) * (m.choose j : ℤ) :=
    add_pow x 1 m
  rw [hb, mul_sum]
  apply sum_congr rfl
  intro j _
  have hc : ((m + 1 : ℕ) : ℤ) * (m.choose j : ℤ) = ((m + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) := by
    exact_mod_cast add_one_mul_choose_eq m j
  push_cast at hc
  rw [one_pow, pow_succ]
  push_cast
  linear_combination (-(x ^ j * x)) * hc

/-- `∑ j, C(k, j) * x^j = (x+1)^k`. -/
theorem choose_sum (x : ℤ) (k : ℕ) :
    ∑ j ∈ range (k + 1), (k.choose j : ℤ) * x ^ j = (x + 1) ^ k := by
  rw [add_pow x 1 k]
  apply sum_congr rfl
  intro j _
  rw [one_pow]
  ring

theorem prefix_inv : ∀ n k : ℕ, k ≤ n + 1 →
    ((n : ℤ) + 1) * (prefixSum n k : ℤ) = ((n : ℤ) + 1 - k) * ((n : ℤ) + 1) ^ k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [prefix_zero]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      simp
    · have h1 : k = 1 := by omega
      subst h1
      simp
  | succ n ih =>
    intro k hk
    by_cases hk' : k ≤ n + 1
    · rw [prefix_rec n k hk']
      have hx : ((n : ℤ) + 1) ≠ 0 := by positivity
      have s1 : ((n : ℤ) + 1) * ((∑ j ∈ range (k + 1), k.choose j * prefixSum n j : ℕ) : ℤ) =
          ((n : ℤ) + 1) * ((n : ℤ) + 1 + 1) ^ k -
            ∑ j ∈ range (k + 1), (k.choose j : ℤ) * (j : ℤ) * ((n : ℤ) + 1) ^ j := by
        push_cast
        rw [← choose_sum ((n : ℤ) + 1) k, mul_sum, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j hj
        have hj' : j ≤ n + 1 := by
          have := Finset.mem_range.mp hj
          omega
        linear_combination (k.choose j : ℤ) * ih j hj'
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        simp only [zero_add, sum_range_one, choose_self, cast_one, pow_zero,
          cast_zero, mul_zero, sub_zero, mul_one, one_mul] at s1
        have s2 : ((∑ j ∈ range (0 + 1), choose 0 j * prefixSum n j : ℕ) : ℤ) = 1 := by
          have s3 := mul_left_cancel₀ hx (s1.trans (mul_one _).symm)
          simpa using s3
        rw [s2]
        push_cast
        ring
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [choose_mul_sum] at s1
        have s2 : ((∑ j ∈ range (m + 1 + 1), (m + 1).choose j * prefixSum n j : ℕ) : ℤ) =
            ((n : ℤ) + 1 + 1) ^ (m + 1) - ((m : ℤ) + 1) * ((n : ℤ) + 1 + 1) ^ m := by
          apply mul_left_cancel₀ hx
          rw [s1]
          ring
        rw [s2]
        push_cast
        ring
    · have h1 : k = n + 2 := by omega
      subst h1
      rw [prefix_big n (n + 2) hk']
      push_cast
      ring

theorem prefix_closed (n k : ℕ) (hk : k ≤ n) : prefixSum n (k + 1) = (n - k) * (n + 1) ^ k := by
  have h := prefix_inv n (k + 1) (by omega)
  have hx : ((n : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (prefixSum n (k + 1) : ℤ) = ((n : ℤ) - k) * ((n : ℤ) + 1) ^ k := by
    apply mul_left_cancel₀ hx
    rw [h]
    push_cast
    ring
  have h3 : (prefixSum n (k + 1) : ℤ) = (((n - k) * (n + 1) ^ k : ℕ) : ℤ) := by
    rw [h2]
    push_cast [cast_sub hk]
    ring
  exact_mod_cast h3

end OMA.B444959

open OMA.S_mo_444959 OMA.B444959 in
theorem OMA.solution : type_of% @OMA.S_mo_444959.main := by
  refine ⟨fun t n => signed_closed t n, ?_, ?_⟩
  · intro n k hk
    exact prefix_closed n k (by omega)
  · intro n
    have h1 := signed_closed 1 n
    have h2 := prefix_closed (n + 1) n (by omega)
    have h3 : (prefixSum (n + 1) (n + 1) : ℤ) = ((n : ℤ) + 2) ^ n := by
      rw [h2]
      have h4 : n + 1 - n = 1 := by omega
      rw [h4]
      push_cast
      ring
    have h5 : signedSum 1 (n + 1) = ((n : ℤ) + 2) ^ n := by
      rw [h1]
      ring
    exact ⟨by rw [h5, h3], h5⟩
