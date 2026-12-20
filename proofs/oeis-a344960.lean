import OMAStatements.S_oeis_a344960

namespace OMA.S_oeis_a344960

/- Binary heap indices preserve the root-to-node paths, including initial left branches. -/

def heap (w : List Bool) : ℕ := w.foldl (fun n b => 2 * n + b.toNat) 1

lemma heap_nil : heap [] = 1 := rfl

lemma heap_snoc (w : List Bool) (b : Bool) :
    heap (w ++ [b]) = 2 * heap w + b.toNat := by
  simp [heap, foldl_append]

lemma heap_pos (w : List Bool) : 0 < heap w := by
  induction w using reverseRecOn with
  | nil => decide
  | append_singleton w b ih => rw [heap_snoc]; omega

lemma path_heap (w : List Bool) : path (heap w) = w := by
  induction w using reverseRecOn with
  | nil => rw [heap_nil, path]; decide
  | append_singleton w b ih =>
    rw [heap_snoc, path]
    have hp := heap_pos w
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    rw [dif_neg (by omega), show (2 * heap w + b.toNat) / 2 = heap w by omega, ih]
    cases b <;> simp [add_mod]

/- Prepending a bit to a Wythoff word transforms the first two shifted Fibonacci sums. -/

lemma lower_children (x : ℕ) :
    lower (lower x + 1) = x + lower x + 1 ∧
    lower (lower x + x + 1) = x + 2 * lower x + 1 := by
  let y := lower x
  let g := goldenRatio
  have hpos : 1 < g := one_lt_goldenRatio
  have htwo : g < 2 := goldenRatio_lt_two
  have hs : (x : ℝ) * g ^ 2 = x * (g + 1) := by rw [goldenRatio_sq]
  have hy : (y : ℝ) ≤ x * g ∧ x * g < y + 1 :=
    (floor_eq_iff (mul_nonneg (cast_nonneg x) (by linarith))).mp rfl
  let e := (x : ℝ) * g - y
  have he : 0 ≤ e := sub_nonneg.mpr hy.1
  have he' : 0 < 1 - e := by dsimp [e]; linarith [hy.2]
  have hleft : ((y : ℝ) + 1) * g - (x + y) = g - (g - 1) * e := by
    dsimp [e]; nlinarith only [hs]
  have hright : ((y : ℝ) + x + 1) * g - (x + 2 * y) = g + (2 - g) * e := by
    dsimp [e]; nlinarith only [hs]
  change ⌊((y + 1 : ℕ) : ℝ) * g⌋₊ = x + y + 1 ∧
    ⌊((y + x + 1 : ℕ) : ℝ) * g⌋₊ = x + 2 * y + 1
  constructor
  · apply (floor_eq_iff' (by omega)).mpr
    push_cast
    constructor
    · nlinarith only [hleft, mul_pos (sub_pos.mpr hpos) he']
    · nlinarith only [hleft, htwo, mul_nonneg (sub_nonneg.mpr hpos.le) he]
  · apply (floor_eq_iff' (by omega)).mpr
    push_cast
    constructor
    · nlinarith only [hright, hpos, mul_nonneg (sub_nonneg.mpr htwo.le) he]
    · nlinarith only [hright, mul_pos (sub_pos.mpr htwo) he']

lemma valueFrom_add_two (w : List Bool) (k : ℕ) :
    valueFrom (k + 2) w = valueFrom k w + valueFrom (k + 1) w := by
  induction w generalizing k with
  | nil => exact fib_add_two
  | cons b w ih =>
    simp only [valueFrom, fib_add_two]
    rw [show k + 2 + step b = (k + step b) + 2 by omega,
      show k + 1 + step b = (k + step b) + 1 by omega, ih (k + step b)]
    omega

lemma wordLabel_values (w : List Bool) :
    wordLabel w = valueFrom 1 w ∧ lower (wordLabel w) = valueFrom 2 w := by
  induction w with
  | nil =>
    constructor
    · rfl
    · simp only [wordLabel, valueFrom, lower, fib_two, cast_one, one_mul,
        floor_eq_iff' one_ne_zero]
      exact ⟨by simpa using Real.one_lt_goldenRatio.le,
        by norm_num; exact goldenRatio_lt_two⟩
  | cons b w ih =>
    have h3 : valueFrom 3 w = valueFrom 1 w + valueFrom 2 w := valueFrom_add_two w 1
    have h4 : valueFrom 4 w = valueFrom 2 w + valueFrom 3 w := valueFrom_add_two w 2
    obtain ⟨hW, hY⟩ := ih
    obtain ⟨hL, hR⟩ := lower_children (wordLabel w)
    cases b with
    | false =>
      change lower (wordLabel w) + 1 = fib 1 + valueFrom 2 w ∧
        lower (lower (wordLabel w) + 1) = fib 2 + valueFrom 3 w
      rw [fib_one, fib_two, hL, h3, ← hW, ← hY]
      omega
    | true =>
      change lower (wordLabel w) + wordLabel w + 1 = fib 1 + valueFrom 3 w ∧
        lower (lower (wordLabel w) + wordLabel w + 1) = fib 2 + valueFrom 4 w
      rw [fib_one, fib_two, hR, h4, h3, ← hW, ← hY]
      omega

lemma wordLabel_eq_value (w : List Bool) : wordLabel w = valueFrom 1 w :=
  (wordLabel_values w).1

/- Appending a bit adds the final Fibonacci term. Its index is determined by the cohort. -/

def tip (k : ℕ) (w : List Bool) : ℕ := k + (w.map step).sum

lemma tip_snoc (k : ℕ) (w : List Bool) (b : Bool) :
    tip k (w ++ [b]) = tip k w + step b := by simp [tip, add_assoc]

lemma value_snoc (k : ℕ) (w : List Bool) (b : Bool) :
    valueFrom k (w ++ [b]) = valueFrom k w + fib (tip k w + step b) := by
  induction w generalizing k with
  | nil => simp [valueFrom, tip]
  | cons c w ih =>
    simp [valueFrom, ih, tip, add_assoc]

lemma value_cohort_bounds (w : List Bool) :
    fib (tip 1 w + 1) ≤ valueFrom 1 w ∧ valueFrom 1 w < fib (tip 1 w + 2) := by
  induction w using reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    let k := tip 1 w
    change fib (k + 1) ≤ valueFrom 1 w ∧ valueFrom 1 w < fib (k + 2) at ih
    rw [value_snoc, tip_snoc]
    change fib (k + step b + 1) ≤ valueFrom 1 w + fib (k + step b) ∧
      valueFrom 1 w + fib (k + step b) < fib (k + step b + 2)
    have f0 : fib (k+2) = fib k + fib (k+1) := fib_add_two
    have f1 : fib (k+3) = fib (k+1) + fib (k+2) := fib_add_two (n := k+1)
    have f2 : fib (k+4) = fib (k+2) + fib (k+3) := fib_add_two (n := k+2)
    have mono := fib_le_fib_succ (n := k)
    obtain ⟨hl, hu⟩ := ih
    cases b
    · change fib (k+2) ≤ valueFrom 1 w + fib (k+1) ∧
        valueFrom 1 w + fib (k+1) < fib (k+3)
      omega
    · change fib (k+3) ≤ valueFrom 1 w + fib (k+2) ∧
        valueFrom 1 w + fib (k+2) < fib (k+4)
      omega

lemma cohort_value (w : List Bool) : cohort (valueFrom 1 w) = tip 1 w := by
  obtain ⟨hl, hu⟩ := value_cohort_bounds w
  have h₁ := Nat.le_greatestFib.mpr hl
  have h₂ := Nat.greatestFib_lt.mpr hu
  unfold cohort
  omega

lemma a348366_value (w : List Bool) : a348366 (valueFrom 1 w) = heap (w.map Bool.not) := by
  induction w using reverseRecOn with
  | nil =>
    change a348366 1 = heap []
    rw [a348366, heap_nil]
    decide
  | append_singleton w b ih =>
    have hv : 1 ≤ valueFrom 1 w := by
      have h := (value_cohort_bounds w).1
      have h' : 1 ≤ tip 1 w + 1 := by omega
      exact le_trans (by simpa using fib_mono h') h
    have hstep : 0 < step b := by cases b <;> decide
    have hpos : 0 < fib (tip 1 w + step b) := Nat.fib_pos.mpr (by omega)
    have hv' : ¬valueFrom 1 (w ++ [b]) ≤ 1 := by rw [value_snoc]; omega
    have hm : valueFrom 1 (w ++ [b]) - fib (cohort (valueFrom 1 (w ++ [b]))) =
        valueFrom 1 w := by rw [cohort_value, tip_snoc, value_snoc]; omega
    rw [a348366, dif_neg hv']
    dsimp only
    rw [hm, ih, cohort_value, cohort_value, tip_snoc, map_append]
    change 2 * heap (w.map Bool.not) + (tip 1 w + step b - tip 1 w) % 2 =
      heap (w.map Bool.not ++ [!b])
    rw [heap_snoc]
    cases b <;> simp [step]

/- Removing the final term gives the smaller label used by strong induction. -/

lemma valueFrom_surjective_pos (n : ℕ) (hn : 1 ≤ n) : ∃ w, valueFrom 1 w = n := by
  induction n using strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · subst n
      exact ⟨[], rfl⟩
    have hg : 3 ≤ greatestFib n :=
      Nat.le_greatestFib.mpr (by change 2 ≤ n; omega)
    let k := greatestFib n - 3
    have hk : greatestFib n = k + 3 := by dsimp [k]; omega
    have hnlo := fib_greatestFib_le n
    have hnhi := lt_fib_greatestFib_add_one n
    rw [hk] at hnlo hnhi
    let m := n - fib (k + 2)
    have hlow : fib (k + 1) ≤ m := by
      rw [show fib (k + 3) = fib (k + 1) + fib (k + 2) from fib_add_two] at hnlo
      dsimp [m]
      omega
    have hhigh : m < fib (k + 3) := by
      rw [show fib (k + 3 + 1) = fib (k + 2) + fib (k + 3) from fib_add_two] at hnhi
      have := Nat.fib_pos.mpr (show 0 < k + 3 by omega)
      dsimp [m]
      omega
    have hmpos : 1 ≤ m := le_trans (Nat.fib_pos.mpr (by omega)) hlow
    have hsplit : m + fib (k + 2) = n := by
      have := fib_mono (show k + 2 ≤ k + 3 by omega)
      dsimp [m]
      omega
    have hmlt : m < n := by
      have := Nat.fib_pos.mpr (show 0 < k + 2 by omega)
      omega
    obtain ⟨w, hw⟩ := ih m hmlt hmpos
    have ht := cohort_value w
    rw [hw, cohort] at ht
    have hle := Nat.le_greatestFib.mpr hlow
    have hlt := Nat.greatestFib_lt.mpr hhigh
    by_cases hlast : greatestFib m = k + 2
    · refine ⟨w ++ [false], ?_⟩
      rw [value_snoc, hw, show tip 1 w + step false = k + 2 by change tip 1 w + 1 = k + 2; omega]
      exact hsplit
    · refine ⟨w ++ [true], ?_⟩
      rw [value_snoc, hw, show tip 1 w + step true = k + 2 by change tip 1 w + 2 = k + 2; omega]
      exact hsplit

end OMA.S_oeis_a344960

open OMA.S_oeis_a344960 Function Nat List Real

theorem OMA.solution : type_of% @OMA.S_oeis_a344960.main := by
  intro n _
  let w := invFun wordLabel (n + 1)
  obtain ⟨v, hv⟩ := valueFrom_surjective_pos (n + 1) (by omega)
  have hw : wordLabel w = n + 1 :=
    invFun_eq ⟨v, (wordLabel_eq_value v).trans hv⟩
  have hcode : a348366 (n + 1) = heap (w.map Bool.not) := by
    rw [← hw, wordLabel_eq_value, a348366_value]
  change wordLabel (w.map Bool.not) - 1 = valueFrom 1 (path (a348366 (n + 1))) - 1
  rw [hcode, path_heap, wordLabel_eq_value]
