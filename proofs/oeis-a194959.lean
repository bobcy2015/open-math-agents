import OMAStatements.S_oeis_a194959

open Nat Finset List

namespace OMA.S_oeis_a194959

/-- closed form of row r -/
def L (r : ℕ) : List ℕ := (range r).map fun j => if 2 * j + 1 ≤ r then 2 * j + 1 else 2 * (r - j)

theorem L_length (r : ℕ) : (L r).length = r := by simp [L]

theorem L_getElem? (r j : ℕ) : (L r)[j]? = if j < r then some (if 2 * j + 1 ≤ r then 2 * j + 1 else 2 * (r - j)) else none := by
  by_cases h : j < r <;> simp [L, h]

theorem insert_step (r : ℕ) : (L r).insertIdx ((r + 1) / 2) (r + 1) = L (r + 1) := by
  apply ext_getElem?
  intro j
  rcases lt_trichotomy j ((r + 1) / 2) with h | h | h
  · rw [getElem?_insertIdx_of_lt h, L_getElem?, L_getElem?]
    have h1 : j < r := by omega
    have h2 : j < r + 1 := by omega
    have h3 : 2 * j + 1 ≤ r := by omega
    have h4 : 2 * j + 1 ≤ r + 1 := by omega
    simp [h1, h2, h3, h4]
  · subst h
    rw [getElem?_insertIdx_self, if_pos (by simp [L_length]; omega)]
    rw [L_getElem?]
    have h2 : (r + 1) / 2 < r + 1 := by omega
    simp only [h2, if_true]
    congr 1
    split_ifs with h5
    · omega
    · omega
  · rw [getElem?_insertIdx_of_gt h, L_getElem?, L_getElem?]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [add_sub_cancel]
    by_cases h1 : i < r
    · have h2 : i + 1 < r + 1 := by omega
      have h3 : ¬ (2 * i + 1 ≤ r) := by omega
      have h4 : ¬ (2 * (i + 1) + 1 ≤ r + 1) := by omega
      simp only [h1, h2, if_true, h3, h4, if_false]
      congr 1
      omega
    · have h2 : ¬ (i + 1 < r + 1) := by omega
      simp [h1, h2]

theorem g_eq (r : ℕ) : g r = L r := by
  induction r with
  | zero => simp [g, L]
  | succ n ih =>
    rw [g, ih]
    have : p (n + 1) - 1 = (n + 1) / 2 := by simp [p]
    rw [this, insert_step]

theorem sum_range_len (s : ℕ) : (((range s).map fun i => g (i + 1)).flatten).length = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [range_succ, map_append, flatten_append]
    simp only [length_append, ih, map_cons, map_nil, flatten_cons, flatten_nil,
      append_nil]
    rw [g_eq, L_length]
    have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [this]
    omega

theorem a_pos (s k : ℕ) (hk : 1 ≤ k) (hks : k ≤ s + 1) :
    a (s * (s + 1) / 2 + k) = (L (s + 1))[k - 1]?.getD 0 := by
  unfold a
  obtain ⟨M, hM⟩ : ∃ M, s * (s + 1) / 2 + k = s + 1 + M := ⟨s * (s + 1) / 2 + k - (s + 1), by
    have : s + 1 ≤ s * (s + 1) / 2 + k := by
      rcases eq_zero_or_pos s with h | h
      · subst h; simp; omega
      · have : s * (s + 1) ≥ 2 * s := by nlinarith
        omega
    omega⟩
  rw [show s * (s + 1) / 2 + k = s + 1 + M from hM, range_add, map_append, flatten_append]
  rw [range_succ, map_append, flatten_append]
  simp only [map_cons, map_nil, flatten_cons, flatten_nil, append_nil]
  rw [append_assoc]
  have hlen := sum_range_len s
  have hidx : s + 1 + M - 1 = (((range s).map fun i => g (i + 1)).flatten).length + (k - 1) := by
    rw [hlen]; omega
  rw [hidx, getD_eq_getElem?_getD, getElem?_append_right (by omega)]
  simp only [add_sub_cancel_left]
  rw [getElem?_append_left (by rw [g_eq, L_length]; omega), g_eq]

theorem A_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    A k (n + 1 - k) = if n + 1 ≤ 2 * k then 2 * n + 1 - 2 * k else 2 * k := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  unfold A
  have e1 : k + (s + 1 + 1 - k) - 1 = s + 1 := by omega
  have e2 : k + (s + 1 + 1 - k) - 2 = s := by omega
  rw [e1, e2, show (s + 1) * s / 2 = s * (s + 1) / 2 by rw [mul_comm]]
  rw [a_pos s (s + 1 + 1 - k) (by omega) (by omega), L_getElem?]
  have h1 : s + 1 + 1 - k - 1 < s + 1 := by omega
  simp only [h1, if_true, Option.getD_some]
  by_cases h : s + 1 + 1 ≤ 2 * k
  · have : 2 * (s + 1 + 1 - k - 1) + 1 ≤ s + 1 := by omega
    simp only [this, if_true, h]
    omega
  · have : ¬ 2 * (s + 1 + 1 - k - 1) + 1 ≤ s + 1 := by omega
    simp only [this, if_false, h]
    omega

theorem geom (L : ℕ) : (∑ j ∈ range L, 2 ^ (j + 1)) + 2 = 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; rw [pow_succ 2 (n + 1)]; omega

theorem main_proof (n : ℕ) (hn : 1 ≤ n) : ∑ k ∈ Icc 1 n, A k (n + 1 - k) * pow2 k = 2 * n - 1 := by
  have step1 : ∑ k ∈ Icc 1 n, A k (n + 1 - k) * pow2 k =
      ∑ k ∈ Icc 1 n, (if 2 ^ log 2 k = k then (if n + 1 ≤ 2 * k then 2 * n + 1 - 2 * k else 2 * k) else 0) := by
    apply sum_congr rfl
    intro k hk
    rw [mem_Icc] at hk
    rw [A_eq n k hk.1 hk.2]
    unfold pow2
    split_ifs <;> simp
  rw [step1, ← sum_filter]
  set Lg := log 2 n with hLg
  have hfil : filter (fun k => 2 ^ log 2 k = k) (Icc 1 n) =
      (range (Lg + 1)).image (fun j => 2 ^ j) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨log 2 k, ?_, h3⟩
      have := log_mono_right (b := 2) h2
      omega
    · rintro ⟨j, hj, rfl⟩
      have hlog : log 2 (2 ^ j) = j := log_pow (by norm_num) j
      refine ⟨⟨one_le_two_pow, ?_⟩, by rw [hlog]⟩
      calc 2 ^ j ≤ 2 ^ Lg := pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := pow_log_le_self 2 (by omega)
  rw [hfil, sum_image (by intro x _ y _ h; exact pow_right_injective (le_refl 2) h)]
  rw [sum_range_succ]
  have hle : 2 ^ Lg ≤ n := pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (Lg + 1) := lt_pow_succ_log_self (by norm_num) n
  have hsum : ∑ j ∈ range Lg, (if n + 1 ≤ 2 * 2 ^ j then 2 * n + 1 - 2 * 2 ^ j else 2 * 2 ^ j) =
      ∑ j ∈ range Lg, 2 ^ (j + 1) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have : 2 ^ (j + 1) ≤ 2 ^ Lg := pow_le_pow_right (by norm_num) (by omega)
    have h2 : ¬ n + 1 ≤ 2 * 2 ^ j := by rw [pow_succ] at this; omega
    rw [if_neg h2, pow_succ]; ring
  rw [hsum]
  have hg := geom Lg
  have : n + 1 ≤ 2 * 2 ^ Lg := by rw [← pow_succ']; omega
  rw [if_pos this]
  have h3 : 2 * 2 ^ Lg = 2 ^ (Lg + 1) := by rw [pow_succ']
  omega

end OMA.S_oeis_a194959

theorem OMA.solution : type_of% @OMA.S_oeis_a194959.main := by
  intro n hn
  exact OMA.S_oeis_a194959.main_proof n hn

