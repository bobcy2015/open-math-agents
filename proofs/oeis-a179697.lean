import OMAStatements.S_oeis_a179697

namespace BinaryReversal

open OMA.S_oeis_a179697 Nat List

private theorem two : 1 < (2 : ℕ) := by decide

private theorem rev_lt_twice {x : ℕ} (hx : 0 < x) : rev x < 2 * x := by
  have h := base_pow_length_digits_le 2 x two (by omega)
  unfold rev
  apply lt_of_lt_of_le _ h
  simpa only [length_reverse] using
    ofDigits_lt_base_pow_length (l := (digits 2 x).reverse) two
      (fun _ hd => digits_lt_base two (List.mem_reverse.mp hd))

private theorem rev_mod_two {x : ℕ} (hx : 0 < x) : rev x % 2 = 1 := by
  have hd := (digits_ne_nil_iff_ne_zero (b := 2)).mpr (by omega : x ≠ 0)
  have hlast := getLast_digit_ne_zero 2 (by omega : x ≠ 0)
  have hsmall := digits_lt_base two (getLast_mem hd)
  have hl : (digits 2 x).getLast hd = 1 := by omega
  unfold rev
  rw [ofDigits_mod_eq_head!, head!_eq_head?_getD,
    head?_reverse, getLast?_eq_some_getLast hd]
  simp [hl]

private theorem digits_rev_odd (x : ℕ) (hx : x % 2 = 1) :
    digits 2 (rev x) = (digits 2 x).reverse := by
  unfold rev
  apply digits_ofDigits 2 two
  · intro d hd
    exact digits_lt_base two (List.mem_reverse.mp hd)
  · intro hd
    rw [getLast_reverse]
    have hhead := head!_digits (b := 2) (n := x) (by decide)
    have hne : digits 2 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    rw [head!_eq_head?_getD, head?_eq_some_head hne] at hhead
    simp only [Option.getD_some, hx] at hhead
    rw [hhead]
    decide

private theorem rev_twice (x : ℕ) (hx : 0 < x) : rev (2 * x) = rev x := by
  unfold rev
  rw [digits_base_mul two hx, reverse_cons, ofDigits_append_zero]

private theorem rev_lt_even {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) : rev x < x := by
  have hx' : x = 2 * (x / 2) := by omega
  calc
    rev x = rev (x / 2) := (congrArg rev hx').trans (rev_twice _ (by omega))
    _ < 2 * (x / 2) := rev_lt_twice (by omega)
    _ = x := hx'.symm

private theorem exists_odd_core {x : ℕ} (hx : 0 < x) :
    ∃ t o : ℕ, o % 2 = 1 ∧ x = 2 ^ t * o ∧ rev x = rev o := by
  induction x using strong_induction_on with
  | h x ih =>
    by_cases ho : x % 2 = 1
    · exact ⟨0, x, ho, by simp, rfl⟩
    · have hdiv : 0 < x / 2 := by omega
      obtain ⟨t, o, hodd, heq, hr⟩ := ih (x / 2) (by omega) hdiv
      have hx' : x = 2 * (x / 2) := by omega
      refine ⟨t + 1, o, hodd, ?_, ?_⟩
      · rw [hx', heq, pow_succ]
        ac_rfl
      · rw [hx', rev_twice _ hdiv, hr]

private theorem ratio_same_rev {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hr : rev x = rev y) :
    ∃ j : ℕ, y = 2 ^ (j + 1) * x := by
  obtain ⟨s, u, hu, hs, hru⟩ := exists_odd_core hx
  obtain ⟨t, v, hv, ht, hrv⟩ := exists_odd_core (by omega : 0 < y)
  rw [hru, hrv] at hr
  have huv : u = v := by
    have hds := congrArg (digits 2) hr
    rw [digits_rev_odd _ hu, digits_rev_odd _ hv] at hds
    exact Nat.digits.injective _ (reverse_injective hds)
  subst v
  have hlt : s < t := by
    by_contra! h
    have hp := pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hxy' : y ≤ x := by rw [hs, ht]; exact mul_le_mul_right _ hp
    omega
  obtain ⟨j, hj⟩ := exists_eq_add_of_le (show s + 1 ≤ t by omega)
  refine ⟨j, ?_⟩
  rw [ht, hs, show t = (j + 1) + s by omega, pow_add, mul_assoc]

private theorem twice_of_ratio {x y : ℕ} (hxy : ∃ j : ℕ, y = 2 ^ (j + 1) * x)
    (hbound : y < 3 * x) : y = 2 * x := by
  obtain ⟨j, rfl⟩ := hxy
  cases j with
  | zero => simp
  | succ j =>
    have hp : 4 ≤ (2 : ℕ) ^ (j + 1 + 1) :=
      pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ j + 1 + 1)
    have h := mul_le_mul_right x hp
    omega

/-- Equal reversals identify the odd core. The two equations force the input to
be twice its odd core, and the odd core to be a palindrome. -/
private theorem palindrome_reduction {k : ℕ} (hk : P k) :
    ∃ d : ℕ, 0 < d ∧ d % 2 = 1 ∧ k = 2 * d ∧ rev d = d ∧ rev (3 * d) = 5 * d := by
  obtain ⟨hk, habs, hdiff⟩ := hk
  have hr := rev_mod_two hk
  have hrpos : 0 < rev k := by omega
  have hrbound := rev_lt_twice hk
  have hsum : k < k + rev k := by omega
  rcases (abs_eq (by omega : (0 : ℤ) ≤ (k : ℤ))).mp habs with h | h
  · have hsame : rev (k + rev k) = rev k := by omega
    have hk2 := twice_of_ratio (ratio_same_rev hk hsum hsame.symm) (by omega)
    have heq : ((k : ℤ) - rev k).natAbs = 0 := by omega
    rw [heq, show rev 0 = 0 by decide] at hdiff
    omega
  · have hsumrev : rev (k + rev k) = 2 * k + rev k := by omega
    have hkeven : k % 2 = 0 := by
      by_contra h
      have hsumEven : (k + rev k) % 2 = 0 := by omega
      have hlt := rev_lt_even (by omega : 0 < k + rev k) hsumEven
      omega
    have hrlt := rev_lt_even hk hkeven
    let d := k - rev k
    have hd : 0 < d := by omega
    have hdo : d % 2 = 1 := by omega
    have hdk : d < k := by omega
    have hnat : ((k : ℤ) - rev k).natAbs = d := by omega
    rw [hnat] at hdiff
    have hsame : rev d = rev k := by omega
    have hrd := rev_lt_twice hd
    have htwice := twice_of_ratio (ratio_same_rev hd hdk hsame) (by omega)
    refine ⟨d, hd, hdo, htwice, by omega, ?_⟩
    have h3 : 3 * d = k + rev k := by omega
    rw [h3, hsumrev]
    omega

private def flipFour (n : ℕ) : ℕ := ofDigits 2 (digitsAppend 2 4 n).reverse

private theorem prefix_eq_pad {x : ℕ} (hx : x % 2 = 1)
    (hl : 4 ≤ (digits 2 x).length) :
    (digits 2 x).reverse.take 4 = digitsAppend 2 4 (rev x % 16) := by
  have hm : rev x % 16 < 2 ^ 4 := mod_lt _ (by decide)
  apply ofDigits_inj_of_len_eq two
  · simp [length_digitsAppend two 4 hm, min_eq_left hl]
  · exact fun d hd => digits_lt_base two (List.mem_reverse.mp (mem_of_mem_take hd))
  · exact fun d hd => lt_of_mem_digitsAppend two _ d hd
  · rw [← digits_rev_odd _ hx, ← self_mod_pow_eq_ofDigits_take 4 (rev x) (by decide)]
    simp [digitsAppend, ofDigits_append_replicate_zero, ofDigits_digits]

private theorem top_four {x : ℕ} (hx : x % 2 = 1)
    (hl : 4 ≤ (digits 2 x).length) :
    x / 2 ^ ((digits 2 x).length - 4) = flipFour (rev x % 16) := by
  unfold flipFour
  rw [← prefix_eq_pad hx hl, take_reverse, reverse_reverse]
  exact self_div_pow_eq_ofDigits_drop _ _ (by decide)

/-- The leading four bits of the triple can fit its size only at residue 13. -/
private theorem finite_prefix_test :
    ∀ s : Fin 16, s.val % 2 = 1 →
      4 * flipFour (5 * s.val % 16) < 3 * (flipFour s.val + 1) → s.val = 13 := by
  decide

private theorem no_small_palindrome :
    ∀ d : Fin 8, 0 < d.val → d.val % 2 = 1 → rev (3 * d.val) ≠ 5 * d.val := by
  decide

private theorem classify {d : ℕ} (hd : 0 < d) (ho : d % 2 = 1)
    (hp : rev d = d) (hrev : rev (3 * d) = 5 * d) :
    (digits 2 (2 * d)).reverse.take 4 = [1, 0, 1, 1] ∧ 2 * d % 32 = 26 := by
  let L := (digits 2 d).length
  have hL : 4 ≤ L := by
    by_contra! h
    have hsmall : d < 2 ^ 3 := (digits_length_le_iff two d).mp (by omega)
    exact no_small_palindrome ⟨d, hsmall⟩ hd ho hrev
  have hodd3 : (3 * d) % 2 = 1 := by omega
  have hlen5 : (digits 2 (5 * d)).length = (digits 2 (3 * d)).length := by
    rw [← hrev, digits_rev_odd _ hodd3, length_reverse]
  have hbase := base_pow_length_digits_le 2 d two (by omega)
  have hupper := lt_base_pow_length_digits (m := d) two
  have hlarge : 2 ^ (L + 1) ≤ 5 * d := by
    rw [pow_succ]
    change 2 ^ L ≤ 2 * d at hbase
    omega
  have hlimit : 3 * d < 2 ^ (L + 2) := by
    rw [pow_add]
    change d < 2 ^ L at hupper
    omega
  -- The triple and its reversal have exactly two more bits than the palindrome.
  have hlen3 : (digits 2 (3 * d)).length = L + 2 := by
    have hlow := (lt_digits_length_iff two (5 * d)).mpr hlarge
    have hhi := (digits_length_le_iff two (3 * d)).mpr hlimit
    omega
  let R : ℕ := 2 ^ (L - 4)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR4 : 2 ^ ((digits 2 (3 * d)).length - 4) = 4 * R := by
    rw [hlen3, show L + 2 - 4 = (L - 4) + 2 by omega, pow_add]
    dsimp [R]
    ring
  let s := d % 16
  have hs : s < 16 := mod_lt _ (by decide)
  have hsodd : s % 2 = 1 := by dsimp [s]; omega
  have hsmul : 5 * d % 16 = 5 * s % 16 := by
    conv_lhs => rw [mul_mod]
  have ht := top_four hodd3 (by omega : 4 ≤ (digits 2 (3 * d)).length)
  rw [hR4, hrev, hsmul] at ht
  have hu := top_four ho hL
  rw [hp] at hu
  change d / R = flipFour s at hu
  have hlow := div_mul_le_self (3 * d) (4 * R)
  have hhigh : d < (flipFour s + 1) * R := by
    apply (div_lt_iff_lt_mul hR).mp
    omega
  -- Compare the lower endpoint for 3*d with the upper endpoint from d.
  have hcompare : (4 * flipFour (5 * s % 16)) * R < (3 * (flipFour s + 1)) * R := by
    calc
      _ = flipFour (5 * s % 16) * (4 * R) := by ac_rfl
      _ ≤ 3 * d := by rwa [ht] at hlow
      _ < 3 * ((flipFour s + 1) * R) := mul_lt_mul_of_pos_left hhigh (by decide)
      _ = _ := by ring
  have hclass := finite_prefix_test ⟨s, hs⟩ hsodd (lt_of_mul_lt_mul_right hcompare)
  change s = 13 at hclass
  have hprefix := prefix_eq_pad ho hL
  rw [hp, show d % 16 = 13 from hclass] at hprefix
  have hbits : (digits 2 d).reverse.take 4 = [1, 0, 1, 1] := hprefix.trans (by decide)
  have htake : 4 ≤ (digits 2 d).reverse.length := by simpa [L] using hL
  refine ⟨?_, ?_⟩
  · rw [digits_base_mul two hd, reverse_cons, take_append_of_le_length htake, hbits]
  · change d % 16 = 13 at hclass
    omega

theorem solution : ∀ k : ℕ, P k → (digits 2 k).reverse.take 4 = [1, 0, 1, 1] ∧ k % 32 = 26 := by
  intro k hk
  obtain ⟨d, hd, ho, rfl, hp, hr⟩ := palindrome_reduction hk
  exact classify hd ho hp hr

end BinaryReversal

theorem OMA.solution : type_of% @OMA.S_oeis_a179697.main := BinaryReversal.solution
