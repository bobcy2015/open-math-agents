import OMAStatements.S_oeis_a297402
import Mathlib

open OMA.S_oeis_a297402 Nat Finset Polynomial

private lemma even_pow_sub_one {q n : ℕ} (hq : Odd q) : 2 ∣ q ^ n - 1 := by
  obtain ⟨c, hc⟩ := hq.pow (n := n); exact ⟨c, by omega⟩

private lemma no_odd_prime {n l : ℕ} (hn : 0 < n) (hl : l.Prime) (hl2 : l ≠ 2)
    (hdiv : ∀ i < n, l ∣ term n (nth Nat.Prime (i + 1))) : False := by
  have : Fact l.Prime := ⟨hl⟩
  have hm := nth_strictMono infinite_setOfPred_prime
  have hroot (i : ℕ) (hi : i < n) : ((nth Nat.Prime (i + 1) : ℕ) : ZMod l) ^ n = 1 := by
    set q := nth Nat.Prime (i + 1)
    have hqp : q.Prime := prime_nth_prime (i + 1)
    have hq3 : 2 < q := nth_prime_zero_eq_two ▸ hm (succ_pos i)
    have h2 : l ∣ q ^ n - 1 := (hdiv i hi).trans (div_dvd_of_dvd (even_pow_sub_one (hqp.odd_of_ne_two (by omega))))
    have h3 : ((q ^ n - 1 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
    rw [cast_sub (one_le_pow _ _ hqp.pos)] at h3; push_cast at h3; exact sub_eq_zero.mp h3
  set idx := count Nat.Prime l
  have hidx : nth Nat.Prime idx = l := nth_count hl
  have hidx0 : idx ≠ 0 := fun h0 => hl2 (by rw [← hidx, h0, nth_prime_zero_eq_two])
  rcases lt_or_ge n idx with hbig | hsmall
  · set T : Finset ℕ := insert 1 ((range n).image fun i => nth Nat.Prime (i + 1))
    have hTmem : ∀ x ∈ T, x = 1 ∨ ∃ i < n, x = nth Nat.Prime (i + 1) := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact Or.inl rfl
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h; exact Or.inr ⟨i, Finset.mem_range.mp hi, rfl⟩
    have hTcard : T.card = n + 1 := by
      rw [card_insert_of_notMem, card_image_of_injective _ fun a b hab => by have := hm.injective hab; omega, card_range]
      rintro h1; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; have := (prime_nth_prime (i + 1)).one_lt; omega
    have hTlt : ∀ x ∈ T, x < l := fun x hx => by
      rcases hTmem x hx with rfl | ⟨i, hi, rfl⟩
      · exact hl.one_lt
      · exact hidx ▸ hm (by omega)
    have aa : Set.InjOn (fun x : ℕ => (x : ZMod l)) (T : Set ℕ) := fun a ha b hb hab => by
      have h1 := (ZMod.natCast_eq_natCast_iff' a b l).mp hab
      rwa [mod_eq_of_lt (hTlt a ha), mod_eq_of_lt (hTlt b hb)] at h1
    have hsub : T.image (fun x : ℕ => (x : ZMod l)) ⊆ nthRootsFinset n (1 : ZMod l) := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      refine (mem_nthRootsFinset hn 1).mpr ?_
      rcases hTmem x hx with rfl | ⟨i, hi, rfl⟩
      · simp
      · exact hroot i hi
    have hc1 : (T.image (fun x : ℕ => (x : ZMod l))).card = n + 1 := by rw [Finset.card_image_of_injOn aa, hTcard]
    have hc2 : (nthRootsFinset n (1 : ZMod l)).card ≤ n :=
      le_trans (@Multiset.toFinset_card_le _ (Classical.decEq _) _) (card_nthRoots n 1)
    have := card_le_card hsub; omega
  · have h1 := hdiv (idx - 1) (by omega)
    rw [show idx - 1 + 1 = idx by omega, hidx] at h1
    have h2 : l ∣ l ^ n - 1 := h1.trans (div_dvd_of_dvd (even_pow_sub_one (hl.odd_of_ne_two hl2)))
    have h4 : l ∣ 1 := by
      have : 1 ≤ l ^ n := one_le_pow _ _ hl.pos
      rw [show 1 = l ^ n - (l ^ n - 1) by omega]; exact dvd_sub (dvd_pow_self l hn.ne') h2
    exact hl.one_lt.ne' (Nat.dvd_one.mp h4)

theorem OMA.solution : type_of% @OMA.S_oeis_a297402.main := by
  intro n hn p hp hp2
  set g := initialGcd n
  have hgd (i : ℕ) (hi : i < n) : g ∣ term n (nth Nat.Prime (i + 1)) :=
    gcd_dvd (Finset.mem_range.mpr hi)
  have hg3 : g ∣ (3 ^ n - 1) / 2 := by simpa [term, nth_prime_one_eq_three] using hgd 0 hn
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  rcases eq_two_pow_or_exists_odd_prime_and_dvd g with ⟨j, hj⟩ | ⟨l, hl, hlg, hlodd⟩
  · have hj3 : 2 ^ (j + 1) ∣ 3 ^ n - 1 := by
      rw [hj] at hg3; obtain ⟨c, hc⟩ := hg3; obtain ⟨d, hd⟩ := even_pow_sub_one (q := 3) (n := n) (by decide)
      rw [hd, mul_div_cancel_left _ (by omega)] at hc; exact ⟨c, by rw [hd, hc, pow_succ]; ring⟩
    have hjp : 2 ^ (j + 1) ∣ p ^ n - 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact even_pow_sub_one hpodd
      · have h4 : 2 ^ 2 ∣ 3 ^ n - 1 := (pow_dvd_pow 2 (by omega : 2 ≤ j + 1)).trans hj3
        have hneven : Even n := by
          by_contra hodd; obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
          have h9 : 9 ^ k % 4 = 1 := by rw [pow_mod]; norm_num
          rw [show 3 ^ n = 3 * 9 ^ k by rw [hk, pow_succ, pow_mul]; norm_num; ring] at h4; omega
        have h2p : ¬ 2 ∣ p := fun h => (Nat.not_even_iff_odd.mpr hpodd) (even_iff_two_dvd.mpr h)
        have h3ne : 3 ^ n - 1 ≠ 0 := by have := one_lt_pow hn.ne' (by omega : 1 < 3); omega
        have hpne : p ^ n - 1 ≠ 0 := by have := one_lt_pow hn.ne' hp.one_lt; omega
        have hv3 := padicValNat.pow_two_sub_one (x := 3) (by omega) (by omega) hn.ne' hneven
        rw [show padicValNat 2 (3 + 1) = 2 by rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow],
            show padicValNat 2 (3 - 1) = 1 by rw [show (3 - 1 : ℕ) = 2 by norm_num, padicValNat_self]] at hv3
        have hvp := padicValNat.pow_two_sub_one_ge hp.one_lt h2p hn.ne' hneven
        have hle : j + 1 ≤ padicValNat 2 (3 ^ n - 1) := (padicValNat_dvd_iff_le h3ne).mp hj3
        exact (padicValNat_dvd_iff_le hpne).mpr (by omega)
    obtain ⟨c, hc⟩ := hjp
    rw [hj]; unfold term
    exact ⟨c, by rw [hc, pow_succ, show 2 ^ j * 2 * c = 2 * (2 ^ j * c) by ring, mul_div_cancel_left _ (by omega)]⟩
  · exact absurd (no_odd_prime hn hl (fun h => by subst h; exact absurd hlodd (by decide)) fun i hi => hlg.trans (hgd i hi)) id
