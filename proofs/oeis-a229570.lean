import OMAStatements.S_oeis_a229570

open Set Nat Finset List

namespace OMA.P_oeis_a229570

private lemma prime_iff_coprime {n b : ℕ} (hb : 1 ≤ b) (h : b < n)
    (hs : n ≤ b ^ 2) : n.Prime ↔ n.Coprime b.factorial := by
  refine ⟨fun hp => hp.coprime_factorial_of_lt h, fun hc => ?_⟩
  by_contra hn
  have hsq := (minFac_sq_le_self (by omega : 0 < n) hn).trans hs
  rw [coprime_factorial_iff (by omega : n ≠ 1)] at hc
  exact (not_lt_of_ge (by nlinarith : n.minFac ≤ b)) hc

-- Small inputs are tested by removing all possible divisors up to the square root.
private def primeB (n : ℕ) : Bool :=
  if n ≤ 2 then n == 2
  else if n ≤ 4 then n.gcd 2 == 1
  else if n ≤ 16 then n.gcd (factorial 4) == 1
  else if n ≤ 256 then n.gcd (factorial 16) == 1
  else n.gcd (factorial 221) == 1

private lemma primeB_spec {n : ℕ} (hn : n ≤ 48620) : primeB n = true ↔ n.Prime := by
  unfold primeB
  split_ifs
  · interval_cases n <;> decide
  · exact beq_iff_eq.trans (prime_iff_coprime (b := 2) (by decide) (by omega) (by omega)).symm
  · exact beq_iff_eq.trans (prime_iff_coprime (b := 4) (by decide) (by omega) (by omega)).symm
  · exact beq_iff_eq.trans (prime_iff_coprime (b := 16) (by decide) (by omega) (by omega)).symm
  · exact beq_iff_eq.trans (prime_iff_coprime (b := 221) (by decide) (by omega) (by omega)).symm

private def primes : List ℕ := (range 48620).filter primeB

private def products : List ℕ := primes.zipWith (· * ·) primes.tail

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem primes_length : primes.length = 5001 := by decide +kernel

private lemma mem_primes {n : ℕ} : n ∈ primes ↔ n < 48620 ∧ n.Prime := by
  simp only [primes, mem_filter, mem_range]
  exact and_congr_right fun hn => primeB_spec (by omega)

-- For larger inputs the product of the enumerated primes covers all possible
-- least prime factors. The smaller tests reject common composites first.
private def testPrime (n : ℕ) : Bool :=
  if n ≤ 48620 then primeB n
  else n % 2 != 0 && (n.gcd (factorial 256) == 1 && n.gcd primes.prod == 1)

private lemma testPrime_spec {n : ℕ} (hn : n < 48620 ^ 2) : testPrime n = true ↔ n.Prime := by
  unfold testPrime
  split_ifs with h
  · exact primeB_spec h
  simp only [Bool.and_eq_true, beq_iff_eq]
  change (n % 2 != 0) = true ∧ n.Coprime (factorial 256) ∧
    n.Coprime primes.prod ↔ n.Prime
  constructor
  · rintro ⟨_, _, hc⟩
    by_contra hnp
    have hf : n.minFac.Prime := minFac_prime (by omega)
    have hd : n.minFac ^ 2 ≤ n := minFac_sq_le_self (by omega) hnp
    rw [pow_two] at hd
    have hb : n.minFac < 48620 := by
      by_contra! hge
      have hle := mul_le_mul hge hge
      omega
    have hp := dvd_prod (mem_primes.mpr ⟨hb, hf⟩)
    have hg := Nat.dvd_gcd (minFac_dvd n) hp
    rw [hc.gcd_eq_one] at hg
    exact hf.not_dvd_one hg
  · intro hp
    refine ⟨by simpa [odd_iff] using hp.odd_of_ne_two (by omega),
      hp.coprime_factorial_of_lt (by omega), hp.coprime_iff_not_dvd.mpr ?_⟩
    intro hd
    have hm := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
      (fun p hm => (Nat.prime_iff.mp (mem_primes.mp hm).2)) hd
    exact h (mem_primes.mp hm).1.le

private def tally (c : ℕ) : ℕ := products.countP (fun n => testPrime (n + c))

private lemma nth_eq_get {i : ℕ} (hi : i < primes.length) :
    nth Nat.Prime i = primes[i] := by
  let q : ℕ → Prop := fun n => n < 48620 ∧ n.Prime
  have hq : (ofPred q).Finite :=
    (finite_lt_nat 48620).subset fun _ hx => hx.1
  have hset : hq.toFinset = primes.toFinset := by
    ext n
    simpa only [Set.Finite.mem_toFinset, mem_ofPred_eq, List.mem_toFinset] using
      (mem_primes (n := n)).symm
  have hsorted : primes.Pairwise (· < ·) :=
    (sortedLT_range _).pairwise.filter _
  have hsort : hq.toFinset.sort = primes := by
    rw [hset, toFinset_sort (· ≤ ·) hsorted.nodup]
    exact hsorted.imp fun h => h.le
  have hcount {n : ℕ} (hn : n ≤ 48620) : count q n = count Prime n := by
    simp only [count_eq_card_filter_range]
    congr 1
    ext k
    simp only [mem_filter, mem_range, q]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, by omega, h.2⟩
  have hfull : count Prime 48620 = primes.length := by
    rw [← hcount le_rfl, Nat.count, countP_eq_length_filter]
    change ((range 48620).filter (fun n => decide (q n))).length =
      ((range 48620).filter primeB).length
    apply congrArg length
    apply filter_congr
    intro n hn
    have hn' := List.mem_range.mp hn
    apply Bool.eq_iff_iff.mpr
    simp [q, hn', primeB_spec (by omega : n ≤ 48620)]
  have hb : nth Nat.Prime i < 48620 := nth_lt_of_lt_count (hfull ▸ hi)
  have hinf : (ofPred Prime).Infinite := infinite_setOfPred_prime
  have hmem : q (nth Prime i) := ⟨hb, nth_mem_of_infinite hinf i⟩
  have hidx : count q (nth Prime i) = i :=
    (hcount hb.le).trans (count_nth_of_infinite hinf i)
  have he := nth_count hmem
  rw [hidx, nth_eq_getD_sort hq, hsort, getD_eq_getElem _ _ hi] at he
  exact he.symm

private lemma products_length : products.length = 5000 := by
  simp [products, primes_length]

private lemma products_get (i : ℕ) (hi : i < 5000) :
    products[i]'(by rwa [products_length]) =
      nth Nat.Prime i * nth Nat.Prime (i + 1) := by
  rw [nth_eq_get (by rw [primes_length]; omega : i < primes.length),
    nth_eq_get (by rw [primes_length]; omega : i + 1 < primes.length)]
  simp [products, getElem_tail]

private lemma tally_eq_count (c : ℕ) (hc : c < 100) :
    tally c = OMA.S_oeis_a229570.count c := by
  let f := fun i => decide (Prime (nth Prime i * nth Prime (i + 1) + c))
  have hl : products.map (fun n => testPrime (n + c)) = (range 5000).map f := by
    apply ext_getElem
    · simp [products_length]
    intro i hi hj
    have hi' : i < 5000 := by simpa using hj
    simp only [getElem_map, getElem_range, products_get i hi']
    apply Bool.eq_iff_iff.mpr
    have hb (j : ℕ) (hj : j < primes.length) : nth Prime j < 48620 :=
      mem_primes.mp (nth_eq_get hj ▸ getElem_mem (l := primes) hj) |>.1
    have ha := hb i (by rw [primes_length]; omega)
    have hd := hb (i + 1) (by rw [primes_length]; omega)
    have hp := mul_le_mul (by omega : nth Prime i ≤ 48619)
      (by omega : nth Prime (i + 1) ≤ 48619)
    simpa [f] using testPrime_spec (by omega :
      nth Prime i * nth Prime (i + 1) + c < 48620 ^ 2)
  rw [tally, OMA.S_oeis_a229570.count, ← count_eq_card_filter_range, count]
  simpa only [countP_map, Function.comp_def, id_eq, f] using
    congrArg (countP id) hl

-- The two closed checks below compare every admissible offset against 926.
private def offsets : List ℕ := (List.range 100).filter fun c => 1 < c && c != 30

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem computed30 : tally 30 = 926 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem computed : offsets.all (fun c => tally c < 926) = true := by
  decide +kernel

theorem solution (c : ℕ) (hc₁ : 1 < c) (hc₂ : c < 100) (hc₃ : c ≠ 30) :
    OMA.S_oeis_a229570.count c < OMA.S_oeis_a229570.count 30 := by
  have hm : c ∈ offsets := by simp [offsets, hc₁, hc₂, hc₃]
  rw [← tally_eq_count _ hc₂, ← tally_eq_count _ (by decide : 30 < 100)]
  rw [computed30]
  simpa using List.all_eq_true.mp computed c hm

end OMA.P_oeis_a229570

theorem OMA.solution : type_of% @OMA.S_oeis_a229570.main :=
  OMA.P_oeis_a229570.solution
