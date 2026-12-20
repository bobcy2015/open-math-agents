import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1
import Mathlib

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.

No such n exists. Let q be the largest prime factor of n and let d be n with the full power of q removed.
Then d is a proper divisor, so it is deficient. Besides 3 and 5, d has six prime factors p, and since 3
divides n at least 18 times, deficiency of d gives 6 (3^19 - 1) prod (p + 1) < 20 3^18 prod p, so the
product of (1 + 1/p) over these six primes is below about 1.111. A Bernoulli inequality, applied to each
prime as 48^48 p^47 <= 47^47 (p + 1)^48, then forces the product X of the six primes above 2.5 * 10^10.
But all six are below q, so X^7 <= (X q)^6, and 5 * 3^18 * X * q <= n < 10^21 bounds X far below that.
-/

namespace OMA.Scout22E470High3

open ArithmeticFunction Finset Nat

lemma sigma_pp_lower {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    (p + 1) * p ^ k ≤ sigma 1 (p ^ k) * p := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ]
  calc (p + 1) * p ^ (j + 1) = (p ^ j + p ^ (j + 1)) * p := by ring
    _ ≤ (∑ i ∈ range j, p ^ i + p ^ j + p ^ (j + 1)) * p := by
        apply mul_le_mul_right; omega

theorem mul_prod_succ_le (m : ℕ) (hm : m ≠ 0) :
    m * ∏ p ∈ m.primeFactors, (p + 1) ≤ sigma 1 m * ∏ p ∈ m.primeFactors, p := by
  have hσ : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm, Finsupp.prod,
      support_factorization]
  have hmprod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    conv_lhs => rw [← prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod, support_factorization]
  calc m * ∏ p ∈ m.primeFactors, (p + 1)
      = (∏ p ∈ m.primeFactors, p ^ m.factorization p) * ∏ p ∈ m.primeFactors, (p + 1) := by
        rw [← hmprod]
    _ = ∏ p ∈ m.primeFactors, ((p + 1) * p ^ m.factorization p) := by
        rw [← prod_mul_distrib]
        apply prod_congr rfl; intro p _; ring
    _ ≤ ∏ p ∈ m.primeFactors, (sigma 1 (p ^ m.factorization p) * p) := by
        apply prod_le_prod
        · intro p _; exact zero_le _
        · intro p hp
          have hpp := prime_of_mem_primeFactors hp
          exact sigma_pp_lower hpp
            (hpp.factorization_pos_of_dvd hm (dvd_of_mem_primeFactors hp))
    _ = sigma 1 m * ∏ p ∈ m.primeFactors, p := by
        rw [hσ, prod_mul_distrib]

lemma bernoulli47 (p : ℕ) (hp : 1 ≤ p) : 48 ^ 48 * p ^ 47 ≤ 47 ^ 47 * (p + 1) ^ 48 := by
  have hx : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hx0 : (0 : ℝ) < p := by linarith
  set x : ℝ := (p : ℝ) with hxdef
  have ha : (-2 : ℝ) ≤ (47 - x) / (48 * x) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h := one_add_mul_le_pow ha 48
  have e1 : (1 : ℝ) + ((48 : ℕ) : ℝ) * ((47 - x) / (48 * x)) = 47 / x := by
    field_simp; ring
  have e2 : (1 : ℝ) + (47 - x) / (48 * x) = 47 * (x + 1) / (48 * x) := by
    field_simp; ring
  rw [e1, e2, div_pow, div_le_div_iff₀ hx0 (by positivity)] at h
  have h2 : (47 * x) * (48 ^ 48 * x ^ 47) ≤ (47 * x) * (47 ^ 47 * (x + 1) ^ 48) := by
    have : (47 * x) * (48 ^ 48 * x ^ 47) = 47 * (48 * x) ^ 48 := by ring
    have h' : (47 * x) * (47 ^ 47 * (x + 1) ^ 48) = (47 * (x + 1)) ^ 48 * x := by ring
    rw [this, h']; exact h
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  have h4 : ((48 ^ 48 * p ^ 47 : ℕ) : ℝ) ≤ ((47 ^ 47 * (p + 1) ^ 48 : ℕ) : ℝ) := by
    push_cast; linarith [h3]
  exact cast_le.mp h4

set_option maxHeartbeats 1000000 in
theorem vacuous : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1.H1 := by
  intro n hn ho ha hpd h3 hc h5 h7 h18
  exfalso
  have hn0 : n ≠ 0 := by rintro rfl; simp at hc
  set P := n.primeFactors with hPdef
  have h3P : 3 ∈ P := mem_primeFactors.mpr ⟨prime_three, h3, hn0⟩
  have h5P : 5 ∈ P := mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩
  have hPne : P.Nonempty := ⟨3, h3P⟩
  set q := P.max' hPne with hqdef
  have hqP : q ∈ P := P.max'_mem hPne
  have hle : ∀ p ∈ P, p ≤ q := fun p hp => P.le_max' p hp
  have hqprime : q.Prime := prime_of_mem_primeFactors hqP
  have hqdvd : q ∣ n := dvd_of_mem_primeFactors hqP
  have hq8 : 8 ≤ q := by
    have hsub : P ⊆ range (q + 1) := by
      intro p hp; exact mem_range.mpr (lt_succ_of_le (hle p hp))
    have := card_le_card hsub
    rw [card_range] at this
    omega
  -- d : n with the q-part removed
  set v := n.factorization q with hvdef
  have hv : 1 ≤ v := hqprime.factorization_pos_of_dvd hn0 hqdvd
  set d := n / q ^ v with hddef
  have hqd : q ^ v * d = n := ordProj_mul_ordCompl_eq_self n q
  have hd0 : d ≠ 0 := by rintro h; rw [h, mul_zero] at hqd; exact hn0 hqd.symm
  have hqv : q ≤ q ^ v := le_self_pow (by omega) q
  have hdlt : d < n := by
    rw [← hqd]
    have : 1 * d < q ^ v * d := mul_lt_mul_of_pos_right (by omega) (pos_of_ne_zero hd0)
    omega
  have hdprop : d ∈ n.properDivisors :=
    mem_properDivisors.mpr ⟨ordCompl_dvd n q, hdlt⟩
  have hdef := hpd d hdprop
  have hσd : sigma 1 d < 2 * d := by
    have h := hdef
    unfold Deficient at h
    rw [sigma_one_apply, sum_divisors_eq_sum_properDivisors_add_self]
    omega
  -- split off the power of 3
  set e := d.factorization 3 with hedef
  have he : e = n.factorization 3 := by
    rw [hedef, hddef, factorization_ordCompl]
    rw [Finsupp.erase_ne (by omega)]
  set d' := d / 3 ^ e with hd'def
  have h3d : 3 ^ e * d' = d := ordProj_mul_ordCompl_eq_self d 3
  have hd'0 : d' ≠ 0 := by rintro h; rw [h, mul_zero] at h3d; exact hd0 h3d.symm
  have hcop : Coprime (3 ^ e) d' :=
    Coprime.pow_left _ (coprime_ordCompl prime_three hd0)
  have hσsplit : sigma 1 d = sigma 1 (3 ^ e) * sigma 1 d' := by
    rw [← h3d]; exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hpfd' : d'.primeFactors = (P.erase q).erase 3 := by
    rw [← support_factorization, hd'def, factorization_ordCompl, hddef,
      factorization_ordCompl, Finsupp.support_erase, Finsupp.support_erase,
      support_factorization]
  have hcard7 : d'.primeFactors.card = 7 := by
    rw [hpfd', card_erase_of_mem (mem_erase.mpr ⟨by omega, h3P⟩),
      card_erase_of_mem hqP]
    omega
  have h5d' : 5 ∈ d'.primeFactors := by
    rw [hpfd']
    exact mem_erase.mpr ⟨by norm_num, mem_erase.mpr ⟨by omega, h5P⟩⟩
  set T := d'.primeFactors.erase 5 with hTdef
  have hTcard : T.card = 6 := by rw [hTdef, card_erase_of_mem h5d', hcard7]
  have hTP : ∀ p ∈ T, p ∈ P := by
    intro p hp
    rw [hTdef, hpfd'] at hp
    exact mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hp))
  set X := ∏ p ∈ T, p with hXdef
  set Y := ∏ p ∈ T, (p + 1) with hYdef
  have hXd' : 5 * X = ∏ p ∈ d'.primeFactors, p := mul_prod_erase _ (fun p => p) h5d'
  have hYd' : 6 * Y = ∏ p ∈ d'.primeFactors, (p + 1) :=
    mul_prod_erase _ (fun p => p + 1) h5d'
  have hX0 : 0 < X := prod_pos (fun p hp => (prime_of_mem_primeFactors (hTP p hp)).pos)
  -- deficiency of d
  have hmain := mul_prod_succ_le d' hd'0
  rw [← hXd', ← hYd'] at hmain
  set s := sigma 1 (3 ^ e) with hsdef
  have hs : 2 * s + 1 = 3 ^ (e + 1) := by
    rw [hsdef, sigma_one_apply_prime_pow prime_three]
    have h := geom_sum_mul_add 2 (e + 1)
    norm_num at h
    omega
  have he18 : 18 ≤ e := by rw [he]; exact h18
  have h318 : 3 ^ 18 ≤ 3 ^ e := pow_le_pow_right (by norm_num) he18
  have hA : 1162261466 * 3 ^ e ≤ 2 * s * 387420489 := by
    have : 1162261467 * 3 ^ e = 387420489 * 3 ^ (e + 1) := by ring
    nlinarith
  have hK : 6973568796 * Y < 7748409780 * X := by
    have hdpos : 0 < d := pos_of_ne_zero hd0
    have h1 : 6973568796 * Y * d ≤ 2 * s * 387420489 * (6 * Y) * d' := by
      calc 6973568796 * Y * d = (1162261466 * 3 ^ e) * (6 * Y * d') := by rw [← h3d]; ring
        _ ≤ (2 * s * 387420489) * (6 * Y * d') := mul_le_mul_right _ hA
        _ = 2 * s * 387420489 * (6 * Y) * d' := by ring
    have h2 : 2 * s * 387420489 * (6 * Y) * d' ≤ 2 * s * 387420489 * (sigma 1 d' * (5 * X)) := by
      calc 2 * s * 387420489 * (6 * Y) * d' = 2 * s * 387420489 * (d' * (6 * Y)) := by ring
        _ ≤ 2 * s * 387420489 * (sigma 1 d' * (5 * X)) := mul_le_mul_left _ hmain
    have h3 : 2 * s * 387420489 * (sigma 1 d' * (5 * X)) = 3874204890 * X * sigma 1 d := by
      rw [hσsplit]; ring
    have h4 : 3874204890 * X * sigma 1 d < 3874204890 * X * (2 * d) :=
      mul_lt_mul_of_pos_left hσd (by positivity)
    have h5 : 6973568796 * Y * d < 7748409780 * X * d := by
      have h6 : 3874204890 * X * (2 * d) = 7748409780 * X * d := by ring
      calc 6973568796 * Y * d ≤ 2 * s * 387420489 * (sigma 1 d' * (5 * X)) := h1.trans h2
        _ = 3874204890 * X * sigma 1 d := h3
        _ < 3874204890 * X * (2 * d) := h4
        _ = 7748409780 * X * d := h6
    exact lt_of_mul_lt_mul_right h5
  -- Bernoulli over the six primes
  have hb : (48 ^ 48) ^ 6 * X ^ 47 ≤ (47 ^ 47) ^ 6 * Y ^ 48 := by
    have h := prod_le_prod (s := T) (f := fun p => 48 ^ 48 * p ^ 47)
      (g := fun p => 47 ^ 47 * (p + 1) ^ 48) (fun p _ => zero_le _)
      (fun p hp => bernoulli47 p (prime_of_mem_primeFactors (hTP p hp)).one_lt.le)
    simp only [prod_mul_distrib, prod_const, prod_pow, hTcard] at h
    exact h
  have hKp : (6973568796 * Y) ^ 48 < (7748409780 * X) ^ 48 :=
    pow_lt_pow_left hK (by norm_num)
  have hXbig : 25000000000 ≤ X := by
    by_contra hlt
    push Not at hlt
    have c1 : (48 ^ 48) ^ 6 * 6973568796 ^ 48 * X ^ 47 ≤ (47 ^ 47) ^ 6 * (6973568796 * Y) ^ 48 := by
      calc (48 ^ 48) ^ 6 * 6973568796 ^ 48 * X ^ 47 = 6973568796 ^ 48 * ((48 ^ 48) ^ 6 * X ^ 47) := by ring
        _ ≤ 6973568796 ^ 48 * ((47 ^ 47) ^ 6 * Y ^ 48) := mul_le_mul_left _ hb
        _ = (47 ^ 47) ^ 6 * (6973568796 * Y) ^ 48 := by ring
    have c2 : (47 ^ 47) ^ 6 * (6973568796 * Y) ^ 48 < (47 ^ 47) ^ 6 * (7748409780 * X) ^ 48 :=
      mul_lt_mul_of_pos_left hKp (by positivity)
    have c3 : (47 ^ 47) ^ 6 * (7748409780 * X) ^ 48 = ((47 ^ 47) ^ 6 * 7748409780 ^ 48 * X) * X ^ 47 := by
      ring
    have c4 : (48 ^ 48) ^ 6 * 6973568796 ^ 48 < (47 ^ 47) ^ 6 * 7748409780 ^ 48 * X := by
      have := lt_of_le_of_lt c1 (c3 ▸ c2)
      exact lt_of_mul_lt_mul_right this
    have c5 : (47 ^ 47) ^ 6 * 7748409780 ^ 48 * X ≤ (47 ^ 47) ^ 6 * 7748409780 ^ 48 * 25000000000 :=
      mul_le_mul_left _ hlt.le
    have c6 : (47 ^ 47) ^ 6 * 7748409780 ^ 48 * 25000000000 ≤ (48 ^ 48) ^ 6 * 6973568796 ^ 48 := by
      norm_num
    exact absurd (lt_of_lt_of_le c4 (c5.trans c6)) (lt_irrefl _)
  -- size
  have hXq6 : X ≤ q ^ 6 := by
    rw [← hTcard]; exact prod_le_pow_card T (fun p => p) q (fun p hp => hle p (hTP p hp))
  have hd'ge : 5 * X ≤ d' := by
    rw [hXd']; exact le_of_dvd (pos_of_ne_zero hd'0) (prod_primeFactors_dvd d')
  have hsize : 1937102445 * X * q < 10 ^ 21 := by
    have : 1937102445 * X * q ≤ n := by
      rw [← hqd, ← h3d]
      have e1 : 1937102445 * X * q = q * (387420489 * (5 * X)) := by ring
      rw [e1]
      apply mul_le_mul hqv
      apply mul_le_mul h318 hd'ge
    omega
  have hpow : (1937102445 * X * q) ^ 6 < (10 ^ 21) ^ 6 := pow_lt_pow_left hsize (by norm_num)
  have hX7 : 1937102445 ^ 6 * X ^ 7 ≤ (1937102445 * X * q) ^ 6 := by
    have : X ^ 7 ≤ X ^ 6 * q ^ 6 := by
      rw [pow_succ]; exact mul_le_mul_left _ hXq6
    calc 1937102445 ^ 6 * X ^ 7 ≤ 1937102445 ^ 6 * (X ^ 6 * q ^ 6) := mul_le_mul_left _ this
      _ = (1937102445 * X * q) ^ 6 := by ring
  have hX7b : 1937102445 ^ 6 * 25000000000 ^ 7 ≤ 1937102445 ^ 6 * X ^ 7 :=
    mul_le_mul_left _ (pow_le_pow_left hXbig 7)
  have hfin : (10 ^ 21) ^ 6 ≤ 1937102445 ^ 6 * 25000000000 ^ 7 := by norm_num
  exact absurd (lt_of_le_of_lt (hfin.trans (hX7b.trans hX7)) hpow) (lt_irrefl _)

end OMA.Scout22E470High3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1.H1 := OMA.Scout22E470High3.vacuous
