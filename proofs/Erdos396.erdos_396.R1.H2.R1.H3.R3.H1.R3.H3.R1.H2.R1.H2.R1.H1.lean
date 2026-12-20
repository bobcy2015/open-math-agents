import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Choose.Factorization

/-!
# Factorial divisibility from two terminal products

Legendre's formula counts multiples of prime powers in each interval. For an odd prime,
if a power above `2 * d` divides an integer in `(m, m + d]`, its double is the unique
multiple of that power in `(2 * m, 2 * (m + d)]`. This makes the upper witness sufficient.
In the other case the lower witness supplies both copies of the factorial increment.
At the prime 2, the valuation of a doubled factorial gives the comparison directly.
-/

namespace OMA.FactorialWindow

open Finset Nat

private abbrev valuation (p n : ℕ) := n.factorial.factorization p

private lemma witness_bound {n k : ℕ} (h : n.descFactorial k ∣ n.centralBinom) (p : ℕ) :
    3 * valuation p n ≤ valuation p (2 * n) + valuation p (n - k) := by
  have hd : n.descFactorial k ≠ 0 := ne_zero_of_dvd_ne_zero (centralBinom_pos n).ne' h
  have hk : k ≤ n := by
    by_contra! hh
    exact hd (descFactorial_eq_zero_iff_lt.mpr hh)
  have hcentral : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa [centralBinom_eq_two_mul_choose, two_mul] using
      add_choose_mul_factorial_mul_factorial n n
  have hfac := congrArg (fun z : ℕ => z.factorization p) (factorial_mul_descFactorial hk)
  have hc := congrArg (fun z : ℕ => z.factorization p) hcentral
  have hle := ((factorization_le_iff_dvd hd (centralBinom_pos n).ne').mpr h) p
  simp only [factorization_mul (factorial_ne_zero _) hd, Finsupp.add_apply] at hfac
  simp only [factorization_mul (mul_ne_zero (centralBinom_pos n).ne'
    (factorial_ne_zero n)) (factorial_ne_zero n),
    factorization_mul (centralBinom_pos n).ne' (factorial_ne_zero n),
    Finsupp.add_apply] at hc
  unfold valuation
  omega

private lemma quotient_upper (a w : ℕ) {q : ℕ} (hq : 0 < q) :
    (a + w) / q ≤ a / q + w / q + 1 := by
  rw [add_div hq]
  split <;> omega

private lemma quotient_lower (a w k : ℕ) {q : ℕ} (hq : 0 < q) (hk : k * q ≤ w) :
    a / q + k ≤ (a + w) / q := by
  calc
    _ = (a + k * q) / q := (add_mul_div_right a k hq).symm
    _ ≤ _ := div_le_div_right (add_le_add_left hk a)

private lemma lower_small {m d q : ℕ} (hm : 4 * d ≤ m) (hq : 0 < q) (hs : q ≤ 2 * d) :
    2 * ((m + d) / q) + (m - 4 * d) / q ≤ 3 * (m / q) := by
  have hlen : (d / q + 1) * q ≤ 2 * d := by
    by_cases h : d < q
    · simpa [div_eq_of_lt h] using hs
    · have hdiv := div_mul_le_self d q
      rw [add_mul, one_mul]
      omega
  have h := quotient_lower (m - 4 * d) (4 * d) (2 * (d / q + 1)) hq (by
    rw [mul_assoc]
    omega)
  rw [sub_add_cancel hm] at h
  have h' := quotient_upper m d hq
  omega

private lemma upper_small {m d q : ℕ} (hm : 4 * d ≤ m) (hq : 0 < q) (hs : q ≤ 2 * d) :
    (2 * (m + d)) / q + (m + d - 4 * d) / q ≤ (2 * m) / q + (m + d) / q := by
  have hdiv := div_mul_le_self (2 * d) q
  have h := quotient_lower (m + d - 4 * d) (4 * d) ((2 * d) / q + 1) hq (by
    rw [add_mul, one_mul]
    omega)
  rw [sub_add_cancel (by omega)] at h
  have h' := quotient_upper (2 * m) (2 * d) hq
  rw [mul_add]
  omega

private lemma crossing {a b q : ℕ} (hq : 0 < q) (h : a / q < b / q) :
    ∃ u, a < u ∧ u ≤ b ∧ q ∣ u := by
  refine ⟨(a / q + 1) * q, (div_lt_iff_lt_mul hq).mp (by omega), ?_, dvd_mul_left _ _⟩
  exact (le_div_iff_mul_le hq).mp (by omega)

private lemma unique_multiple {a w q u v : ℕ} (hw : w < q)
    (hu : a < u) (hu' : u ≤ a + w) (hv : a < v) (hv' : v ≤ a + w)
    (hqu : q ∣ u) (hqv : q ∣ v) : u = v := by
  obtain ⟨x, rfl⟩ := hqu
  obtain ⟨y, rfl⟩ := hqv
  rcases lt_trichotomy x y with h | rfl | h
  · have bound := mul_le_mul_left q (show x + 1 ≤ y by omega)
    rw [mul_succ] at bound
    omega
  · rfl
  · have bound := mul_le_mul_left q (show y + 1 ≤ x by omega)
    rw [mul_succ] at bound
    omega

private lemma upper_large {m d p i j r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hi : 2 * d < p ^ i) (hj : 2 * d < p ^ j) (hr : m < r) (hr' : r ≤ m + d) (hjr : p ^ j ∣ r) :
    (2 * (m + d)) / (p ^ i) + (m + d - 4 * d) / (p ^ i) ≤ (2 * m) / (p ^ i) + (m + d) / (p ^ i) := by
  have hq : 0 < p ^ i := pow_pos hp.pos _
  have hmono := div_le_div_right (sub_le (m + d) (4 * d)) (c := p ^ i)
  by_cases inc : (2 * m) / (p ^ i) < (2 * (m + d)) / (p ^ i)
  · obtain ⟨u, hu, hu', hpu⟩ := crossing hq inc
    have hbig : 2 * d < p ^ (min i j) := by
      rcases le_total i j with h | h
      · simpa [min_eq_left h] using hi
      · simpa [min_eq_right h] using hj
    have hbase : p ^ (min i j) ∣ r := (pow_dvd_pow p (min_le_right i j)).trans hjr
    have heq : u = 2 * r := unique_multiple (a := 2 * m) hbig hu (by omega) (by omega) (by omega)
      ((pow_dvd_pow p (min_le_left i j)).trans hpu) (hbase.trans (dvd_mul_left _ _))
    rw [heq] at hpu
    have hc := ((coprime_primes hp prime_two).mpr hp2).pow_left i
    obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_left hpu
    have htlo : (m + d - 4 * d) / (p ^ i) < t := (div_lt_iff_lt_mul hq).mpr (by
      rw [mul_comm t]
      omega)
    have hthi : t ≤ (m + d) / (p ^ i) := (le_div_iff_mul_le hq).mpr (by
      rw [mul_comm t]
      omega)
    have h' := quotient_upper (2 * m) (2 * d) hq
    rw [div_eq_of_lt hi, add_zero, ← mul_add] at h'
    omega
  · omega

private lemma two_transfer {m d : ℕ} (hm : 4 * d ≤ m) :
    valuation 2 (2 * (m + d)) + valuation 2 (m + d - 4 * d) ≤
      valuation 2 (2 * m) + valuation 2 (m + d) := by
  have hab : (2 * d).factorial * (m + d - 4 * d).factorial ∣ m.factorial :=
    (factorial_mul_factorial_dvd_factorial_add _ _).trans
      (factorial_dvd_factorial (by omega))
  have h := ((factorization_le_iff_dvd (mul_ne_zero (factorial_ne_zero _)
    (factorial_ne_zero _)) (factorial_ne_zero _)).mpr hab) 2
  simp only [factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
    Finsupp.add_apply, factorization_factorial_mul prime_two] at h
  simp only [valuation, factorization_factorial_mul prime_two]
  omega

private lemma transfer {m d : ℕ} (h₁ : m.descFactorial (4 * d) ∣ m.centralBinom)
    (h₂ : (m + d).descFactorial (4 * d) ∣ (m + d).centralBinom) :
    (m + d).factorial ^ 2 ∣ (2 * m).factorial := by
  have hm : 4 * d ≤ m := by
    by_contra! h
    rw [descFactorial_eq_zero_iff_lt.mpr h, zero_dvd_iff] at h₁
    exact (centralBinom_pos m).ne' h₁
  apply (factorization_le_iff_dvd (pow_ne_zero _ (factorial_ne_zero _))
    (factorial_ne_zero _)).mp
  intro p
  by_cases hp : p.Prime
  swap
  · simp only [factorization_eq_zero_of_not_prime _ hp, le_refl]
  rw [pow_two, factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
    Finsupp.add_apply]
  change valuation p (m + d) + valuation p (m + d) ≤ valuation p (2 * m)
  have hleft := witness_bound h₁ p
  have hright := witness_bound h₂ p
  by_cases hp2 : p = 2
  · subst p
    have h := two_transfer hm
    omega
  have formula {n : ℕ} (hn : n ≤ 2 * (m + d)) :
      valuation p n = ∑ i ∈ Ico 1 (2 * (m + d) + 1), n / (p ^ i) :=
    factorization_factorial hp (by have := log_le_self p n; omega)
  by_cases hit : ∃ j r : ℕ, 2 * d < p ^ j ∧ m < r ∧ r ≤ m + d ∧ p ^ j ∣ r
  · obtain ⟨j,r,hj,hr,hr',hjr⟩ := hit
    have h : valuation p (2 * (m + d)) + valuation p (m + d - 4 * d) ≤
        valuation p (2 * m) + valuation p (m + d) := by
      rw [formula (n := 2 * (m + d)) (by omega), formula (n := m + d - 4 * d) (by omega),
        formula (n := 2 * m) (by omega), formula (n := m + d) (by omega)]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : p ^ i ≤ 2 * d
      · exact upper_small hm (pow_pos hp.pos _) hi
      · exact upper_large hp hp2 (by omega) hj hr hr' hjr
    omega
  · have h : 2 * valuation p (m + d) + valuation p (m - 4 * d) ≤ 3 * valuation p m := by
      rw [formula (n := m + d) (by omega), formula (n := m - 4 * d) (by omega),
        formula (n := m) (by omega)]
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : p ^ i ≤ 2 * d
      · exact lower_small hm (pow_pos hp.pos _) hi
      · have hflat : (m + d) / (p ^ i) ≤ m / (p ^ i) := by
          by_contra! hinc
          obtain ⟨r,hr,hr',hjr⟩ := crossing (pow_pos hp.pos _) hinc
          exact hit ⟨i,r,by omega,hr,hr',hjr⟩
        have hmono := div_le_div_right (sub_le m (4 * d)) (c := p ^ i)
        omega
    omega

end OMA.FactorialWindow

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro m d
  exact OMA.FactorialWindow.transfer
