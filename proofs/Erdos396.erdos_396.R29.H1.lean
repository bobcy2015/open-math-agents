import OMAReductions.R_Erdos396_erdos_396_R29
import Mathlib

-- Step Erdos396.erdos_396.R29.H1: hypothesis H1 of reduction Erdos396.erdos_396.R29

/-!
Kummer with one digit. When `2 n < p ^ 2` the valuation of `centralBinom n` at `p` counts the
single possible carry of `n + n` in base `p`, which is `(2 n) / p - 2 (n / p)` and equals `1`
exactly when `p ≤ 2 (n % p)`. A prime `p > 2 k` dividing `n (n - 1) ... (n - k)` divides some
`n - j` with `j ≤ k`, so `n % p = j` and `2 (n % p) < p`. The divisibility criterion follows by
comparing factorizations prime by prime.
-/

namespace OMAE396R29H1

lemma part1 (n p : ℕ) (hp : p.Prime) (h : 2 * n < p ^ 2) :
    (n.centralBinom).factorization p = (2 * n) / p - 2 * (n / p) ∧
    (p ∣ n.centralBinom ↔ p ≤ 2 * (n % p)) := by
  have hp0 : 0 < p := hp.pos
  have hlog : log p (n + n) < 2 := by
    apply log_lt_of_lt_pow' (by norm_num)
    rw [← two_mul]; exact h
  have hv : (n.centralBinom).factorization p = if p ≤ 2 * (n % p) then 1 else 0 := by
    rw [centralBinom_eq_two_mul_choose, two_mul, factorization_choose' hp hlog]
    rw [show Ico 1 2 = {1} by rfl, filter_singleton]
    simp only [pow_one]
    split_ifs with h1 h2 h2 <;> simp_all <;> omega
  have hdiv : (2 * n) / p = 2 * (n / p) + (if p ≤ 2 * (n % p) then 1 else 0) := by
    have hn := div_add_mod n p
    have hr := mod_lt n hp0
    have e : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by
      calc 2 * n = 2 * (p * (n / p) + n % p) := by rw [hn]
        _ = p * (2 * (n / p)) + 2 * (n % p) := by ring
    rw [e, mul_add_div hp0]
    congr 1
    split_ifs with h1
    · apply div_eq_of_lt_le <;> omega
    · exact div_eq_of_lt (by omega)
  refine ⟨by rw [hv, hdiv]; omega, ?_⟩
  rw [hp.dvd_iff_one_le_factorization (centralBinom_ne_zero n), hv]
  split_ifs <;> omega

lemma part2 (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hkp : 2 * k < p) (h : 2 * n < p ^ 2)
    (hd : p ∣ n.descFactorial (k + 1)) : ¬ p ∣ n.centralBinom := by
  rw [descFactorial_eq_prod_range, (Prime.prime hp).dvd_finsetProd_iff] at hd
  obtain ⟨j, hj, hdj⟩ := hd
  have hj' := mem_range.mp hj
  obtain ⟨c, hc⟩ := hdj
  have hn : n = j + p * c := by omega
  have hmod : n % p = j := by
    rw [hn, add_mul_mod_self_left]
    exact mod_eq_of_lt (by omega)
  rw [(part1 n p hp h).2, hmod]
  omega

end OMAE396R29H1

open OMAE396R29H1 in Nat Finset
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R29.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R29.H1
  refine ⟨fun n p hp h => part1 n p hp h, fun k n p hkn hp hkp h hd => part2 k n p hkn hp hkp h hd, ?_⟩
  intro k n hkn
  have hD : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, descFactorial_eq_zero_iff_lt]; omega
  have hC : n.centralBinom ≠ 0 := centralBinom_ne_zero n
  constructor
  · intro hDC
    refine ⟨?_, ?_⟩
    · intro p hpD
      by_contra hlt
      push_neg at hlt
      have hp := prime_of_mem_primeFactors hpD
      have h1 : 2 * k < p := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : sqrt (2 * n) < p := lt_of_le_of_lt (le_max_right _ _) hlt
      rw [sqrt_lt'] at h2
      exact part2 k n p hkn hp h1 h2 (dvd_of_mem_primeFactors hpD)
        ((dvd_of_mem_primeFactors hpD).trans hDC)
    · intro p _ _
      exact (factorization_le_iff_dvd hD hC).mpr hDC p
  · rintro ⟨h1, h2⟩
    rw [← factorization_le_iff_dvd hD hC, Finsupp.le_iff]
    intro p hp
    rw [support_factorization] at hp
    exact h2 p (prime_of_mem_primeFactors hp) (h1 p hp)
