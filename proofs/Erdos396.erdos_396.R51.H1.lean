import OMAReductions.R_Erdos396_erdos_396_R51
import Mathlib

-- Small primes: n = -1 mod p^(e+1) gives no carries in (k+1) + (n-k-1) (Kummer), and e+1 carries when doubling n.

namespace OMA.P_E396R51H1

open Finset Nat

theorem h1 : OMA.R_Erdos396_erdos_396_R51.H1 := by
  intro k n hkn hM p hp hpk
  have hpos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hmem : p ∈ (k + 1).factorial.primeFactors :=
    mem_primeFactors.mpr ⟨hp, dvd_factorial hpos hpk, factorial_ne_zero _⟩
  have hQ : p ^ ((k + 1).factorial.factorization p + 1) ∣ n + 1 :=
    (dvd_prod_of_mem (fun q => q ^ ((k + 1).factorial.factorization q + 1)) hmem).trans hM
  obtain ⟨e, he⟩ : ∃ e, e = (k + 1).factorial.factorization p := ⟨_, rfl⟩
  rw [← he] at hQ ⊢
  have hkQ : k + 1 < p ^ (e + 1) := by
    by_contra hle
    have hd : p ^ (e + 1) ∣ (k + 1).factorial :=
      dvd_factorial (by positivity) (not_lt.mp hle)
    have := (hp.pow_dvd_iff_le_factorization (factorial_ne_zero _)).mp hd
    omega
  have hmod : ∀ i, i ≤ e + 1 → n % p ^ i = p ^ i - 1 := by
    intro i hi
    have hd : p ^ i ∣ n + 1 := (pow_dvd_pow p hi).trans hQ
    have hP : 0 < p ^ i := by positivity
    obtain ⟨c, hc⟩ := hd
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := by
      rcases eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc
        omega
      · exact ⟨c - 1, by omega⟩
    rw [mul_add, mul_one] at hc
    have hn : n = (p ^ i - 1) + p ^ i * c' := by omega
    rw [hn, add_mul_mod_self_left, mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · rw [descFactorial_eq_factorial_mul_choose,
      factorization_mul (factorial_ne_zero _) (choose_pos (by omega)).ne']
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h0 : (n.choose (k + 1)).factorization p = 0 := by
      rw [factorization_choose hp (by omega : k + 1 ≤ n) (lt_succ_self _)]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i hi hcarry
      rw [mem_Ico] at hi
      have hP : 0 < p ^ i := by positivity
      have ha : (k + 1) % p ^ i < p ^ i := mod_lt _ hP
      have hb : (n - (k + 1)) % p ^ i < p ^ i := mod_lt _ hP
      have hsum : ((k + 1) % p ^ i + (n - (k + 1)) % p ^ i) % p ^ i = n % p ^ i := by
        rw [← add_mod]
        congr 1
        omega
      rcases lt_or_ge (e + 1) i with hi1 | hi1
      swap
      · rw [hmod i hi1, mod_eq_sub_mod hcarry, mod_eq_of_lt (by omega)] at hsum
        omega
      · have hQP : p ^ (e + 1) ∣ p ^ i := pow_dvd_pow p (by omega)
        have hkP : k + 1 < p ^ i := lt_of_lt_of_le hkQ (le_of_dvd hP hQP)
        have hka : (k + 1) % p ^ i = k + 1 := mod_eq_of_lt hkP
        rw [hka] at hcarry hsum
        have hmodQ : n % p ^ (e + 1) = p ^ (e + 1) - 1 := hmod (e + 1) le_rfl
        have h2 : ((k + 1 + (n - (k + 1)) % p ^ i) % p ^ i) % p ^ (e + 1) = p ^ (e + 1) - 1 := by
          rw [hsum, mod_mod_of_dvd n hQP, hmodQ]
        have hX : (k + 1 + (n - (k + 1)) % p ^ i) % p ^ i =
            k + 1 + (n - (k + 1)) % p ^ i - p ^ i := by
          rw [mod_eq_sub_mod hcarry, mod_eq_of_lt (by omega)]
        rw [hX, mod_eq_of_lt (show k + 1 + (n - (k + 1)) % p ^ i - p ^ i < p ^ (e + 1) by omega)] at h2
        omega
    rw [h0, add_zero]
    exact he.symm
  · rw [centralBinom_eq_two_mul_choose, two_mul,
      factorization_choose' hp (lt_add_one _)]
    have hle : e + 1 ≤ log p (n + n) := by
      apply le_log_of_pow_le hp.one_lt
      have := le_of_dvd (by omega) hQ
      omega
    have hsub : Ico 1 (e + 2) ⊆ (Ico 1 (log p (n + n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
      intro i hi
      rw [mem_Ico] at hi
      rw [mem_filter, mem_Ico]
      refine ⟨⟨hi.1, by omega⟩, ?_⟩
      rw [hmod i (by omega)]
      have : 2 ≤ p ^ i := le_trans hp2 (le_self_pow (by omega) p)
      omega
    have := card_le_card hsub
    simp only [card_Ico] at this
    omega

end OMA.P_E396R51H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R51.H1 := OMA.P_E396R51H1.h1
