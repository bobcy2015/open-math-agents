import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R5
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3.R5.H1`

For `M = (k + 1)! ^ 2 * ∏_{q ≤ B, prime} q`, every `n = M * (t + 1) - 1` satisfies
`(k + 1)! ^ 2 ∣ n + 1` (discharging all primes `p ≤ k + 1`) and `p ∣ n + 1` for every prime
`k + 1 < p ≤ B`, which prevents `p ∣ n - i` for all `i ≤ k` since `0 < i + 1 ≤ k + 1 < p`.
-/

open Finset Nat

private lemma sum_padicValNat_succ_eq_fac {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, factorial_succ,
      padicValNat.mul (succ_ne_zero m) (factorial_ne_zero m), add_comm]

private lemma padicValNat_sub_le {p n i L : ℕ} (hp : p.Prime) (hi : i < n)
    (hdvd : p ^ L ∣ n + 1) (hlt : padicValNat p (i + 1) < L) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  by_contra hgt
  have hdvd_sub : p ^ (v + 1) ∣ n - i :=
    (padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mpr (by omega)
  have hdvd_n1 : p ^ (v + 1) ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_i1 : p ^ (v + 1) ∣ i + 1 :=
    (dvd_add_right hdvd_sub).mp (hsum.symm ▸ hdvd_n1)
  have hle : v + 1 ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (succ_ne_zero i)).mp hdvd_i1
  omega

private lemma legendre_term_eq_one_of_dvd_succ {d n : ℕ} (hd2 : 2 ≤ d) (hn : 0 < n)
    (hdvd : d ∣ n + 1) : (2 * n) / d - 2 * (n / d) = 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq; omega
  have hn_eq : n = d * (q - 1) + (d - 1) := by
    have : d * (q - 1) + d = d * q := by
      rw [← mul_succ, succ_eq_add_one, sub_add_cancel hq1]
    omega
  have hdiv_n : n / d = q - 1 := by
    rw [hn_eq, mul_add_div (by omega : 0 < d), div_eq_of_lt (by omega : d - 1 < d), add_zero]
  have h2n_eq : 2 * n = d * (2 * (q - 1) + 1) + (d - 2) := by
    have : d * (2 * (q - 1) + 1) = 2 * (d * (q - 1)) + d := by ring
    omega
  have hdiv_2n : (2 * n) / d = 2 * (q - 1) + 1 := by
    rw [h2n_eq, mul_add_div (by omega : 0 < d), div_eq_of_lt (by omega : d - 2 < d), add_zero]
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R5.H1 := by
  intro k B hk hkB
  let P := (range (B + 1)).filter Prime
  let M := (factorial (k + 1)) ^ 2 * ∏ q ∈ P, q
  have hP_pos : 0 < ∏ q ∈ P, q := prod_pos fun q hq => (mem_filter.mp hq).2.pos
  have hfac_ge : k + 1 ≤ factorial (k + 1) := self_le_factorial (k + 1)
  have hM_gt : k + 1 < M := by
    have hsq : k + 1 < (factorial (k + 1)) ^ 2 := by nlinarith
    have hmul : (factorial (k + 1)) ^ 2 ≤ M := le_mul_of_pos_right _ hP_pos
    omega
  refine ⟨hM_gt, ?_, ?_⟩
  · intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with hfac_sq | hprim
    · have hle := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hfac_sq)
      omega
    · obtain ⟨q, hqP, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprim
      have hq := mem_filter.mp hqP
      have hpeq := (prime_dvd_prime_iff_eq hp hq.2).mp hpq
      subst hpeq
      exact lt_succ_iff.mp (mem_range.mp hq.1)
  · intro t
    let n := M * (t + 1) - 1
    have hM_le : M ≤ M * (t + 1) := le_mul_of_pos_right M (succ_pos t)
    have hkn : k + 1 ≤ n := by dsimp [n]; omega
    have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
    have hfac_dvd_n1 : (factorial (k + 1)) ^ 2 ∣ n + 1 := by
      rw [hn1]
      exact (dvd_mul_right _ _).trans (dvd_mul_right M (t + 1))
    refine ⟨hkn, ?_, ?_⟩
    · intro p hp hpk
      have : Fact p.Prime := ⟨hp⟩
      have hfac_ne0 : (factorial (k + 1)) ≠ 0 := factorial_ne_zero (k + 1)
      have hch_ne0 : choose n (k + 1) ≠ 0 := (choose_pos hkn).ne'
      set L := padicValNat p (factorial (k + 1)) + 1
      have hv1 : 1 ≤ padicValNat p (factorial (k + 1)) :=
        one_le_padicValNat_of_dvd hfac_ne0 (dvd_factorial hp.pos hpk)
      have hpow_fac : p ^ L ∣ (factorial (k + 1)) ^ 2 := by
        rw [padicValNat_dvd_iff_le (pow_ne_zero 2 hfac_ne0), sq,
          padicValNat.mul hfac_ne0 hfac_ne0]
        dsimp [L]; omega
      have hpow_n1 : p ^ L ∣ n + 1 := hpow_fac.trans hfac_dvd_n1
      have hlhs : (factorial (k + 1)).factorization p + (choose n (k + 1)).factorization p ≤ L := by
        have hmul_eq : (factorial (k + 1)) * choose n (k + 1) = n.descFactorial (k + 1) :=
          (descFactorial_eq_factorial_mul_choose n (k + 1)).symm
        have hfac_add : (factorial (k + 1)).factorization p + (choose n (k + 1)).factorization p =
            (n.descFactorial (k + 1)).factorization p := by
          rw [← hmul_eq, factorization_mul hfac_ne0 hch_ne0, Finsupp.add_apply]
        rw [hfac_add, descFactorial_eq_prod_range]
        have hne : ∀ i ∈ range (k + 1), n - i ≠ 0 := fun i hi => by
          have := mem_range.mp hi; omega
        rw [factorization_prod hne, Finsupp.finset_sum_apply]
        calc ∑ i ∈ range (k + 1), (n - i).factorization p
            = ∑ i ∈ range (k + 1), padicValNat p (n - i) :=
              sum_congr rfl fun i _ => factorization_def (n - i) hp
          _ ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := by
              refine sum_le_sum fun i hi => ?_
              have hik : i < k + 1 := mem_range.mp hi
              have hi_le : padicValNat p (i + 1) ≤ padicValNat p (factorial (k + 1)) :=
                (padicValNat_dvd_iff_le hfac_ne0).mp
                  (pow_padicValNat_dvd.trans (dvd_factorial (succ_pos i) (by omega)))
              exact padicValNat_sub_le hp (by omega) hpow_n1 (by dsimp [L]; omega)
          _ = padicValNat p (factorial (k + 1)) := sum_padicValNat_succ_eq_fac hp (k + 1)
          _ ≤ L := le_succ _
      have hL_log : L ≤ log p (2 * n) := by
        have hle1 : p ^ L ≤ n + 1 := le_of_dvd (succ_pos n) hpow_n1
        exact le_log_of_pow_le hp.one_lt (by omega)
      have hrhs : L ≤ ∑ j ∈ Icc 1 (log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
        calc L = ∑ _j ∈ Icc 1 L, 1 := by simp
          _ = ∑ j ∈ Icc 1 L, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
              refine sum_congr rfl fun j hj => ?_
              obtain ⟨hj1, hjL⟩ := mem_Icc.mp hj
              have hpj2 : 2 ≤ p ^ j := by
                have h1 : p ≤ p ^ j := le_self_pow (by omega) p
                have h2 := hp.two_le; omega
              exact (legendre_term_eq_one_of_dvd_succ hpj2 (by omega)
                ((pow_dvd_pow p hjL).trans hpow_n1)).symm
          _ ≤ ∑ j ∈ Icc 1 (log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
              sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hL_log) (fun _ _ _ => zero_le _)
      exact hlhs.trans hrhs
    · intro p hp hkp hpB i hik hpdvd
      have hp_mem : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
      have hp_dvd_n1 : p ∣ n + 1 := by
        rw [hn1]
        exact ((dvd_prod_of_mem _ hp_mem).trans (dvd_mul_left _ _)).trans (dvd_mul_right M (t + 1))
      have hsplit : (n - i) + (i + 1) = n + 1 := by omega
      have hp_dvd_i1 : p ∣ i + 1 := (dvd_add_right hpdvd).mp (hsplit.symm ▸ hp_dvd_n1)
      have hle := le_of_dvd (succ_pos i) hp_dvd_i1
      omega

