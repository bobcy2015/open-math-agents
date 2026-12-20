import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R3

open Nat Finset

private lemma ppe (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← support_factorization]
  exact prod_factorization_pow_eq_self hn

private lemma gpf (e : ℕ → ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (he : ∀ p ∈ T, e p ≠ 0) :
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  induction T using induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (mem_insert_of_mem hp)
    have hap := hT a (mem_insert_self a T)
    rw [prod_insert ha, primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT' p hp).ne_zero),
      primeFactors_pow _ (he a (mem_insert_self a T)), hap.primeFactors,
      ih hT' fun p hp => he p (mem_insert_of_mem hp)]
    exact (insert_eq a T).symm

private lemma usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hPp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp => by
    have h := mem_primeFactors.mp hp
    exact (h.1.factorization_pos_of_dvd h.2.2 h.2.1).ne'
  have hins : (Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    unfold Erdos1052.properUnitaryDivisors
    rw [← Ico_insert_right hn, filter_insert,
      if_pos ⟨dvd_rfl, by rw [div_self hn]; exact coprime_one_right n⟩]
  rw [prod_one_add, add_comm, ← sum_insert (f := fun d => d) (by simp [Erdos1052.properUnitaryDivisors] : n ∉ _), ← hins]
  symm
  refine sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hT' : T ⊆ n.primeFactors := mem_powerset.mp hT
    have hsd := prod_sdiff (f := fun p => p ^ n.factorization p) hT'
    rw [ppe n hn0] at hsd
    have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
      prod_pos fun p hp => pow_pos (hPp p (hT' hp)).pos _
    have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hapos, le_of_dvd hn hdvd⟩, hdvd, ?_⟩
    rw [div_eq_of_eq_mul_left hapos hsd.symm]
    refine Coprime.prod_left fun p hp => Coprime.prod_right fun q hq => ?_
    have hq' := mem_sdiff.mp hq
    exact coprime_pow_primes _ _ (hPp p (hT' hp)) (hPp q hq'.1) fun h => hq'.2 (h ▸ hp)
  · intro d hd
    exact mem_powerset.mpr (primeFactors_mono (mem_filter.mp hd).2.1 hn0)
  · intro T hT
    have hT' : T ⊆ n.primeFactors := mem_powerset.mp hT
    exact gpf _ T (fun p hp => hPp p (hT' hp)) fun p hp => hPe p (hT' hp)
  · intro d hd
    obtain ⟨hd1, hdn, hcop⟩ := mem_filter.mp hd
    have hd0 : d ≠ 0 := by have := (mem_Icc.mp hd1).1; omega
    have hq0 : n / d ≠ 0 := (div_pos (le_of_dvd hn hdn) (pos_of_ne_zero hd0)).ne'
    refine Eq.trans (prod_congr rfl fun p hp => ?_) (ppe d hd0)
    have hnot : ¬ p ∣ n / d := fun h => (prime_of_mem_primeFactors hp).one_lt.ne'
      (dvd_one.mp (Coprime.gcd_eq_one hcop ▸ dvd_gcd (dvd_of_mem_primeFactors hp) h))
    conv_lhs => rw [← mul_div_cancel' hdn]
    rw [factorization_mul hd0 hq0, Finsupp.add_apply,
      factorization_eq_zero_of_not_dvd hnot, add_zero]
  · intro T _
    rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R1_H2_R3.H3 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    have := usum n hn.2
    have := hn.1
    omega
  have h1 : 2 ^ ∑ p ∈ n.primeFactors, ((if p ≠ 2 then 1 else 0) +
      if p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3 then 1 else 0) ∣ 2 * n := by
    rw [← hs, ← prod_pow_eq_pow_sum]
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    by_cases hp2 : p = 2
    · simp [hp2]
    · have ho : Odd (p ^ n.factorization p) :=
        ((prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
      simp only [hp2, ne_eq, not_false_eq_true, true_and, if_true]
      split_ifs with h
      · rw [h.1, pow_one]
        norm_num
        omega
      · simpa using (odd_one.add_odd ho).two_dvd
  have h2 := (prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn0)).mp h1
  rw [factorization_mul (by decide) hn0, Finsupp.add_apply,
    prime_two.factorization_self, add_comm] at h2
  rw [sum_add_distrib, ← card_filter, ← card_filter, filter_ne'] at h2
  omega
