import OMAStatements.S_oeis_a280417
import Mathlib

namespace OMA.S_oeis_a280417.Aux

open Finset Filter Nat Real

lemma block_apply (n s : ℕ) (i : Fin n) : block n s i = decide (Nat.Prime (s + 1 + i.val)) := rfl

lemma complexity_zero : complexity 0 = 1 := by
  unfold complexity
  rw [card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨block 0 0, 0, rfl⟩⟩⟩

def words4 : Finset (Fin 4 → Bool) :=
  {![false, true, true, false], ![true, true, false, true], ![true, false, true, false],
    ![false, true, false, true], ![false, false, false, false], ![true, false, false, false],
    ![false, false, true, false], ![false, true, false, false], ![false, false, false, true]}

lemma even_not_prime (m k : ℕ) (hk : 2 ≤ k) (hm : m = 2 * k) : ¬ Nat.Prime m :=
  not_prime_of_dvd_of_lt (m := 2) ⟨k, hm⟩ le_rfl (by omega)

lemma block4_mem (s : ℕ) : block 4 s ∈ words4 := by
  rcases even_or_odd' s with ⟨k, hk | hk⟩
  · rcases lt_or_ge k 1 with hk1 | hk1
    · have hs : s = 0 := by omega
      subst hs
      decide
    · have h1 : block 4 s 1 = false := by
        show decide (Nat.Prime (s + 1 + 1)) = false
        simpa using even_not_prime (s + 1 + 1) (k + 1) (by omega) (by omega)
      have h3 : block 4 s 3 = false := by
        show decide (Nat.Prime (s + 1 + 3)) = false
        simpa using even_not_prime (s + 1 + 3) (k + 2) (by omega) (by omega)
      have hw : block 4 s = ![block 4 s 0, false, block 4 s 2, false] := by
        funext i
        fin_cases i <;> simp [h1, h3]
      rw [hw]
      cases block 4 s 0 <;> cases block 4 s 2 <;> decide
  · rcases lt_or_ge k 1 with hk1 | hk1
    · have hs : s = 1 := by omega
      subst hs
      decide
    · have h0 : block 4 s 0 = false := by
        show decide (Nat.Prime (s + 1 + 0)) = false
        simpa using even_not_prime (s + 1 + 0) (k + 1) (by omega) (by omega)
      have h2 : block 4 s 2 = false := by
        show decide (Nat.Prime (s + 1 + 2)) = false
        simpa using even_not_prime (s + 1 + 2) (k + 2) (by omega) (by omega)
      have hw : block 4 s = ![false, block 4 s 1, false, block 4 s 3] := by
        funext i
        fin_cases i <;> simp [h0, h2]
      rw [hw]
      cases block 4 s 1 <;> cases block 4 s 3 <;> decide

lemma words4_witness : ∀ w ∈ words4, ∃ s ∈ range 24, block 4 s = w := by
  decide

lemma complexity_four : complexity 4 = 9 := by
  unfold complexity
  have h : card {w : Fin 4 → Bool // ∃ start : ℕ, block 4 start = w} =
      card {w : Fin 4 → Bool // w ∈ words4} := by
    refine card_congr (Equiv.subtypeEquivRight fun w => ⟨?_, ?_⟩)
    · rintro ⟨s, rfl⟩
      exact block4_mem s
    · intro hw
      obtain ⟨s, -, hs⟩ := words4_witness w hw
      exact ⟨s, hs⟩
  rw [h, card_eq_finsetCard]
  rfl

lemma exists_gap (n : ℕ) (hn : n ≠ 0) :
    ∃ P : ℕ, P.Prime ∧ n ≤ P ∧ ∀ j, 1 ≤ j → j ≤ n → ¬ (P + j).Prime := by
  obtain ⟨q, hq, hnq, hq2⟩ := exists_prime_lt_and_le_two_mul n hn
  have hfac : 2 * n ≤ (n + 1).factorial := by
    rw [factorial_succ]
    have := self_le_factorial n
    nlinarith
  have hqN : q ≤ (n + 1).factorial + 1 := by omega
  have hP : findGreatest Nat.Prime ((n + 1).factorial + 1) ≤ (n + 1).factorial + 1 :=
    findGreatest_le _
  refine ⟨findGreatest Prime ((n + 1).factorial + 1), findGreatest_spec hqN hq,
    le_trans hnq.le (le_findGreatest hqN hq), ?_⟩
  intro j hj1 hjn hp
  by_cases h : findGreatest Prime ((n + 1).factorial + 1) + j ≤ (n + 1).factorial + 1
  · exact findGreatest_is_greatest (by omega) h hp
  · have hdvd : findGreatest Prime ((n + 1).factorial + 1) + j - (n + 1).factorial ∣
        findGreatest Prime ((n + 1).factorial + 1) + j := by
      have he : findGreatest Prime ((n + 1).factorial + 1) + j = (n + 1).factorial +
          (findGreatest Prime ((n + 1).factorial + 1) + j - (n + 1).factorial) := by
        omega
      conv_rhs => rw [he]
      exact dvd_add (dvd_factorial (by omega) (by omega)) dvd_rfl
    have hpos := factorial_pos (n + 1)
    exact not_prime_of_dvd_of_lt hdvd (by omega) (by omega) hp

lemma lower (n : ℕ) : n + 1 ≤ complexity n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [complexity_zero]
  obtain ⟨P, hP, hnP, hgap⟩ := exists_gap n hn.ne'
  have hA : ∀ i : ℕ, ∀ hi : i < n, block n (P - 1 - i) ⟨i, hi⟩ = true := by
    intro i hi
    rw [block_apply]
    have he : P - 1 - i + 1 + i = P := by omega
    simp [he, hP]
  have hB : ∀ i : ℕ, i < n → ∀ j : Fin n, i < j.val → block n (P - 1 - i) j = false := by
    intro i hi j hj
    rw [block_apply]
    have he : P - 1 - i + 1 + j.val = P + (j.val - i) := by omega
    simpa [he] using hgap (j.val - i) (by omega) (by omega)
  have hC : ∀ j : Fin n, block n P j = false := by
    intro j
    rw [block_apply]
    have he : P + 1 + j.val = P + (j.val + 1) := by omega
    simpa [he] using hgap (j.val + 1) (by omega) (by omega)
  let g : ℕ → (Fin n → Bool) := fun i => if i < n then block n (P - 1 - i) else block n P
  have hg : ∀ a b : ℕ, a < b → b ≤ n → g a ≠ g b := by
    intro a b hab hbn heq
    have ha : a < n := by omega
    rcases lt_or_ge b n with hb | hb
    · have h1 := congrFun heq ⟨b, hb⟩
      simp only [g, if_pos ha, if_pos hb] at h1
      rw [hA b hb, hB a ha ⟨b, hb⟩ hab] at h1
      exact Bool.false_ne_true h1
    · have h1 := congrFun heq ⟨a, ha⟩
      simp only [g, if_pos ha, if_neg (show ¬ b < n by omega)] at h1
      rw [hA a ha, hC] at h1
      exact absurd h1 (by decide)
  let f : Fin (n + 1) → {w : Fin n → Bool // ∃ start : ℕ, block n start = w} := fun i =>
    ⟨g i.val, by
      by_cases h : i.val < n
      · exact ⟨P - 1 - i.val, by simp [g, h]⟩
      · exact ⟨P, by simp [g, h]⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hab' : g a.val = g b.val := congrArg Subtype.val hab
    by_contra hne
    have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact hg a.val b.val h (by omega) hab'
    · exact hg b.val a.val h (by omega) hab'.symm
  have := card_le_card_of_injective f hf
  simpa [complexity] using this

lemma upper (M : ℕ) (hM : 0 < M) (n : ℕ) :
    complexity n ≤ M + M * 2 ^ (totient M * (n / M + 1)) := by
  classical
  have hc : complexity n = (univ.filter (fun w : Fin n → Bool => ∃ s, block n s = w)).card := by
    unfold complexity
    rw [card_eq_fintype_card, Fintype.card_subtype]
  let T : ℕ → Finset (Fin n) := fun r => univ.filter (fun i : Fin n => Coprime M (r + 1 + i.val))
  let big : Finset (Fin n → Bool) := (range M).biUnion (fun r =>
      (T r).powerset.image (fun t : Finset (Fin n) => fun i => decide (i ∈ t)))
  have hsub : univ.filter (fun w : Fin n → Bool => ∃ s, block n s = w) ⊆
      (range M).image (block n) ∪ big := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨s, rfl⟩ := hw
    rcases lt_or_ge s M with hs | hs
    · exact mem_union_left _ (mem_image_of_mem _ (mem_range.2 hs))
    · refine mem_union_right _ (mem_biUnion.2 ⟨s % M, mem_range.2 (mod_lt _ hM), ?_⟩)
      refine mem_image.2 ⟨univ.filter (fun i => block n s i = true), ?_, ?_⟩
      · rw [mem_powerset]
        intro i hi
        simp only [mem_filter, mem_univ, true_and, T] at hi ⊢
        have hp : Nat.Prime (s + 1 + i.val) := by simpa [block_apply] using hi
        have hcop : Coprime M (s + 1 + i.val) :=
          (coprime_of_lt_prime hM.ne' (by omega) hp).symm
        have he : s + 1 + i.val = (s % M + 1 + i.val) + (s / M) * M := by
          have h := mod_add_div s M
          linarith [mul_comm M (s / M)]
        rw [he] at hcop
        exact (coprime_add_mul_right_right M (s % M + 1 + i.val) (s / M)).mp hcop
      · funext i
        simp
  have hT : ∀ r, (T r).card ≤ totient M * (n / M + 1) := by
    intro r
    calc (T r).card ≤ ((Ico (r + 1) (r + 1 + n)).filter (fun x => Coprime M x)).card := by
          refine card_le_card_of_injOn (fun i : Fin n => r + 1 + i.val) ?_ ?_
          · intro i hi
            simp only [T, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
            simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
            exact ⟨⟨by omega, by omega⟩, hi⟩
          · intro a _ b _ h
            exact Fin.ext (by simpa using h)
      _ ≤ totient M * (n / M + 1) := Ico_filter_coprime_le (r + 1) n hM.ne'
  calc complexity n = (univ.filter (fun w : Fin n → Bool => ∃ s, block n s = w)).card := hc
    _ ≤ ((range M).image (block n) ∪ big).card := card_le_card hsub
    _ ≤ ((range M).image (block n)).card + big.card := card_union_le _ _
    _ ≤ M + M * 2 ^ (totient M * (n / M + 1)) := by
      gcongr
      · exact card_image_le.trans (card_range M).le
      · calc big.card ≤ ∑ r ∈ range M, ((T r).powerset.image
                (fun t : Finset (Fin n) => fun i => decide (i ∈ t))).card := card_biUnion_le
          _ ≤ ∑ r ∈ range M, 2 ^ (totient M * (n / M + 1)) := by
            refine sum_le_sum fun r _ => card_image_le.trans ?_
            rw [card_powerset]
            exact Nat.pow_le_pow_right (by norm_num) (hT r)
          _ = M * 2 ^ (totient M * (n / M + 1)) := by
            rw [sum_const, card_range, smul_eq_mul]

lemma exists_totient_lt (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ (totient M : ℝ) < δ * M := by
  have hnonneg : ∀ n, 0 ≤ Set.indicator {p | Prime p} (fun n : ℕ => (1 : ℝ) / n) n :=
    fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).1
    not_summable_one_div_on_primes
  obtain ⟨K, hK⟩ := (ht.eventually_gt_atTop (log (1 / δ))).exists
  have hsum : ∑ i ∈ range K, Set.indicator {p | Prime p} (fun n : ℕ => (1 : ℝ) / n) i =
      ∑ p ∈ (range K).filter Prime, (1 : ℝ) / p := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  have hSprime : ∀ p ∈ (range K).filter Prime, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hMpos : 0 < ∏ p ∈ (range K).filter Prime, p :=
    prod_pos fun p hp => (hSprime p hp).pos
  refine ⟨∏ p ∈ (range K).filter Prime, p, hMpos, ?_⟩
  have htot : (totient (∏ p ∈ (range K).filter Prime, p) : ℝ) =
      ((∏ p ∈ (range K).filter Prime, p : ℕ) : ℝ) *
        ∏ p ∈ (range K).filter Prime, (1 - (p : ℝ)⁻¹) := by
    have h := totient_eq_mul_prod_factors (∏ p ∈ (range K).filter Prime, p)
    rw [primeFactors_prod hSprime] at h
    have h' := congrArg (Rat.cast : ℚ → ℝ) h
    push_cast at h'
    simpa using h'
  have hprod : ∏ p ∈ (range K).filter Prime, (1 - (p : ℝ)⁻¹) ≤
      exp (-(∑ p ∈ (range K).filter Prime, (1 : ℝ) / p)) := by
    rw [← Finset.sum_neg_distrib, exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hSprime p hp).two_le
      rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ (by linarith)
    · intro p _
      rw [one_div]
      exact one_sub_le_exp_neg _
  have hexp : exp (-(∑ p ∈ (range K).filter Prime, (1 : ℝ) / p)) < δ := by
    rw [← hsum]
    calc exp (-(∑ i ∈ range K, Set.indicator {p | Prime p}
            (fun n : ℕ => (1 : ℝ) / n) i)) < exp (-(log (1 / δ))) :=
          Real.exp_lt_exp.2 (by linarith)
      _ = δ := by rw [one_div, log_inv, neg_neg, exp_log hδ]
  rw [htot]
  have hMr : (0 : ℝ) < ((∏ p ∈ (range K).filter Prime, p : ℕ) : ℝ) := by exact_mod_cast hMpos
  calc ((∏ p ∈ (range K).filter Prime, p : ℕ) : ℝ) *
        ∏ p ∈ (range K).filter Prime, (1 - (p : ℝ)⁻¹)
      ≤ ((∏ p ∈ (range K).filter Prime, p : ℕ) : ℝ) *
        exp (-(∑ p ∈ (range K).filter Prime, (1 : ℝ) / p)) :=
        mul_le_mul_of_nonneg_left hprod hMr.le
    _ < ((∏ p ∈ (range K).filter Prime, p : ℕ) : ℝ) * δ := mul_lt_mul_of_pos_left hexp hMr
    _ = δ * ((∏ p ∈ (range K).filter Prime, p : ℕ) : ℝ) := mul_comm _ _

lemma entropy :
    Tendsto (fun n : ℕ => log (complexity n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with n
    have h1 : (1 : ℝ) ≤ complexity n := by exact_mod_cast le_trans (by omega) (lower n)
    have h2 : 0 ≤ log (complexity n : ℝ) / n :=
      div_nonneg (log_nonneg h1) (cast_nonneg n)
    linarith
  · intro b hb
    have hlog2 : 0 < Real.log 2 := log_pos (by norm_num)
    have hδ : 0 < b / (2 * Real.log 2) := div_pos hb (by positivity)
    obtain ⟨M, hM, hMδ⟩ := exists_totient_lt (b / (2 * log 2)) hδ
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    obtain ⟨N, hN⟩ := exists_nat_gt
      (2 * (log (2 * M) + (totient M : ℝ) * log 2) / b)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hc1 : (1 : ℝ) ≤ complexity n := by exact_mod_cast le_trans (by omega) (lower n)
    have hc : (complexity n : ℝ) ≤ 2 * M * 2 ^ (totient M * (n / M + 1)) := by
      have h := upper M hM n
      have h1 : 1 ≤ 2 ^ (totient M * (n / M + 1)) := one_le_two_pow
      have h2 : complexity n ≤ 2 * M * 2 ^ (totient M * (n / M + 1)) := by nlinarith
      exact_mod_cast h2
    have hlog : log (complexity n : ℝ) ≤
        log (2 * M) + ((totient M * (n / M + 1) : ℕ) : ℝ) * log 2 := by
      calc log (complexity n : ℝ) ≤ log (2 * M * 2 ^ (totient M * (n / M + 1))) :=
            log_le_log (by linarith) hc
        _ = log (2 * M) + ((totient M * (n / M + 1) : ℕ) : ℝ) * log 2 := by
            rw [log_mul (by positivity) (by positivity), log_pow]
    have hkey : ((totient M * (n / M + 1) : ℕ) : ℝ) ≤
        n * (b / (2 * log 2)) + totient M := by
      push_cast
      have hdiv : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / M := cast_div_le
      have hratio : (totient M : ℝ) / M < b / (2 * log 2) := by
        rw [div_lt_iff₀ hMr]
        linarith
      have heq : (totient M : ℝ) * ((n : ℝ) / M) = n * ((totient M : ℝ) / M) := by
        field_simp
      have hφ : (0 : ℝ) ≤ totient M := cast_nonneg _
      calc (totient M : ℝ) * (((n / M : ℕ) : ℝ) + 1)
          = (totient M : ℝ) * ((n / M : ℕ) : ℝ) + totient M := by ring
        _ ≤ (totient M : ℝ) * ((n : ℝ) / M) + totient M := by gcongr
        _ ≤ n * (b / (2 * log 2)) + totient M := by
            rw [heq]
            gcongr
    have hfin : log (complexity n : ℝ) ≤
        (log (2 * M) + (totient M : ℝ) * log 2) + n * b / 2 := by
      have h3 : ((totient M * (n / M + 1) : ℕ) : ℝ) * log 2 ≤
          (n * (b / (2 * log 2)) + totient M) * log 2 :=
        mul_le_mul_of_nonneg_right hkey hlog2.le
      have h4 : (n * (b / (2 * log 2)) + totient M) * log 2 =
          n * b / 2 + (totient M : ℝ) * log 2 := by
        field_simp
      linarith
    have hA : log (2 * M) + (totient M : ℝ) * log 2 < n * b / 2 := by
      have h5 := lt_of_lt_of_le hN hnN
      rw [div_lt_iff₀ hb] at h5
      linarith
    rw [div_lt_iff₀ hnpos]
    linarith

end OMA.S_oeis_a280417.Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a280417.main :=
  ⟨OMA.S_oeis_a280417.Aux.complexity_zero, OMA.S_oeis_a280417.Aux.complexity_four,
    OMA.S_oeis_a280417.Aux.lower, OMA.S_oeis_a280417.Aux.entropy⟩
