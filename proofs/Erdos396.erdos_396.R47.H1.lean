import OMAReductions.R_Erdos396_erdos_396_R47
import Mathlib

open Finset Nat

-- Step Erdos396.erdos_396.R47.H1 by faddat (claude-code, claude-opus-5-5)
-- Let i0 maximize v_p(n - i) over i at most k, with value r. For i other than i0,
-- v_p(n - i) is at most v_p(|i0 - i|), with equality when v_p(|i0 - i|) < r (ultrametric
-- inequality), and the product of the |i0 - i| is i0! (k - i0)!. When k < p^r every
-- |i0 - i| is below p^r, so all these are equalities and i0 is unique.

namespace O6e396r47

theorem vmin (p x y : ℕ) (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : y.factorization p < x.factorization p) :
    (x + y).factorization p = y.factorization p := by
  have hm : x + y ≠ 0 := by omega
  have hey : p ^ y.factorization p ∣ y := ordProj_dvd y p
  have hex : p ^ y.factorization p ∣ x :=
    dvd_trans (pow_dvd_pow p hlt.le) (ordProj_dvd x p)
  have h1 := (hp.pow_dvd_iff_le_factorization hm).mp (dvd_add hex hey)
  have h2 : ¬ y.factorization p + 1 ≤ (x + y).factorization p := by
    intro h
    have hd := (hp.pow_dvd_iff_le_factorization hm).mpr h
    have hx1 : p ^ (y.factorization p + 1) ∣ x :=
      dvd_trans (pow_dvd_pow p hlt) (ordProj_dvd x p)
    exact pow_succ_factorization_not_dvd hy hp ((Nat.dvd_add_right hx1).mp hd)
  omega

/-- the comparison for one index `i ≠ i0`; `y` is the distance `|i0 - i|` -/
theorem cmp (p n r i i0 y : ℕ) (hp : p.Prime) (hn : i < n) (hn0 : i0 < n) (hy : y ≠ 0)
    (hr : (n - i0).factorization p = r) (hmax : (n - i).factorization p ≤ r)
    (hrel : n - i = (n - i0) + y ∨ n - i0 = (n - i) + y) :
    (n - i).factorization p ≤ y.factorization p ∧
      (y.factorization p < r → (n - i).factorization p = y.factorization p) := by
  have hA : n - i ≠ 0 := by omega
  have hB : n - i0 ≠ 0 := by omega
  have key : y.factorization p < r → (n - i).factorization p = y.factorization p := by
    intro hlt
    rcases hrel with h | h
    · rw [h]; exact vmin p _ _ hp hB hy (by omega)
    · rcases lt_trichotomy ((n - i).factorization p) (y.factorization p) with h1 | h1 | h1
      · have := vmin p y (n - i) hp hy hA h1
        rw [add_comm] at this
        rw [← h] at this
        omega
      · exact h1
      · have := vmin p (n - i) y hp hA hy h1
        rw [← h] at this
        omega
  refine ⟨?_, key⟩
  by_cases hlt : y.factorization p < r
  · exact (key hlt).le
  · omega

theorem split_sum (f : ℕ → ℕ) (k i0 : ℕ) (hi : i0 ≤ k) :
    ∑ i ∈ range (k + 1), f i =
      ∑ i ∈ range i0, f i + f i0 + ∑ j ∈ range (k - i0), f (i0 + 1 + j) := by
  rw [show k + 1 = (i0 + 1) + (k - i0) by omega, sum_range_add, sum_range_succ]

theorem fact_left (p i0 : ℕ) :
    ∑ i ∈ range i0, (i0 - i).factorization p = (i0.factorial).factorization p := by
  rw [← descFactorial_self, descFactorial_eq_prod_range,
    factorization_prod (fun i hi => by have := mem_range.mp hi; omega)]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]

theorem fact_right (p m : ℕ) :
    ∑ j ∈ range m, (j + 1).factorization p = (m.factorial).factorization p := by
  rw [← prod_range_add_one_eq_factorial,
    factorization_prod (fun i _ => by omega)]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]

theorem part1 (p k n : ℕ) (hp : p.Prime) (hk : k < n) (i0 : ℕ) (hi0 : i0 ≤ k)
    (hmax : ∀ i ∈ range (k + 1), (n - i).factorization p ≤ (n - i0).factorization p) :
    let r := (n - i0).factorization p
    p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p) ≤ n ∧
      (n.descFactorial (k + 1)).factorization p ≤
        r + (i0.factorial).factorization p + ((k - i0).factorial).factorization p ∧
      (n.descFactorial (k + 1)).factorization p ≤ r + (k.factorial).factorization p ∧
      (k < p ^ r →
        (∀ i ∈ range (k + 1), (n - i).factorization p = r → i = i0) ∧
        (n.descFactorial (k + 1)).factorization p =
          r + (i0.factorial).factorization p + ((k - i0).factorial).factorization p ∧
        (n.descFactorial (k + 1)).factorization p + (k.choose i0).factorization p =
          r + (k.factorial).factorization p) := by
  intro r
  have hrdef : r = (n - i0).factorization p := rfl
  have hD : (n.descFactorial (k + 1)).factorization p =
      ∑ i ∈ range (k + 1), (n - i).factorization p := by
    rw [descFactorial_eq_prod_range, factorization_prod (fun i hi => by
      have := mem_range.mp hi; omega)]
    simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  rw [split_sum _ k i0 hi0] at hD
  -- termwise comparisons
  have hL : ∀ i ∈ range i0, (n - i).factorization p ≤ (i0 - i).factorization p ∧
      ((i0 - i).factorization p < r → (n - i).factorization p = (i0 - i).factorization p) := by
    intro i hi
    have := mem_range.mp hi
    exact cmp p n r i i0 (i0 - i) hp (by omega) (by omega) (by omega) rfl
      (hmax i (mem_range.mpr (by omega))) (Or.inl (by omega))
  have hR : ∀ j ∈ range (k - i0),
      (n - (i0 + 1 + j)).factorization p ≤ (j + 1).factorization p ∧
      ((j + 1).factorization p < r →
        (n - (i0 + 1 + j)).factorization p = (j + 1).factorization p) := by
    intro j hj
    have := mem_range.mp hj
    exact cmp p n r (i0 + 1 + j) i0 (j + 1) hp (by omega) (by omega) (by omega) rfl
      (hmax _ (mem_range.mpr (by omega))) (Or.inr (by omega))
  have hle1 : ∑ i ∈ range i0, (n - i).factorization p ≤ (i0.factorial).factorization p := by
    rw [← fact_left]; exact sum_le_sum (fun i hi => (hL i hi).1)
  have hle2 : ∑ j ∈ range (k - i0), (n - (i0 + 1 + j)).factorization p ≤
      ((k - i0).factorial).factorization p := by
    rw [← fact_right]; exact sum_le_sum (fun j hj => (hR j hj).1)
  -- k! = C(k, i0) i0! (k - i0)!
  have hk! : (k.factorial).factorization p = (k.choose i0).factorization p +
      (i0.factorial).factorization p + ((k - i0).factorial).factorization p := by
    rw [← choose_mul_factorial_mul_factorial hi0,
      Nat.factorization_mul (mul_ne_zero (choose_pos hi0).ne' (factorial_ne_zero _))
        (factorial_ne_zero _),
      Nat.factorization_mul (choose_pos hi0).ne' (factorial_ne_zero _)]
    simp only [Finsupp.coe_add, Pi.add_apply]
  have hbound : (n.descFactorial (k + 1)).factorization p ≤
      r + (i0.factorial).factorization p + ((k - i0).factorial).factorization p := by
    rw [hD]; omega
  have hpr : p ^ r ≤ n := by
    have := ordProj_le p (show n - i0 ≠ 0 by omega)
    rw [← hrdef] at this
    omega
  refine ⟨?_, hbound, by omega, fun hkr => ?_⟩
  · calc p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p)
        ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ n := hpr
  -- below p ^ r every distance has valuation below r
  have hsmall : ∀ y, 0 < y → y ≤ k → y.factorization p < r := by
    intro y hy hyk
    have := ordProj_le p (show y ≠ 0 by omega)
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by omega)
  have heq1 : ∑ i ∈ range i0, (n - i).factorization p = (i0.factorial).factorization p := by
    rw [← fact_left]
    exact sum_congr rfl (fun i hi => (hL i hi).2
      (hsmall _ (by have := mem_range.mp hi; omega) (by omega)))
  have heq2 : ∑ j ∈ range (k - i0), (n - (i0 + 1 + j)).factorization p =
      ((k - i0).factorial).factorization p := by
    rw [← fact_right]
    exact sum_congr rfl (fun j hj => (hR j hj).2
      (hsmall _ (by omega) (by have := mem_range.mp hj; omega)))
  refine ⟨fun i hi hir => ?_, by rw [hD]; omega, by rw [hD]; omega⟩
  -- uniqueness of i0
  by_contra hne
  have hi := mem_range.mp hi
  have hpi : p ^ r ∣ n - i := by
    rw [← hir]; exact ordProj_dvd _ _
  have hpi0 : p ^ r ∣ n - i0 := ordProj_dvd _ _
  rcases lt_or_gt_of_ne hne with h | h
  · have e : n - i = (n - i0) + (i0 - i) := by omega
    rw [e] at hpi
    have := le_of_dvd (by omega) ((Nat.dvd_add_right hpi0).mp hpi)
    omega
  · have e : n - i0 = (n - i) + (i - i0) := by omega
    rw [e] at hpi0
    have := le_of_dvd (by omega) ((Nat.dvd_add_right hpi).mp hpi0)
    omega

end O6e396r47

open Nat Finset O6e396r47 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R47.H1 := by
  have P1 : ∀ p k n : ℕ, p.Prime → k < n →
      let r := (range (k + 1)).sup (fun i => (n - i).factorization p)
      p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p) ≤ n ∧
      ∃ i₀ ∈ range (k + 1),
        (n - i₀).factorization p = r ∧
        (n.descFactorial (k + 1)).factorization p ≤
          r + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p ∧
        (n.descFactorial (k + 1)).factorization p ≤ r + (k.factorial).factorization p ∧
        (k < p ^ r →
          (∀ i ∈ range (k + 1), (n - i).factorization p = r → i = i₀) ∧
          (n.descFactorial (k + 1)).factorization p =
            r + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p ∧
          (n.descFactorial (k + 1)).factorization p + (k.choose i₀).factorization p =
            r + (k.factorial).factorization p) := by
    intro p k n hp hk r
    obtain ⟨i0, hi0, hmax⟩ := exists_max_image (range (k + 1))
      (fun i => (n - i).factorization p) ⟨0, by simp⟩
    have hr : r = (n - i0).factorization p :=
      le_antisymm (Finset.sup_le hmax) (le_sup (f := fun i => (n - i).factorization p) hi0)
    have h := part1 p k n hp hk i0 (by have := mem_range.mp hi0; omega) hmax
    rw [hr]
    exact ⟨h.1, i0, hi0, rfl, h.2⟩
  refine ⟨P1, ?_⟩
  intro k n hk
  have hD0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, descFactorial_eq_zero_iff_lt]; omega
  constructor
  · intro hdvd p hp _
    exact ⟨(P1 p k n hp hk).1,
      (factorization_le_iff_dvd hD0 (centralBinom_ne_zero n)).mpr hdvd p⟩
  · intro h
    rw [← factorization_le_iff_dvd hD0 (centralBinom_ne_zero n)]
    intro p
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ n.descFactorial (k + 1)
      · exact (h p hp hpd).2
      · rw [factorization_eq_zero_of_not_dvd hpd]; exact zero_le _
    · rw [factorization_eq_zero_of_not_prime _ hp]; exact zero_le _
