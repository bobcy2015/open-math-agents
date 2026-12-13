import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R1

-- Reduction OeisA63880.unique_primitive_108.R1.H2.R1.H3.R1.H1.R1 of step OeisA63880.unique_primitive_108.R1.H2.R1.H3.R1.H1
-- Credit: @bobcy2015

namespace OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R1_H1_R1

open OeisA63880
open scoped ArithmeticFunction.sigma

private lemma usigma_pos {n : ℕ} (hn : n ≠ 0) : 0 < usigma n := by
  unfold usigma
  apply Finset.sum_pos'
  · intro d hd
    exact Nat.zero_le _
  · refine ⟨1, ?_, by decide⟩
    simp [unitaryDivisors, hn]

private lemma usigma_one : usigma 1 = 1 := by decide

/-- Local 7-adic dominance at every prime power other than a power of 3. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p ≠ 3 →
    padicValNat 7 (usigma (p ^ a)) ≤ padicValNat 7 (σ 1 (p ^ a))

/-- Sigma and unitary sigma are multiplicative on coprime inputs. -/
def H2 : Prop :=
  ∀ a b : ℕ, Nat.Coprime a b →
    σ 1 (a * b) = σ 1 a * σ 1 b ∧ usigma (a * b) = usigma a * usigma b

theorem main : H1 → H2 → OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R1.H1 := by
  intro hlocal hmult m hm heq
  letI : Fact (7 : ℕ).Prime := ⟨by decide⟩
  by_contra hfac
  have hm0 : m ≠ 0 := by
    rcases hm with ⟨k, hk⟩
    omega
  have h3 : ¬ 3 ∣ m := by
    intro hd
    have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hm0 hd
    omega
  have hdom_all : ∀ r : ℕ, ¬ 3 ∣ r →
      padicValNat 7 (usigma r) ≤ padicValNat 7 (σ 1 r) := by
    intro r
    induction r using Nat.recOnPrimeCoprime with
    | zero =>
      intro h
      exact (h (by simp)).elim
    | prime_pow p a hp =>
      intro h3pa
      by_cases ha0 : a = 0
      · subst a
        simpa [pow_zero, usigma_one]
      · by_cases hp3 : p = 3
        · subst p
          exact (h3pa (dvd_pow_self 3 ha0)).elim
        · exact hlocal p a hp hp3
    | coprime a b ha hb hab iha ihb =>
      intro h3ab
      have h3a : ¬ 3 ∣ a := fun hd => h3ab (dvd_mul_of_dvd_left hd b)
      have h3b : ¬ 3 ∣ b := fun hd => h3ab (dvd_mul_of_dvd_right hd a)
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hsigma : σ 1 (a * b) = σ 1 a * σ 1 b := (hmult a b hab).1
      have husigma : usigma (a * b) = usigma a * usigma b := (hmult a b hab).2
      rw [hsigma, husigma,
        padicValNat.mul (p := 7) (ArithmeticFunction.sigma_pos 1 a ha0).ne'
          (ArithmeticFunction.sigma_pos 1 b hb0).ne',
        padicValNat.mul (p := 7) (usigma_pos ha0).ne' (usigma_pos hb0).ne']
      have hba := iha h3a
      have hbb := ihb h3b
      omega
  have hdom := hdom_all m h3
  have hval := congrArg (padicValNat 7) heq
  rw [padicValNat.mul (p := 7) (by decide : (7 : ℕ) ≠ 0)
      (ArithmeticFunction.sigma_pos 1 m hm0).ne',
    padicValNat.mul (p := 7) (by decide : (10 : ℕ) ≠ 0) (usigma_pos hm0).ne',
    padicValNat.self (p := 7) (by decide : 1 < (7 : ℕ)),
    padicValNat.eq_zero_of_not_dvd (p := 7) (by decide : ¬ 7 ∣ 10)] at hval
  omega

end OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R1_H1_R1
