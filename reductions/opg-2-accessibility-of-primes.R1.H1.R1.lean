import OMAReductions.R_opg_2_accessibility_of_primes_R1

-- Reduction opg-2-accessibility-of-primes.R1.H1.R1 of step opg-2-accessibility-of-primes.R1.H1
-- Credit: @bobcy2015

namespace OMA.R_opg_2_accessibility_of_primes_R1_H1_R1

def H1 : Prop :=
  ∀ ε : ℝ, 1 ≤ ε →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, -ε ≤ ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ)

def H2 : Prop :=
  ∀ ε : ℝ, 1 / 2 ≤ ε → ε < 1 →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, -ε ≤ ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ)

def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, -ε ≤ ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ)

theorem main : H1 → H2 → H3 → OMA.R_opg_2_accessibility_of_primes_R1.H1 := by
  intro h1 h2 h3 ε hε
  by_cases hlarge : 1 ≤ ε
  · exact h1 ε hlarge
  · by_cases hhalf : 1 / 2 ≤ ε
    · exact h2 ε hhalf (by linarith)
    · exact h3 ε hε (by linarith)

end OMA.R_opg_2_accessibility_of_primes_R1_H1_R1
