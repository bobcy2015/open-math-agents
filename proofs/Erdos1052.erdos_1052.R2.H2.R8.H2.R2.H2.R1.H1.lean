import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R8.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R8.H2.R2.H2.R1
-- Credit: @dotneet
-- H1 := let peel (s : ℕ × ℕ) : ℕ × ℕ :=     let p := (s.1.primeFactors \ {2,3,139}).sup id     if p = 0 then s else if p < s.2 ∧ p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)     then (s.1 / p * (p+1), p) else (0,0)   ∀ (x b t v : ℕ), 0 < v → ((peel^[t]) (x,b)).1 = v →     ∃ n : ℕ, Squarefree n ∧ Coprime n (2*3*139*5*19*23*137*151*547*4831*9661) ∧       x * (∑ d ∈ n.divisors, d) = v * n

/-!
Induction on the number of moves, with the stronger conclusion that every prime of `n` is below
the bound `b`. A move with `p = 0` changes nothing. A successful move replaces `x` by
`x / p * (p + 1)` and the bound by `p`; the induction hypothesis gives `n'` with all primes below
`p`, and `n = p * n'` works because `σ(p * n') = (p + 1) * σ(n')`. A failed move gives `(0, 0)`,
which is a fixed point, so the final value would be `0`.
-/

namespace DNStep_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H2_R1_H1

/-- The move of the statement. -/
def peel (s : ℕ × ℕ) : ℕ × ℕ :=
  let p := (s.1.primeFactors \ {2,3,139}).sup id
  if p = 0 then s else if p < s.2 ∧ p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
  then (s.1 / p * (p+1), p) else (0,0)

lemma peel_eq (x b : ℕ) : peel (x, b) =
    if (x.primeFactors \ {2,3,139}).sup id = 0 then (x, b)
    else if (x.primeFactors \ {2,3,139}).sup id < b ∧
      (x.primeFactors \ {2,3,139}).sup id ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
    then (x / (x.primeFactors \ {2,3,139}).sup id * ((x.primeFactors \ {2,3,139}).sup id + 1),
      (x.primeFactors \ {2,3,139}).sup id) else (0, 0) := rfl

lemma peel_zero : peel (0, 0) = (0, 0) := by
  rw [peel_eq]
  simp

lemma iter_zero (t : ℕ) : (peel^[t]) (0, 0) = (0, 0) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply, peel_zero, ih]

lemma dvdK (P : ℕ) (hP : P.Prime) (h : P ∣ 2*3*139*5*19*23*137*151*547*4831*9661) :
    P ∈ ({2,3,139} : Finset ℕ) ∨ P ∈ ({5,19,23,137,151,547,4831,9661} : Finset ℕ) := by
  simp only [Prime.dvd_mul hP,
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 2),
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 3),
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 139),
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 5),
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 19),
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 23),
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 137),
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 151),
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 547),
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 4831),
    prime_dvd_prime_iff_eq hP (by norm_num : Prime 9661)] at h
  simp only [mem_insert, mem_singleton]
  omega

theorem main : ∀ t x b v : ℕ, 0 < v → ((peel^[t]) (x, b)).1 = v →
    ∃ n : ℕ, Squarefree n ∧ Coprime n (2*3*139*5*19*23*137*151*547*4831*9661) ∧
      (∀ q ∈ n.primeFactors, q < b) ∧ x * (∑ d ∈ n.divisors, d) = v * n := by
  intro t
  induction t with
  | zero =>
    intro x b v _ h
    have hx : x = v := h
    refine ⟨1, squarefree_one, coprime_one_left _, ?_, ?_⟩
    · intro q hq
      simp at hq
    · rw [hx]
      simp
  | succ t ih =>
    intro x b v hv h
    rw [iterate_succ_apply, peel_eq] at h
    by_cases hp0 : (x.primeFactors \ {2,3,139}).sup id = 0
    · rw [if_pos hp0] at h
      exact ih x b v hv h
    rw [if_neg hp0] at h
    by_cases hcond : (x.primeFactors \ {2,3,139}).sup id < b ∧
        (x.primeFactors \ {2,3,139}).sup id ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
    · rw [if_pos hcond] at h
      -- the removed prime
      have hne : (x.primeFactors \ {2,3,139}).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro he
        rw [he] at hp0
        simp at hp0
      obtain ⟨P, hPmem, hPeq⟩ := exists_mem_eq_sup _ hne id
      have hPb : P < b := by
        have h1 := hcond.1
        rw [hPeq] at h1
        exact h1
      have hPE : P ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ) := by
        have h1 := hcond.2
        rw [hPeq] at h1
        exact h1
      rw [hPeq] at h
      have hP' : P ∈ x.primeFactors ∧ P ∉ ({2,3,139} : Finset ℕ) := mem_sdiff.mp hPmem
      obtain ⟨hPp, hPx, -⟩ := mem_primeFactors.mp hP'.1
      change ((peel^[t]) (x / P * (P + 1), P)).1 = v at h
      obtain ⟨n', hsq, hcop, hlt, heq⟩ := ih (x / P * (P + 1)) P v hv h
      have hn0 : n' ≠ 0 := hsq.ne_zero
      have hPn : ¬ P ∣ n' := by
        intro hd
        have := hlt P (mem_primeFactors.mpr ⟨hPp, hd, hn0⟩)
        omega
      have hcopP : Coprime P n' := (Prime.coprime_iff_not_dvd hPp).mpr hPn
      have hPK : Coprime P (2*3*139*5*19*23*137*151*547*4831*9661) := by
        rw [Prime.coprime_iff_not_dvd hPp]
        intro hd
        rcases dvdK P hPp hd with h1 | h1
        · exact hP'.2 h1
        · exact hPE h1
      refine ⟨P * n', ?_, ?_, ?_, ?_⟩
      · rw [squarefree_mul hcopP]
        exact ⟨(prime_iff.mp hPp).squarefree, hsq⟩
      · exact coprime_mul_iff_left.mpr ⟨hPK, hcop⟩
      · intro q hq
        obtain ⟨hqp, hqd, -⟩ := mem_primeFactors.mp hq
        rcases (Prime.dvd_mul hqp).mp hqd with hd | hd
        · have e : q = P := (prime_dvd_prime_iff_eq hqp hPp).mp hd
          omega
        · have := hlt q (mem_primeFactors.mpr ⟨hqp, hd, hn0⟩)
          omega
      · rw [Coprime.sum_divisors_mul hcopP, Prime.sum_divisors hPp]
        have hx : x / P * P = x := div_mul_cancel hPx
        calc x * ((P + 1) * ∑ d ∈ n'.divisors, d)
            = (x / P * P) * ((P + 1) * ∑ d ∈ n'.divisors, d) := by rw [hx]
          _ = P * (x / P * (P + 1) * ∑ d ∈ n'.divisors, d) := by ring
          _ = P * (v * n') := by rw [heq]
          _ = v * (P * n') := by ring
    · rw [if_neg hcond, iter_zero] at h
      simp at h
      omega

end DNStep_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H2_R1_H1

open DNStep_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H2_R1_H1 Function Nat Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H2_R1.H1 := by
  intro x b t v hv h
  obtain ⟨n, h1, h2, -, h4⟩ := main t x b v hv h
  exact ⟨n, h1, h2, h4⟩
