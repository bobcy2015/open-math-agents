import OMAStatements.S_oeis_a370574
import Mathlib

open Nat

namespace B1XorSq

theorem X (a b J : ℕ) (h : a / 2 ^ J = b / 2 ^ J) : a ^^^ b = a % 2 ^ J ^^^ b % 2 ^ J := by
  have := div_add_mod (a ^^^ b) (2 ^ J)
  rw [xor_div_two_pow, h, xor_self, xor_mod_two_pow] at this
  simpa using this.symm

theorem L (t : ℕ) (ht : t % 4 = 1) (i : ℕ) : ∃ k, k < 2 ^ (i + 1) ∧
    (k ^ 2 ^^^ (k + 1) ^ 2) % 2 ^ (i + 2) = t % 2 ^ (i + 2) := by
  induction i with
  | zero => exact ⟨0, by norm_num, by simpa using ht.symm⟩
  | succ i ih =>
    obtain ⟨k, hk, hmod⟩ := ih
    have : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by ring
    rw [show i + 1 + 2 = (i + 2) + 1 from rfl]
    by_cases hb : ((k ^ 2 ^^^ (k + 1) ^ 2) / 2 ^ (i + 2)) % 2 = (t / 2 ^ (i + 2)) % 2
    · exact ⟨k, by omega, by rw [mod_pow_succ, mod_pow_succ (x := t), hmod, hb]⟩
    · refine ⟨k + 2 ^ (i + 1), by omega, ?_⟩
      have e1 : (k + 2 ^ (i + 1)) ^ 2 = k ^ 2 + 2 ^ (i + 2) * (k + 2 ^ i) := by ring
      have e2 : (k + 2 ^ (i + 1) + 1) ^ 2 = (k + 1) ^ 2 + 2 ^ (i + 2) * (k + 1 + 2 ^ i) := by ring
      rw [mod_pow_succ, mod_pow_succ (x := t), ← hmod, xor_mod_two_pow,
        xor_mod_two_pow, xor_div_two_pow, xor_mod_two_eq, e1, e2,
        add_mul_mod_self_left, add_mul_mod_self_left,
        add_mul_div_left _ _ (by positivity), add_mul_div_left _ _ (by positivity),
        ← xor_mod_two_pow]
      rw [xor_div_two_pow, xor_mod_two_eq] at hb
      congr 2
      omega

theorem M (j k : ℕ) (hk : k < 2 ^ (j + 1)) : ∃ k', k' < 2 ^ (j + 1) ∧
    k' ^ 2 ^^^ (k' + 1) ^ 2 = (k ^ 2 ^^^ (k + 1) ^ 2) % 2 ^ (j + 2) := by
  by_cases h : k ^ 2 / 2 ^ (j + 2) = (k + 1) ^ 2 / 2 ^ (j + 2)
  · exact ⟨k, hk, by rw [xor_mod_two_pow]; exact X _ _ _ h⟩
  obtain ⟨c, hc⟩ : ∃ c, k + c + 1 = 2 ^ (j + 1) := ⟨2 ^ (j + 1) - 1 - k, by omega⟩
  refine ⟨c, by omega, ?_⟩
  have hM2 : 2 ^ (j + 2) = 2 * (k + c + 1) := by rw [hc]; ring
  have hSS : (k + c + 1) ^ 2 = 2 ^ (j + 2) * 2 ^ j := by rw [hc]; ring
  rw [xor_mod_two_pow, xor_comm]
  suffices (c + 1) ^ 2 / 2 ^ (j + 2) = c ^ 2 / 2 ^ (j + 2) ∧ (c + 1) ^ 2 % 2 ^ (j + 2) = k ^ 2 % 2 ^ (j + 2) ∧
    c ^ 2 % 2 ^ (j + 2) = (k + 1) ^ 2 % 2 ^ (j + 2) by rw [X _ _ _ this.1, this.2.1, this.2.2]
  generalize 2 ^ (j + 2) = M at *
  generalize 2 ^ j = P at *
  have hM : 0 < M := by omega
  have i1 : (c + 1) ^ 2 + M * k = k ^ 2 + M * P := by rw [← hSS, hM2]; ring
  have i2 : c ^ 2 + M * (k + 1) = (k + 1) ^ 2 + M * P := by rw [← hSS, hM2]; ring
  have m1 := congrArg (· % M) i1
  have m2 := congrArg (· % M) i2
  have d1 := congrArg (· / M) i1
  have d2 := congrArg (· / M) i2
  simp only [add_mul_mod_self_left, add_mul_div_left _ _ hM] at m1 m2 d1 d2
  have h1 : k ^ 2 / M ≤ (k + 1) ^ 2 / M := div_le_div_right (by nlinarith)
  have h2 : (k + 1) ^ 2 / M ≤ (k ^ 2 + M) / M := div_le_div_right (by nlinarith)
  rw [add_div_right _ hM] at h2
  exact ⟨by omega, m1, m2⟩

theorem main_all : ∀ n : ℕ, 2 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n ^ 2 ^^^ k ^ 2 = m ^ 2 := by
  intro n
  induction n using strong_induction_on with
  | _ n ih =>
    intro hn
    rcases mod_two_eq_zero_or_one n with h | h
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
      by_cases hq : 2 < q
      · obtain ⟨k, m, hk, hm, e⟩ := ih q (by omega) hq
        refine ⟨2 * k, 2 * m, by omega, by omega, ?_⟩
        have key (a : ℕ) : (2 * a) ^ 2 = a ^ 2 <<< 2 := by rw [shiftLeft_eq]; ring
        rw [key, key, key, ← shiftLeft_xor_distrib, e]
      · obtain rfl : q = 2 := by omega
        exact ⟨3, 5, by norm_num, by norm_num, by decide⟩
    · obtain ⟨k, hk, hmod⟩ := L (n ^ 2) (by rcases Nat.odd_iff.2 h with ⟨r, rfl⟩; ring_nf; omega) (n ^ 2)
      obtain ⟨k', -, hex⟩ := M (n ^ 2) k hk
      rw [hmod, mod_eq_of_lt (Nat.lt_two_pow_self.trans (pow_lt_pow_right (by norm_num) (by omega)))] at hex
      refine ⟨k', k' + 1, pos_of_ne_zero ?_, by omega, ?_⟩
      · rintro rfl
        simp at hex
        nlinarith
      · rw [← hex, xor_comm (k' ^ 2), xor_assoc, xor_self, xor_zero]

end B1XorSq

theorem OMA.solution : type_of% @OMA.S_oeis_a370574.main := B1XorSq.main_all
