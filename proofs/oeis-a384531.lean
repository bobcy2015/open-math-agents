import OMAStatements.S_oeis_a384531
import Mathlib
open Finset Nat Set
open OMA.S_oeis_a384531

def a384531_G (n j : ℕ) : ℕ := gcd j n * gcd (j+1) n
def a384531_F (n : ℕ) : ℕ := ∑ j ∈ range n, a384531_G n j

theorem a384531_G_mod (n j : ℕ) : a384531_G n (j % n) = a384531_G n j := by
  unfold a384531_G
  have h1 : j % n ≡ j [MOD n] := mod_modEq j n
  have h2 : j % n + 1 ≡ j + 1 [MOD n] := Nat.ModEq.add_right 1 h1
  rw [Nat.ModEq.gcd_eq h1, Nat.ModEq.gcd_eq h2]

theorem a384531_G_mul (m k j : ℕ) (h : Coprime m k) :
    a384531_G (m*k) j = a384531_G m j * a384531_G k j := by
  unfold a384531_G
  rw [Nat.Coprime.gcd_mul _ h, Nat.Coprime.gcd_mul _ h]; ring

theorem a384531_F_mul (m k : ℕ) (h : Coprime m k) :
    a384531_F (m*k) = a384531_F m * a384531_F k := by
  unfold a384531_F
  rw [sum_mul_sum, ← sum_product']
  have hinj : InjOn (fun j => (j % m, j % k)) (range (m*k) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_range, mem_Iio, Prod.mk.injEq] at hx hy hxy
    have : x ≡ y [MOD m*k] := (modEq_and_modEq_iff_modEq_mul h).1 ⟨hxy.1, hxy.2⟩
    rwa [ModEq, mod_eq_of_lt hx, mod_eq_of_lt hy] at this
  have himg : (range (m*k)).image (fun j => (j % m, j % k)) =
      range m ×ˢ range k := by
    apply eq_of_subset_of_card_le
    · intro p hp
      simp only [mem_image, mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      simp only [mem_product, mem_range]
      have hm : 0 < m := pos_of_ne_zero (by rintro rfl; simp at hj)
      have hk : 0 < k := pos_of_ne_zero (by rintro rfl; simp at hj)
      exact ⟨mod_lt _ hm, mod_lt _ hk⟩
    · rw [card_image_of_injOn hinj, card_product, card_range,
        card_range, card_range]
  rw [← himg, sum_image hinj]
  apply sum_congr rfl
  intro j _
  simp only
  rw [a384531_G_mod, a384531_G_mod, a384531_G_mul _ _ _ h]

theorem a384531_shift (n : ℕ) (g : ℕ → ℕ) (hg : g n = g 0) :
    ∑ i ∈ range n, g (i+1) = ∑ i ∈ range n, g i := by
  have := sum_range_succ g n
  rw [sum_range_succ'] at this
  omega

theorem a384531_pillai (n : ℕ) (hn : n ≠ 0) :
    ∑ i ∈ range n, gcd n i = ∑ k ∈ n.divisors, totient k * (n / k) := by
  rw [← sum_fiberwise_of_maps_to (g := fun i => gcd n i) (t := n.divisors)]
  · rw [← sum_div_divisors n]
    apply sum_congr rfl
    intro d hd
    have hdn : d ∣ n := dvd_of_mem_divisors hd
    rw [sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), sum_const,
      ← totient_div_of_dvd (div_dvd_of_dvd hdn), div_div_self hdn hn, smul_eq_mul,
      mul_comm]
  · intro i _
    simp [mem_divisors, gcd_dvd_left, hn]

theorem a384531_pillai_pp (p e : ℕ) (hp : p.Prime) :
    ∑ j ∈ range (p^e), gcd j (p^e) = p^e + e * (p^(e-1) * (p-1)) := by
  have hpe : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [sum_congr rfl (fun j _ => gcd_comm j (p^e)), a384531_pillai _ hpe,
    divisors_prime_pow hp, sum_map, sum_range_succ']
  simp only [Function.Embedding.coeFn_mk, pow_zero, totient_one, div_one, one_mul]
  rw [add_comm]; congr 1
  rw [sum_congr rfl (g := fun _ => p^(e-1)*(p-1)), sum_const, card_range,
    smul_eq_mul]
  intro i hi
  rw [mem_range] at hi
  rw [totient_prime_pow_succ hp, pow_div (by omega) hp.pos]
  calc p ^ i * (p - 1) * p ^ (e - (i + 1)) = p ^ (i + (e - (i+1))) * (p - 1) := by ring
    _ = p ^ (e - 1) * (p - 1) := by congr 2; omega

theorem a384531_G_pp (p e j : ℕ) (hp : p.Prime) :
    a384531_G (p^e) j + 1 = gcd j (p^e) + gcd (j+1) (p^e) := by
  unfold a384531_G
  by_cases hj : p ∣ j
  · have : ¬ p ∣ j+1 := fun h => hp.one_lt.ne' (Nat.dvd_one.mp ((dvd_add_right hj).1 h))
    have hc : gcd (j+1) (p^e) = 1 :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 this).symm
    rw [hc]; ring
  · have hc : gcd j (p^e) = 1 :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hj).symm
    rw [hc]; ring

theorem a384531_F_pp (p e : ℕ) (hp : p.Prime) :
    a384531_F (p^e) + p^e = 2 * (p^e + e * (p^(e-1) * (p-1))) := by
  have h1 : ∑ j ∈ range (p^e), (a384531_G (p^e) j + 1) = a384531_F (p^e) + p^e := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]; rfl
  have h2 := sum_congr rfl (fun j (_ : j ∈ range (p^e)) => a384531_G_pp p e j hp)
  have hs := a384531_shift (p^e) (fun j => gcd j (p^e)) (by simp)
  rw [h1, sum_add_distrib, hs, a384531_pillai_pp p e hp] at h2
  rw [h2]; ring

theorem a384531_F_pp' (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    a384531_F (p^k) = ((2*k+1)*p - 2*k) * p^(k-1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
  have h := a384531_F_pp p (k+1) hp
  simp only [add_sub_cancel] at h ⊢
  have hp2 := hp.two_le
  have hle : 2*(k+1) ≤ (2*(k+1)+1)*p := by nlinarith
  have hp1 : 1 ≤ p := hp.one_lt.le
  zify [hle, hp1] at h ⊢
  rw [pow_succ] at h ⊢
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a384531.main := by
  intro n hn
  have hR : ∑ i ∈ range n, (i+1).gcd n * (i+2).gcd n = a384531_F n :=
    a384531_shift n (a384531_G n) (by rw [← a384531_G_mod n n, mod_self])
  have hF1 : a384531_F 1 = 1 := by decide
  rw [hR, multiplicative_factorization a384531_F a384531_F_mul hF1 hn.ne']
  unfold a
  rw [Finsupp.prod, support_factorization]
  apply prod_congr rfl
  intro p hp
  have hpp := prime_of_mem_primeFactors hp
  have hk : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpp hn.ne' (dvd_of_mem_primeFactors hp)
  rw [a384531_F_pp' p _ hpp hk]
