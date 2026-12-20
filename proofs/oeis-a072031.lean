import OMAStatements.S_oeis_a072031
import Mathlib

namespace A072031
open OMA.S_oeis_a072031 Nat Finset

def S (n : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Icc 1 n).sigma (fun k => k.divisors ×ˢ (n - k).divisors)

def T (n : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  n.divisors.sigma (fun d => (Icc 1 d).sigma (fun k => (k * (d - k)).divisors))

def phi (n : ℕ) (s : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, Σ _ : ℕ, ℕ :=
  ⟨n / gcd (s.1 / s.2.1) s.2.2,
    ⟨s.1 / gcd (s.1 / s.2.1) s.2.2, s.2.1 * (s.2.2 / gcd (s.1 / s.2.1) s.2.2)⟩⟩

def psi (n : ℕ) (t : Σ _ : ℕ, Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ × ℕ :=
  ⟨n / t.1 * t.2.1, (gcd t.2.2 t.2.1, n / t.1 * (t.2.2 / gcd t.2.2 t.2.1))⟩

lemma mem_S (n k x y : ℕ) : (⟨k, (x, y)⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ S n ↔
    (1 ≤ k ∧ k ≤ n) ∧ (x ∣ k ∧ k ≠ 0) ∧ (y ∣ n - k ∧ n - k ≠ 0) := by
  simp only [S, mem_sigma, mem_product, mem_Icc, mem_divisors]

lemma mem_T (n d k z : ℕ) : (⟨d, ⟨k, z⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ T n ↔
    (d ∣ n ∧ n ≠ 0) ∧ (1 ≤ k ∧ k ≤ d) ∧ (z ∣ k * (d - k) ∧ k * (d - k) ≠ 0) := by
  simp only [T, mem_sigma, mem_Icc, mem_divisors]

lemma L1 (z A B : ℕ) (hA : 0 < A) (h : z ∣ A * B) : z / Nat.gcd z A ∣ B := by
  have hc : 0 < Nat.gcd z A := gcd_pos_of_pos_right z hA
  have hcop : Coprime (z / Nat.gcd z A) (A / Nat.gcd z A) := coprime_div_gcd_div_gcd hc
  apply hcop.dvd_of_dvd_mul_left
  have h1 : gcd z A * (z / gcd z A) = z := mul_div_cancel' (gcd_dvd_left z A)
  have h2 : gcd z A * (A / gcd z A) = A := mul_div_cancel' (gcd_dvd_right z A)
  apply dvd_of_mul_dvd_mul_left hc
  rw [h1, ← mul_assoc, h2]
  exact h

lemma fwd_core (n k x y g : ℕ) (hk : 1 ≤ k) (hkn : k < n) (hx : x ∣ k) (hy : y ∣ n - k)
    (hg1 : g ∣ k / x) (hg2 : g ∣ y) (hgpos : 0 < g) :
    g ∣ n ∧ 1 ≤ k / g ∧ k / g ≤ n / g ∧ x * (y / g) ∣ k / g * (n / g - k / g) ∧
      k / g * (n / g - k / g) ≠ 0 := by
  have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx hk
  obtain ⟨x', rfl⟩ := hx
  rw [Nat.mul_div_cancel_left x' hx0] at hg1
  obtain ⟨p, rfl⟩ := hg1
  obtain ⟨q, rfl⟩ := hg2
  obtain ⟨y', hy'⟩ := hy
  have hn : n = g * (x * p + q * y') := by
    have h1 : n = x * (g * p) + g * q * y' := by omega
    rw [h1]
    ring
  subst hn
  have e1 : x * (g * p) / g = x * p := by
    rw [show x * (g * p) = g * (x * p) by ring]
    exact mul_div_cancel_left _ hgpos
  have e2 : g * (x * p + q * y') / g = x * p + q * y' := mul_div_cancel_left _ hgpos
  have e3 : g * q / g = q := mul_div_cancel_left _ hgpos
  have e4 : x * p + q * y' - x * p = q * y' := by omega
  rw [e1, e2, e3, e4]
  have hp0 : 0 < p := pos_of_ne_zero (by rintro rfl; simp at hk)
  have hqy : 0 < q * y' := pos_of_ne_zero fun h => by
    rw [h] at hkn
    have h2 : g * (x * p + 0) = x * (g * p) := by ring
    omega
  refine ⟨Dvd.intro _ rfl, mul_pos hx0 hp0, le_add_right _ _, ⟨p * y', by ring⟩, ?_⟩
  exact mul_ne_zero (mul_pos hx0 hp0).ne' hqy.ne'

lemma bwd_core (d g k z : ℕ) (hg : 0 < g) (hk1 : 1 ≤ k) (hkd : k < d)
    (hz : z ∣ k * (d - k)) :
    (1 ≤ g * k ∧ g * k ≤ d * g) ∧ (Nat.gcd z k ∣ g * k ∧ g * k ≠ 0) ∧
      (g * (z / Nat.gcd z k) ∣ d * g - g * k ∧ d * g - g * k ≠ 0) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = k + e := ⟨d - k, by omega⟩
  have he : 0 < e := by omega
  rw [Nat.add_sub_cancel_left] at hz
  have h2 : (k + e) * g = g * k + g * e := by ring
  have h1 : (k + e) * g - g * k = g * e := by omega
  rw [h1]
  refine ⟨⟨mul_pos hg hk1, by omega⟩,
    ⟨Dvd.dvd.mul_left (gcd_dvd_right z k) g, (mul_pos hg hk1).ne'⟩,
    ⟨mul_dvd_mul_left g (L1 z k e hk1 hz), (mul_pos hg he).ne'⟩⟩

lemma left_core (n k x y g : ℕ) (hk : 1 ≤ k) (hkn : k < n) (hx : x ∣ k) (hy : y ∣ n - k)
    (hg1 : g ∣ k / x) (hg2 : g ∣ y) (hcop : Coprime (k / x / g) (y / g)) :
    n / (n / g) * (k / g) = k ∧ Nat.gcd (x * (y / g)) (k / g) = x ∧
      n / (n / g) * (x * (y / g) / Nat.gcd (x * (y / g)) (k / g)) = y := by
  have hx0 : 0 < x := pos_of_dvd_of_pos hx hk
  have hgk : g ∣ k := dvd_trans hg1 (div_dvd_of_dvd hx)
  have hgn : g ∣ n := by
    have h := dvd_add hgk (dvd_trans hg2 hy)
    rwa [Nat.add_sub_of_le hkn.le] at h
  have ha : n / (n / g) = g := Nat.div_div_self hgn (by omega)
  have hb : g * (k / g) = k := Nat.mul_div_cancel' hgk
  have hkg : k / g = x * (k / x / g) := by
    have h1 : x * (k / x) = k := mul_div_cancel' hx
    calc k / g = x * (k / x) / g := by rw [h1]
      _ = x * (k / x / g) := mul_div_assoc x hg1
  have hc : gcd (x * (y / g)) (k / g) = x := by
    rw [hkg, gcd_mul_left, Nat.Coprime.gcd_eq_one hcop.symm, mul_one]
  refine ⟨by rw [ha, hb], hc, ?_⟩
  rw [ha, hc, mul_div_cancel_left _ hx0, mul_div_cancel' hg2]

lemma right_core (n d k z : ℕ) (hd : d ∣ n) (hn : n ≠ 0) (hk1 : 1 ≤ k) :
    n / Nat.gcd (n / d * k / Nat.gcd z k) (n / d * (z / Nat.gcd z k)) = d ∧
    n / d * k / Nat.gcd (n / d * k / Nat.gcd z k) (n / d * (z / Nat.gcd z k)) = k ∧
    Nat.gcd z k * (n / d * (z / Nat.gcd z k) /
      Nat.gcd (n / d * k / Nat.gcd z k) (n / d * (z / Nat.gcd z k))) = z := by
  have hc : 0 < Nat.gcd z k := Nat.gcd_pos_of_pos_right z hk1
  have hcop : Coprime (z / Nat.gcd z k) (k / Nat.gcd z k) := coprime_div_gcd_div_gcd hc
  have hd0 : 0 < d := pos_of_dvd_of_pos hd (pos_of_ne_zero hn)
  have hG : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hd0
  have e1 : n / d * k / Nat.gcd z k = n / d * (k / Nat.gcd z k) :=
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right z k)
  have e2 : Nat.gcd (n / d * (k / Nat.gcd z k)) (n / d * (z / Nat.gcd z k)) = n / d := by
    rw [gcd_mul_left, Nat.Coprime.gcd_eq_one hcop.symm, mul_one]
  rw [e1, e2]
  refine ⟨div_div_self hd hn, mul_div_cancel_left k hG, ?_⟩
  rw [mul_div_cancel_left _ hG, mul_div_cancel' (gcd_dvd_left z k)]

lemma phi_mem (n : ℕ) : ∀ s ∈ S n, phi n s ∈ T n := by
  rintro ⟨k, x, y⟩ hs
  rw [mem_S] at hs
  obtain ⟨⟨hk1, hkn⟩, ⟨hxk, _⟩, ⟨hy, hnk⟩⟩ := hs
  have hy0 : 0 < y := pos_of_dvd_of_pos hy (pos_of_ne_zero hnk)
  have hgpos : 0 < Nat.gcd (k / x) y := gcd_pos_of_pos_right _ hy0
  obtain ⟨h1, h3, h4, h5, h6⟩ := fwd_core n k x y (Nat.gcd (k / x) y) hk1 (by omega) hxk hy
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hgpos
  show (⟨n / Nat.gcd (k / x) y, ⟨k / Nat.gcd (k / x) y, x * (y / Nat.gcd (k / x) y)⟩⟩ :
    Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ T n
  rw [mem_T]
  exact ⟨⟨div_dvd_of_dvd h1, by omega⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩

lemma psi_mem (n : ℕ) : ∀ t ∈ T n, psi n t ∈ S n := by
  rintro ⟨d, k, z⟩ ht
  rw [mem_T] at ht
  obtain ⟨⟨hdn, hn0⟩, ⟨hk1, hkd⟩, ⟨hz, hne⟩⟩ := ht
  have hkd' : k < d := by by_contra; simp [show d - k = 0 by omega] at hne
  obtain ⟨G, rfl⟩ := hdn
  have hd0 : 0 < d := by omega
  have hGpos : 0 < G := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
  have hG : d * G / d = G := Nat.mul_div_cancel_left G hd0
  show (⟨d * G / d * k, (Nat.gcd z k, d * G / d * (z / Nat.gcd z k))⟩ : Σ _ : ℕ, ℕ × ℕ) ∈
    S (d * G)
  rw [hG, mem_S]
  exact bwd_core d G k z hGpos hk1 hkd' hz

lemma left_inv (n : ℕ) : ∀ s ∈ S n, psi n (phi n s) = s := by
  rintro ⟨k, x, y⟩ hs
  rw [mem_S] at hs
  obtain ⟨⟨hk1, hkn⟩, ⟨hxk, _⟩, ⟨hy, hnk⟩⟩ := hs
  have hy0 : 0 < y := pos_of_dvd_of_pos hy (pos_of_ne_zero hnk)
  have hgpos : 0 < Nat.gcd (k / x) y := gcd_pos_of_pos_right _ hy0
  obtain ⟨h1, h2, h3⟩ := left_core n k x y (Nat.gcd (k / x) y) hk1 (by omega) hxk hy
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (Nat.coprime_div_gcd_div_gcd hgpos)
  exact Sigma.ext h1 (heq_of_eq (Prod.ext h2 h3))

lemma right_inv (n : ℕ) : ∀ t ∈ T n, phi n (psi n t) = t := by
  rintro ⟨d, k, z⟩ ht
  rw [mem_T] at ht
  obtain ⟨⟨hdn, hn0⟩, ⟨hk1, _⟩, _⟩ := ht
  obtain ⟨r1, r2, r3⟩ := right_core n d k z hdn hn0 hk1
  exact Sigma.ext r1 (heq_of_eq (Sigma.ext r2 (heq_of_eq r3)))

end A072031

theorem OMA.solution : type_of% @OMA.S_oeis_a072031.main := by
  intro n _
  convert Finset.card_nbij' (A072031.phi n) (A072031.psi n) (fun a => A072031.phi_mem n a)
    (fun a => A072031.psi_mem n a) (A072031.left_inv n) (A072031.right_inv n) using 1 <;>
  simp [A072031.S, A072031.T, OMA.S_oeis_a072031.tau, Finset.card_sigma]
