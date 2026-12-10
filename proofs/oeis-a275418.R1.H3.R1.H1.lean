import OMAReductions.R_oeis_a275418_R1_H3_R1



namespace A275418

def c (m : ℕ) : ℕ := (m.divisors.filter Odd).card

lemma odd_divisor_pow_two_eq_one {k d : ℕ} (hd : Odd d) (hdiv : d ∣ 2 ^ k) : d = 1 := by
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hjzero : j = 0 := by
    by_contra hne
    exact hd.not_two_dvd_nat ((even_two.pow_of_ne_zero hne).two_dvd)
  simp [hjzero]

lemma c_pow_two_mul_odd (k y : ℕ) (hy : Odd y) : c (2 ^ k * y) = c y := by
  have hy0 : y ≠ 0 := hy.pos.ne'
  have hpow0 : 2 ^ k ≠ 0 := by positivity
  unfold c
  rw [Nat.divisors_mul]
  apply congrArg Finset.card
  ext d
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_mul]
  simp only [Nat.mem_divisors]
  constructor
  · rintro ⟨⟨a, ⟨ha, _⟩, b, ⟨hb, _⟩, rfl⟩, hd⟩
    have hbodd : Odd b := hy.of_dvd_nat hb
    have haodd : Odd a := Nat.Odd.of_mul_left hd
    have ha1 : a = 1 := odd_divisor_pow_two_eq_one haodd ha
    subst a
    simp only [one_mul]
    exact ⟨⟨hb, hy0⟩, by simpa using hd⟩
  · rintro ⟨⟨hd, _⟩, hodd⟩
    exact ⟨⟨1, ⟨one_dvd _, hpow0⟩, d, ⟨hd, hy0⟩, one_mul d⟩, hodd⟩

lemma c_odd (y : ℕ) (hy : Odd y) : c y = y.divisors.card := by
  unfold c
  rw [Finset.filter_true_of_mem]
  intro d hd
  exact hy.of_dvd_nat (Nat.mem_divisors.mp hd).1

lemma c_eq_prod (y : ℕ) (hy : Odd y) (hy0 : y ≠ 0) :
    c y = y.primeFactors.prod (y.factorization · + 1) := by
  rw [c_odd y hy, Nat.card_divisors hy0]

lemma c_prime_odd_eq_prime_pow {y q : ℕ} (hy : Odd y) (hy0 : y ≠ 0)
    (hq : q.Prime) (hc : c y = q) :
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ y = p ^ k ∧ k + 1 = q := by
  let f : ℕ → ℕ := fun p => y.factorization p + 1
  have hprod : y.primeFactors.prod f = q := by
    rw [← c_eq_prod y hy hy0]
    exact hc
  have hpos : ∀ p ∈ y.primeFactors, 0 < f p := by
    intro p hp
    dsimp [f]
    omega
  have hone : ∀ p ∈ y.primeFactors, 1 ≤ f p := by
    intro p hp
    exact hpos p hp
  have hne : y.primeFactors.Nonempty := by
    by_contra hempty
    have hnil : y.primeFactors = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [hnil, Finset.prod_empty] at hprod
    exact hq.ne_one hprod.symm
  obtain ⟨p0, hp0⟩ := hne
  have hle : f p0 ≤ q := by
    rw [← hprod]
    exact Finset.single_le_prod' hone hp0
  have hdvd : f p0 ∣ q := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem f hp0
  have hf0 : y.factorization p0 ≠ 0 := by
    have hp0mem : p0 ∈ y.factorization.support := by
      simpa only [Nat.support_factorization] using hp0
    exact Finsupp.mem_support_iff.mp hp0mem
  have hf1 : f p0 ≠ 1 := by
    dsimp [f]
    omega
  have hfactor : f p0 = q := (hq.eq_one_or_self_of_dvd (f p0) hdvd).resolve_left hf1
  have herase : (∏ p ∈ y.primeFactors.erase p0, f p) = 1 := by
    apply Nat.mul_right_cancel hq.pos
    calc
      (∏ p ∈ y.primeFactors.erase p0, f p) * q =
          (∏ p ∈ y.primeFactors.erase p0, f p) * f p0 := by rw [hfactor]
      _ = y.primeFactors.prod f := Finset.prod_erase_mul _ _ hp0
      _ = q := hprod
      _ = 1 * q := by simp
  have hsingle : y.primeFactors = {p0} := by
    ext p
    constructor
    · intro hp
      by_cases hpeq : p = p0
      · simpa [hpeq] using hp0
      · have hperase : p ∈ y.primeFactors.erase p0 := Finset.mem_erase.mpr ⟨hpeq, hp⟩
        have hfone : f p = 1 := (Finset.prod_eq_one_iff.mp herase) p hperase
        have hzero : y.factorization p = 0 := by
          dsimp [f] at hfone
          omega
        have hpsupp : p ∈ y.factorization.support := by
          simpa only [Nat.support_factorization] using hp
        exact False.elim (Finsupp.mem_support_iff.mp hpsupp hzero)
    · intro hp
      have : p = p0 := Finset.mem_singleton.mp hp
      simpa [this] using hp0
  have hself : y = ∏ p ∈ y.primeFactors, p ^ y.factorization p := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact (Nat.prod_factorization_pow_eq_self hy0).symm
  rw [hsingle, Finset.prod_singleton] at hself
  have hp0prime : p0.Prime := Nat.prime_of_mem_primeFactors hp0
  have hp0odd : Odd p0 := by
    apply Nat.coprime_two_right.mp
    exact (hy.of_dvd_nat (Nat.mem_primeFactors.mp hp0).2.1).coprime_two_right
  refine ⟨p0, y.factorization p0, hp0prime, hp0odd, ?_, hself, ?_⟩
  · exact Nat.Prime.factorization_pos_of_dvd hp0prime hy0 (Nat.mem_primeFactors.mp hp0).2.1
  · exact hfactor

lemma consecutive_eq_pow_two_mul_prime_pow {u A r x : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hx : 0 < x)
    (heq : u * (u + 1) = 2 ^ A * (r ^ x) ^ 2) :
    (u = (r ^ x) ^ 2 ∧ u + 1 = 2 ^ A) ∨
      (u = 2 ^ A ∧ u + 1 = (r ^ x) ^ 2) := by
  let R := r ^ x
  have hRpp : IsPrimePow R := ⟨r, x, Nat.prime_iff.mp hr, hx, rfl⟩
  have hR2pp : IsPrimePow (R ^ 2) := hRpp.pow (by decide)
  have hR2pos : 0 < R ^ 2 := hR2pp.pos
  have hRodd : Odd R := (Nat.Prime.odd_of_ne_two hr hr2).pow
  have hR2dvd : R ^ 2 ∣ u * (u + 1) := by
    rw [heq]
    exact Nat.dvd_mul_left (R ^ 2) (2 ^ A)
  have hcop : Nat.Coprime u (u + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)
  rcases (hcop.isPrimePow_dvd_mul hR2pp).mp hR2dvd with hdivu | hdivu1
  · obtain ⟨B, hB⟩ := hdivu
    have hcancel : B * (R ^ 2 * B + 1) = 2 ^ A := by
      apply Nat.mul_right_cancel hR2pos
      calc
        B * (R ^ 2 * B + 1) * R ^ 2 = (R ^ 2 * B) * (R ^ 2 * B + 1) := by ring
        _ = u * (u + 1) := by rw [← hB]
        _ = 2 ^ A * R ^ 2 := heq
    have hBpos : 0 < B := by
      by_contra h
      have hB0 : B = 0 := by omega
      subst B
      simp at hcancel
      have : 0 < 2 ^ A := Nat.pow_pos (by decide)
      omega
    have hBodd : Odd B := by
      by_contra hnotodd
      have hBeven : Even B := Nat.not_odd_iff_even.mp hnotodd
      have hU1odd : Odd (R ^ 2 * B + 1) := (hBeven.mul_left (R ^ 2)).add_one
      have hU1dvd : R ^ 2 * B + 1 ∣ 2 ^ A := by
        have h : R ^ 2 * B + 1 ∣ B * (R ^ 2 * B + 1) := Nat.dvd_mul_left _ B
        rwa [hcancel] at h
      have hU1eq : R ^ 2 * B + 1 = 1 := odd_divisor_pow_two_eq_one hU1odd hU1dvd
      have hpos : 0 < R ^ 2 * B := Nat.mul_pos hR2pos hBpos
      omega
    have hBdvd : B ∣ 2 ^ A := by
      have h : B ∣ B * (R ^ 2 * B + 1) := Nat.dvd_mul_right B _
      rwa [hcancel] at h
    have hB1 : B = 1 := odd_divisor_pow_two_eq_one hBodd hBdvd
    subst B
    left
    constructor
    · simpa using hB
    · simpa [hB] using hcancel
  · obtain ⟨B, hB⟩ := hdivu1
    have hcancel : u * B = 2 ^ A := by
      apply Nat.mul_right_cancel hR2pos
      calc
        u * B * R ^ 2 = u * (u + 1) := by rw [hB]; ring
        _ = 2 ^ A * R ^ 2 := heq
    have hBpos : 0 < B := by
      by_contra h
      have hB0 : B = 0 := by omega
      subst B
      simp at hB
    have hBodd : Odd B := by
      by_contra hnotodd
      have hBeven : Even B := Nat.not_odd_iff_even.mp hnotodd
      have hU1even : Even (u + 1) := by
        rw [hB]
        exact hBeven.mul_left (R ^ 2)
      have huodd : Odd u := by
        by_contra hnotodd
        have hU1odd : Odd (u + 1) := Nat.odd_add_one.mpr hnotodd
        exact (Nat.not_odd_iff_even.mpr hU1even) hU1odd
      have hudvd : u ∣ 2 ^ A := by
        have h : u ∣ u * B := Nat.dvd_mul_right u B
        rwa [hcancel] at h
      have hu1 : u = 1 := odd_divisor_pow_two_eq_one huodd hudvd
      have hle : R ^ 2 ≤ R ^ 2 * B := Nat.le_mul_of_pos_right _ hBpos
      have hR2lt : 1 < R ^ 2 := hR2pp.one_lt
      have hR2ne2 : R ^ 2 ≠ 2 := by
        intro htwo
        have hmod := Nat.odd_iff.mp (hRodd.pow (n := 2))
        rw [htwo] at hmod
        norm_num at hmod
      omega
    have hBdvd : B ∣ 2 ^ A := by
      have h : B ∣ u * B := Nat.dvd_mul_left B u
      rwa [hcancel] at h
    have hB1 : B = 1 := odd_divisor_pow_two_eq_one hBodd hBdvd
    subst B
    right
    constructor
    · simpa using hcancel
    · simpa using hB

lemma odd_square_add_one_ne_pow_two {R A : ℕ} (hR : Odd R) (hR1 : 1 < R) :
    R ^ 2 + 1 ≠ 2 ^ A := by
  intro heq
  rcases hR with ⟨U, hU⟩
  subst R
  have hA2 : 2 ≤ A := by
    by_contra h
    have hA : A = 0 ∨ A = 1 := by omega
    rcases hA with rfl | rfl <;> norm_num at heq <;> nlinarith
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hA2
  rw [pow_add] at heq
  norm_num at heq
  have hdecomp : (2 * U + 1) ^ 2 + 1 = 4 * (U * U + U) + 2 := by ring
  omega

lemma odd_square_sub_one_eq_pow_two {R A : ℕ} (hR : Odd R) (hR1 : 1 < R)
    (heq : R ^ 2 = 2 ^ A + 1) : R = 3 ∧ A = 3 := by
  rcases hR with ⟨U, hU⟩
  subst R
  have hUpos : 0 < U := by omega
  have hpow : 2 ^ A = 4 * (U * (U + 1)) := by
    nlinarith [heq]
  have h4 : 4 ∣ 2 ^ A := ⟨U * (U + 1), hpow⟩
  have hA2 : 2 ≤ A := by
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h4
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hA2
  rw [pow_add] at hpow
  norm_num at hpow
  have hUB : U * (U + 1) = 2 ^ B := by nlinarith [hpow]
  have hpar : Odd U ∨ Odd (U + 1) := by
    by_cases hUodd : Odd U
    · exact Or.inl hUodd
    · exact Or.inr (Nat.odd_add_one.mpr hUodd)
  rcases hpar with hUodd | hU1odd
  · have hudvd : U ∣ 2 ^ B := by
      have h : U ∣ U * (U + 1) := Nat.dvd_mul_right _ _
      rwa [hUB] at h
    have hU1 : U = 1 := odd_divisor_pow_two_eq_one hUodd hudvd
    have hR3 : 2 * U + 1 = 3 := by omega
    have hA3 : 2 + B = 3 := by
      have hpoweq : 2 ^ (2 + B) = 2 ^ 3 := by
        norm_num [hR3] at heq
        omega
      exact Nat.pow_right_injective (by decide) hpoweq
    exact ⟨hR3, hA3⟩
  · have hU1dvd : U + 1 ∣ 2 ^ B := by
      have h : U + 1 ∣ U * (U + 1) := Nat.dvd_mul_left _ _
      rwa [hUB] at h
    have hU1eq : U + 1 = 1 := odd_divisor_pow_two_eq_one hU1odd hU1dvd
    omega

lemma odd_square_add_one_eq_two_mul_odd {R : ℕ} (hR : Odd R) :
    ∃ W : ℕ, Odd W ∧ R ^ 2 + 1 = 2 * W := by
  rcases hR with ⟨U, hU⟩
  subst R
  refine ⟨2 * U * (U + 1) + 1, ?_, ?_⟩
  · simp [Nat.odd_iff, Nat.add_mod, Nat.mul_mod]
  · ring

lemma pow_mul_odd_sq_eq_four_mul_odd {b S W : ℕ} (hS : Odd S) (hW : Odd W)
    (heq : 2 ^ b * S ^ 2 = 4 * W) : b = 2 := by
  have hbpos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    subst b
    simp only [pow_zero, one_mul] at heq
    have hS2odd : Odd (S ^ 2) := hS.pow
    have hSeven : Even (S ^ 2) := by
      rw [heq]
      have h : Even (2 * (2 * W)) := even_two.mul_right (2 * W)
      convert h using 1 <;> ring
    exact (Nat.not_even_iff_odd.mpr hS2odd) hSeven
  have hb2 : 2 ≤ b := by
    have h4 : 4 ∣ 2 ^ b * S ^ 2 := by rw [heq]; exact dvd_mul_right 4 W
    have hcop : Nat.Coprime 4 (S ^ 2) :=
      (Nat.Coprime.pow_left 2 (hS.coprime_two_right.pow_right 2)).symm
    have hpow : 2 ^ 2 ∣ 2 ^ b := by
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop.dvd_mul_right.mp h4
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow
  have hb3 : ¬ 3 ≤ b := by
    intro hthree
    have h8 : 2 ^ 3 ∣ 2 ^ b := Nat.pow_dvd_pow 2 hthree
    have h8mul : 2 ^ 3 ∣ 2 ^ b * S ^ 2 := dvd_mul_of_dvd_left h8 _
    rw [heq] at h8mul
    have h2W : 2 ∣ W := by
      apply Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < (4 : ℕ))
      simpa [show (8 : ℕ) = 4 * 2 by norm_num] using h8mul
    exact hW.not_two_dvd_nat h2W
  omega

end A275418



namespace A275418

lemma c_one : c 1 = 1 := by decide

set_option maxHeartbeats 4000000 in
lemma odd_prime_count_unique {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2)
    (hcm : c (p - 1) = q) (hcp : c (p + 1) = q) : p = 577 := by
  have hp2 : p ≠ 2 := by
    intro hpeq
    subst p
    norm_num [c_one] at hcm
    exact hq.ne_one hcm.symm
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hm0 : p - 1 ≠ 0 := by have := hp.one_lt; omega
  have hp0 : p + 1 ≠ 0 := by omega
  obtain ⟨a, u, hu, hequ⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  obtain ⟨b, v, hv, heqv⟩ := Nat.exists_eq_two_pow_mul_odd hp0
  have hcu : c u = q := by
    calc
      c u = c (2 ^ a * u) := (c_pow_two_mul_odd a u hu).symm
      _ = q := by rw [← hequ]; exact hcm
  have hcv : c v = q := by
    calc
      c v = c (2 ^ b * v) := (c_pow_two_mul_odd b v hv).symm
      _ = q := by rw [← heqv]; exact hcp
  have hu0 : u ≠ 0 := hu.pos.ne'
  have hv0 : v ≠ 0 := hv.pos.ne'
  obtain ⟨r, k, hr, hrodd, hkpos, hupow, hkq⟩ := c_prime_odd_eq_prime_pow hu hu0 hq hcu
  obtain ⟨s, l, hs, hsodd, hlpos, hvpow, hlq⟩ := c_prime_odd_eq_prime_pow hv hv0 hq hcv
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hkodd : Odd (k + 1) := by rw [hkq]; exact hqodd
  have hlodd : Odd (l + 1) := by rw [hlq]; exact hqodd
  have hkeven : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hkodd)
  have hleven : Even l := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hlodd)
  obtain ⟨x, hx⟩ := hkeven
  obtain ⟨y, hy⟩ := hleven
  have hkx : k = 2 * x := by omega
  have hly : l = 2 * y := by omega
  have hxpos : 0 < x := by omega
  have hypos : 0 < y := by omega
  let R := r ^ x
  let S := s ^ y
  have hRodd : Odd R := hrodd.pow
  have hSodd : Odd S := hsodd.pow
  have hR1 : 1 < R := Nat.one_lt_pow hxpos.ne' hr.one_lt
  have hS1 : 1 < S := Nat.one_lt_pow hypos.ne' hs.one_lt
  have huR : u = R ^ 2 := by
    rw [hupow, hkx, mul_comm 2 x, pow_mul]
  have hvS : v = S ^ 2 := by
    rw [hvpow, hly, mul_comm 2 y, pow_mul]
  have humeq : p - 1 = 2 ^ a * R ^ 2 := by simpa [huR] using hequ
  have hvmeq : p + 1 = 2 ^ b * S ^ 2 := by simpa [hvS] using heqv
  have hevenm : Even (p - 1) := Nat.Odd.sub_odd hpodd odd_one
  have hevenp : Even (p + 1) := hpodd.add_one
  have hapos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero, one_mul] at humeq
    rw [humeq] at hevenm
    exact (Nat.not_even_iff_odd.mpr (hRodd.pow (n := 2))) hevenm
  have hbpos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    rw [hb0, pow_zero, one_mul] at hvmeq
    rw [hvmeq] at hevenp
    exact (Nat.not_even_iff_odd.mpr (hSodd.pow (n := 2))) hevenp
  have hsum : 2 ^ b * S ^ 2 = 2 ^ a * R ^ 2 + 2 := by omega
  have hab : a = 1 ∨ b = 1 := by
    by_contra h
    have hane : a ≠ 1 := fun h1 => h (Or.inl h1)
    have hbne : b ≠ 1 := fun h1 => h (Or.inr h1)
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    have h4a : 4 ∣ 2 ^ a * R ^ 2 := by
      have hpow : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha2
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact dvd_mul_of_dvd_left hpow _
    have h4b : 4 ∣ 2 ^ b * S ^ 2 := by
      have hpow : 2 ^ 2 ∣ 2 ^ b := Nat.pow_dvd_pow 2 hb2
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact dvd_mul_of_dvd_left hpow _
    have hdiff : 4 ∣ 2 ^ b * S ^ 2 - 2 ^ a * R ^ 2 := Nat.dvd_sub h4b h4a
    have hdiffeq : 2 ^ b * S ^ 2 - 2 ^ a * R ^ 2 = 2 := by omega
    rw [hdiffeq] at hdiff
    norm_num at hdiff
  have hb1 : b = 1 := by
    rcases hab with ha1 | hb1
    · exfalso
      obtain ⟨W, hWodd, hWeq⟩ := odd_square_add_one_eq_two_mul_odd hRodd
      have hfour : 2 ^ b * S ^ 2 = 4 * W := by
        have hsum' : 2 ^ b * S ^ 2 = 2 * (R ^ 2 + 1) := by
          rw [ha1, pow_one] at hsum
          nlinarith [hsum]
        rw [hsum', hWeq]
        ring
      have hb2 : b = 2 := pow_mul_odd_sq_eq_four_mul_odd hSodd hWodd hfour
      have hpell : R ^ 2 + 1 = 2 * S ^ 2 := by
        rw [hb2] at hfour
        norm_num at hfour
        nlinarith [hfour, hWeq]
      have hpEq : p = 2 * R ^ 2 + 1 := by
        rw [ha1, pow_one] at humeq
        omega
      have hpmod : p % 3 = 0 := by
        have hRcases : R % 3 = 0 ∨ R % 3 = 1 ∨ R % 3 = 2 := by omega
        have hScases : S % 3 = 0 ∨ S % 3 = 1 ∨ S % 3 = 2 := by omega
        have hpellmod : (R ^ 2 + 1) % 3 = (2 * S ^ 2) % 3 := congrArg (· % 3) hpell
        have hRnonzero : R % 3 ≠ 0 := by
          intro hRzero
          rcases hScases with hSzero | hSone | hStwo
          · norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hRzero, hSzero] at hpellmod
          · norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hRzero, hSone] at hpellmod
          · norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hRzero, hStwo] at hpellmod
        rw [hpEq]
        rcases hRcases with hRzero | hRone | hRtwo
        · exact False.elim (hRnonzero hRzero)
        · simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hRone]
        · simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hRtwo]
      have hpdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero hpmod
      have hp3 : p = 3 := by
        rcases hp.eq_one_or_self_of_dvd 3 hpdiv with h | h
        · have hpone : p = 1 := by omega
          exact False.elim (hp.ne_one hpone)
        · exact h.symm
      have hR2 : 4 ≤ R ^ 2 := by nlinarith [hR1]
      nlinarith [hpEq, hp3, hR2]
    · exact hb1
  have hSa : 3 ≤ a := by
    obtain ⟨U, hSU⟩ := hSodd
    have hSaEq : 2 ^ a * R ^ 2 = 8 * (U * (U + 1)) := by
      rw [hb1, pow_one, hSU] at hsum
      nlinarith [hsum]
    have h8div : 8 ∣ 2 ^ a * R ^ 2 := ⟨U * (U + 1), hSaEq⟩
    have hcop : Nat.Coprime 8 (R ^ 2) :=
      (Nat.Coprime.pow_left 2 (hRodd.coprime_two_right.pow_right 3)).symm
    have hpow : 2 ^ 3 ∣ 2 ^ a := by
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using hcop.dvd_mul_right.mp h8div
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow
  obtain ⟨A, haA⟩ := Nat.exists_eq_add_of_le hSa
  obtain ⟨U, hSU⟩ := hSodd
  have hUA : U * (U + 1) = 2 ^ A * R ^ 2 := by
    rw [hb1, pow_one, hSU, haA, pow_add] at hsum
    norm_num at hsum
    nlinarith [hsum]
  rcases consecutive_eq_pow_two_mul_prime_pow hr (by
      intro hr2
      subst r
      exact hrodd.not_two_dvd_nat (by decide)) hxpos hUA with hcase | hcase
  · have hbad : R ^ 2 + 1 = 2 ^ A := by rw [← hcase.1]; exact hcase.2
    exact False.elim (odd_square_add_one_ne_pow_two hRodd hR1 hbad)
  · obtain ⟨hR3, hA3⟩ := odd_square_sub_one_eq_pow_two hRodd hR1 (by rw [← hcase.2, hcase.1])
    have hU8 : U = 8 := by simp [hcase.1, hA3]
    have hS17 : S = 17 := by rw [hSU, hU8]; norm_num
    rw [hb1, pow_one, hS17] at hvmeq
    norm_num at hvmeq
    omega

end A275418

theorem OMA.solution : OMA.R_oeis_a275418_R1_H3_R1.H1 := by
  apply Set.Finite.subset (Set.finite_singleton 577)
  intro p hp
  rcases hp with ⟨hp, hleft, hright, hne2⟩
  exact A275418.odd_prime_count_unique hp hright hne2 rfl hleft.symm
