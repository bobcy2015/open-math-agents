import OMAStatements.S_oeis_a361713

open Nat Finset

-- Problem: A361713: a(n) = Sum_{k = 0..n-1} binomial(n,k)^2 * binomial(n+k-1,k)^2.
-- Upstream: formal-conjectures statements/oeis-a361713.lean:0 (declaration OMA.S_oeis_a361713.main)
-- Credit: @Dolcruz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.A361713

lemma choose_p_div_mod (p m : ℕ) (hp : p.Prime) (hm : m + 1 < p) :
    p ∣ p.choose (m + 1) ∧
    (((m + 1 : ℕ) : ZMod p) ^ 2 * ((p.choose (m + 1) / p : ℕ) : ZMod p) ^ 2 = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdesc : (m + 1).factorial * p.choose (m + 1) = p * ∏ i ∈ range m, (p - 1 - i) := by
    rw [← descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range,
      prod_range_succ']
    grind
  have hndvd : ¬ p ∣ (m + 1).factorial := by grind [hp.dvd_factorial]
  have hdvd : p ∣ p.choose (m + 1) := by
    have h1 : p ∣ (m + 1).factorial * p.choose (m + 1) := ⟨∏ i ∈ range m, (p - 1 - i), hdesc⟩
    exact (hp.dvd_mul.mp h1).resolve_left hndvd
  refine ⟨hdvd, ?_⟩
  set u : ℕ := p.choose (m + 1) / p
  have hu : p * u = p.choose (m + 1) := mul_div_cancel' hdvd
  have hmul : (m + 1) * m.factorial * u = ∏ i ∈ range m, (p - 1 - i) := by
    have h1 : p * ((m + 1) * m.factorial * u) = p * ∏ i ∈ range m, (p - 1 - i) := by
      calc p * ((m + 1) * m.factorial * u)
          = (m + 1).factorial * (p * u) := by rw [factorial_succ]; ring
        _ = (m + 1).factorial * p.choose (m + 1) := by rw [hu]
        _ = p * ∏ i ∈ range m, (p - 1 - i) := hdesc
    nlinarith
  have hprod_zmod :
      ((∏ i ∈ range m, (p - 1 - i) : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ m * (m.factorial : ZMod p) := by
    rw [cast_prod]
    have hterm : ∀ i ∈ range m,
        ((p - 1 - i : ℕ) : ZMod p) = (-1 : ZMod p) * ((i + 1 : ℕ) : ZMod p) := by
      intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hsum : (p - 1 - i) + (i + 1) = p := by omega
      have hz : ((p - 1 - i : ℕ) : ZMod p) + ((i + 1 : ℕ) : ZMod p) = 0 := by
        exact_mod_cast (by rw [hsum]; exact ZMod.natCast_self p : (((p - 1 - i) + (i + 1) : ℕ) : ZMod p) = 0)
      linear_combination hz
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_const,
      card_range]
    congr 1
    rw [← cast_prod, prod_range_add_one_eq_factorial]
  have hcast :
      ((m + 1 : ℕ) : ZMod p) * (m.factorial : ZMod p) * (u : ZMod p) =
      (-1 : ZMod p) ^ m * (m.factorial : ZMod p) := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) hmul
    rw [hprod_zmod] at h
    simpa [cast_mul, mul_assoc] using h
  have hfac_ne : (m.factorial : ZMod p) ≠ 0 := by
    intro h0
    have h1 : p ∣ m.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
    rw [hp.dvd_factorial] at h1
    omega
  have hcancel : ((m + 1 : ℕ) : ZMod p) * (u : ZMod p) = (-1 : ZMod p) ^ m := by grind
  calc
    ((m + 1 : ℕ) : ZMod p) ^ 2 * (u : ZMod p) ^ 2
        = (((m + 1 : ℕ) : ZMod p) * (u : ZMod p)) ^ 2 := by ring
    _ = ((-1 : ZMod p) ^ m) ^ 2 := by rw [hcancel]
    _ = ((-1 : ZMod p) ^ 2) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 1 := by norm_num

lemma choose_add_div_mod (p m : ℕ) (hp : p.Prime) (hm : m + 1 < p) :
    p ∣ (p + m).choose (m + 1) ∧
    (((m + 1 : ℕ) : ZMod p) ^ 2 * (((p + m).choose (m + 1) / p : ℕ) : ZMod p) ^ 2 = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdesc : (m + 1).factorial * (p + m).choose (m + 1) = p * ∏ i ∈ range m, (p + m - i) := by
    rw [← descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range,
      prod_range_succ]
    grind
  have hndvd : ¬ p ∣ (m + 1).factorial := by grind [hp.dvd_factorial]
  have hdvd : p ∣ (p + m).choose (m + 1) := by
    have h1 : p ∣ (m + 1).factorial * (p + m).choose (m + 1) := ⟨∏ i ∈ range m, (p + m - i), hdesc⟩
    exact (hp.dvd_mul.mp h1).resolve_left hndvd
  refine ⟨hdvd, ?_⟩
  set v : ℕ := (p + m).choose (m + 1) / p
  have hv : p * v = (p + m).choose (m + 1) := mul_div_cancel' hdvd
  have hmul : (m + 1) * m.factorial * v = ∏ i ∈ range m, (p + m - i) := by
    have h1 : p * ((m + 1) * m.factorial * v) = p * ∏ i ∈ range m, (p + m - i) := by
      calc p * ((m + 1) * m.factorial * v)
          = (m + 1).factorial * (p * v) := by rw [factorial_succ]; ring
        _ = (m + 1).factorial * (p + m).choose (m + 1) := by rw [hv]
        _ = p * ∏ i ∈ range m, (p + m - i) := hdesc
    nlinarith
  have hprod_zmod :
      ((∏ i ∈ range m, (p + m - i) : ℕ) : ZMod p) = (m.factorial : ZMod p) := by
    rw [cast_prod]
    have hterm : ∀ i ∈ range m, ((p + m - i : ℕ) : ZMod p) = ((m - i : ℕ) : ZMod p) := by
      intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have heq : p + m - i = p + (m - i) := by omega
      rw [heq, cast_add, ZMod.natCast_self, zero_add]
    rw [prod_congr rfl hterm, ← cast_prod, ← descFactorial_eq_prod_range,
      descFactorial_self]
  have hcast :
      ((m + 1 : ℕ) : ZMod p) * (m.factorial : ZMod p) * (v : ZMod p) = (m.factorial : ZMod p) := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) hmul
    rw [hprod_zmod] at h
    simpa [cast_mul, mul_assoc] using h
  have hfac_ne : (m.factorial : ZMod p) ≠ 0 := by
    intro h0
    have h1 : p ∣ m.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
    rw [hp.dvd_factorial] at h1
    omega
  have hcancel : ((m + 1 : ℕ) : ZMod p) * (v : ZMod p) = 1 := by grind
  calc
    ((m + 1 : ℕ) : ZMod p) ^ 2 * (v : ZMod p) ^ 2
        = (((m + 1 : ℕ) : ZMod p) * (v : ZMod p)) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hcancel]
    _ = 1 := one_pow 2

lemma sum_pow_four_zmod_eq_zero (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    ∑ x : ZMod p, x ^ 4 = 0 := by
  have hex : ∃ g : ZMod p, g ≠ 0 ∧ g ^ 4 ≠ 1 := by
    by_contra hall
    push Not at hall
    by_cases hsq : ∃ a : ZMod p, a ^ 2 = -1
    · rcases hsq with ⟨a, ha⟩
      have hsub : (univ : Finset (ZMod p)) ⊆ {0, 1, -1, a, -a} := by
        intro x _
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hx4 : x ^ 4 = 1 := hall x hx0
          have hfac : (x - 1) * (x + 1) * (x - a) * (x + a) = 0 := by grind
          simp only [mul_eq_zero] at hfac
          rcases hfac with ((h1 | h2) | h3) | h4
          · simp [sub_eq_zero.mp h1]
          · grind
          · simp [sub_eq_zero.mp h3]
          · grind
      have hcard : p ≤ ({0, 1, -1, a, -a} : Finset (ZMod p)).card := by aesop
      have hle5 : ({0, 1, -1, a, -a} : Finset (ZMod p)).card ≤ 5 := by grind
      omega
    · push Not at hsq
      have hsub : (univ : Finset (ZMod p)) ⊆ {0, 1, -1} := by
        intro x _
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hx4 : x ^ 4 = 1 := hall x hx0
          have hfac : (x - 1) * (x + 1) * (x ^ 2 + 1) = 0 := by grind
          simp only [mul_eq_zero] at hfac
          rcases hfac with (h1 | h2) | h3
          · simp [sub_eq_zero.mp h1]
          · grind
          · grind
      have hcard : p ≤ ({0, 1, -1} : Finset (ZMod p)).card := by aesop
      have hle3 : ({0, 1, -1} : Finset (ZMod p)).card ≤ 3 := by grind
      omega
  rcases hex with ⟨g, hg0, hg4⟩
  have hshift : g ^ 4 * ∑ x : ZMod p, x ^ 4 = ∑ x : ZMod p, x ^ 4 := by
    rw [mul_sum]
    have h1 : ∑ x : ZMod p, g ^ 4 * x ^ 4 = ∑ x : ZMod p, (g * x) ^ 4 := by ring
    rw [h1]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ g hg0) (fun x => (g * x) ^ 4) (fun x => x ^ 4)
      (fun _ => rfl)
  have hmul0 : (g ^ 4 - 1) * ∑ x : ZMod p, x ^ 4 = 0 := by grind
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hg4)

end OMA.A361713

theorem OMA.solution : type_of% @OMA.S_oeis_a361713.main := by
  intro p hp hp7
  have : Fact p.Prime := ⟨hp⟩
  have ha1 : OMA.S_oeis_a361713.a 1 = 1 := by tauto
  have hap : OMA.S_oeis_a361713.a p - OMA.S_oeis_a361713.a 1 =
      ∑ k ∈ Ico 1 p, (((p.choose k) ^ 2 * ((p + k - 1).choose k) ^ 2 : ℕ) : ℤ) := by
    rw [ha1, OMA.S_oeis_a361713.a, ← Ico_zero_eq_range,
      sum_eq_sum_Ico_succ_bot hp.pos]
    simp
  rw [hap]
  set S : ℕ := ∑ k ∈ Ico 1 p,
    (p.choose k / p) ^ 2 * ((p + k - 1).choose k / p) ^ 2
  have hfactor :
      (∑ k ∈ Ico 1 p, (((p.choose k) ^ 2 * ((p + k - 1).choose k) ^ 2 : ℕ) : ℤ)) =
      (p : ℤ) ^ 4 * (S : ℤ) := by
    rw [cast_sum, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkp : k < p := (Finset.mem_Ico.mp hk).2
    obtain ⟨m, rfl⟩ := exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h1 : p ∣ p.choose (m + 1) := (OMA.A361713.choose_p_div_mod p m hp hkp).1
    have h2 : p ∣ (p + m).choose (m + 1) := (OMA.A361713.choose_add_div_mod p m hp hkp).1
    have heq : p + (m + 1) - 1 = p + m := by omega
    rw [heq]
    have hc1 : p.choose (m + 1) = p * (p.choose (m + 1) / p) := (mul_div_cancel' h1).symm
    have hc2 : (p + m).choose (m + 1) = p * ((p + m).choose (m + 1) / p) := (mul_div_cancel' h2).symm
    have hnat : (p.choose (m + 1)) ^ 2 * ((p + m).choose (m + 1)) ^ 2 =
        p ^ 4 * ((p.choose (m + 1) / p) ^ 2 * ((p + m).choose (m + 1) / p) ^ 2) := by
      conv_lhs => rw [hc1, hc2]
      ring
    exact_mod_cast hnat
  rw [hfactor]
  have hS_zmod : (S : ZMod p) = 0 := by
    have hterm : (S : ZMod p) = ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 := by
      dsimp only [S]
      rw [cast_sum]
      apply sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkp : k < p := (Finset.mem_Ico.mp hk).2
      obtain ⟨m, rfl⟩ := exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have heq : p + (m + 1) - 1 = p + m := by omega
      rw [heq]
      have h1 := (OMA.A361713.choose_p_div_mod p m hp hkp).2
      have h2 := (OMA.A361713.choose_add_div_mod p m hp hkp).2
      grind
    rw [hterm]
    have hrange : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 4 =
        ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ 4 := by
      rw [← Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hp.pos]
      simp
    rw [hrange]
    have hfin : ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ 4 = ∑ x : ZMod p, (x⁻¹) ^ 4 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => ((k : ZMod p)⁻¹) ^ 4) p]
      refine sum_bij (fun (i : Fin p) _ => (i.val : ZMod p))
        (fun _ _ => mem_univ _)
        (fun i _ j _ hij => Fin.ext (by
          have h := congrArg ZMod.val hij
          rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at h
          exact h))
        (fun x _ => ⟨⟨x.val, x.val_lt⟩, mem_univ _, ZMod.natCast_zmod_val x⟩)
        (fun _ _ => rfl)
    rw [hfin]
    have hinv : ∑ x : ZMod p, (x⁻¹) ^ 4 = ∑ x : ZMod p, x ^ 4 :=
      Fintype.sum_equiv (Equiv.inv (ZMod p)) (fun x => (x⁻¹) ^ 4) (fun x => x ^ 4) (fun _ => rfl)
    rw [hinv]
    exact OMA.A361713.sum_pow_four_zmod_eq_zero p hp7
  have hpdvd : p ∣ S := (ZMod.natCast_eq_zero_iff S p).mp hS_zmod
  rcases hpdvd with ⟨q, hq⟩
  refine ⟨(q : ℤ), ?_⟩
  rw [hq]
  grind
