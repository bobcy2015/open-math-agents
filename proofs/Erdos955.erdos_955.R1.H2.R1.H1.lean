import OMAReductions.R_Erdos955_erdos_955_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev

open Filter Finset Nat

/-- For every positive integer `m`, at most one in `m` natural numbers below `N` are prime,
for all sufficiently large `N`. -/
private theorem eventually_mul_card_primesBelow_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m * ((range N).filter Prime).card ≤ N := by
  have hpositive : (0 : ℝ) < Real.log 4 + 1 := by positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (zero_lt_of_lt hm)
  have hlog : ∀ᶠ x : ℝ in atTop, (m : ℝ) * (Real.log 4 + 1) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hpi := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  rw [← eventually_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hpi] with N hNlog hNpi
  rw [floor_natCast] at hNpi
  have hcard : ((range N).filter Prime).card ≤ primeCounting N := by
    rw [← count_eq_card_filter_range]
    exact monotone_primeCounting' (le_succ N)
  have hlogpos : 0 < Real.log (N : ℝ) := (mul_pos hm' hpositive).trans_le hNlog
  have hcard' : (((range N).filter Prime).card : ℝ) ≤ primeCounting N := by
    exact_mod_cast hcard
  have hbound : (m : ℝ) * (((range N).filter Prime).card : ℝ) ≤ N := calc
    _ ≤ (m : ℝ) * ((Real.log 4 + 1) * (N : ℝ) / Real.log N) :=
      mul_le_mul_of_nonneg_left (hcard'.trans hNpi) hm'.le
    _ = ((m : ℝ) * (Real.log 4 + 1)) * (N : ℝ) / Real.log N := by
      rw [← mul_div_assoc, ← mul_assoc]
    _ ≤ N := (div_le_iff₀ hlogpos).2 <| by
      simpa only [mul_comm (N : ℝ)] using
        mul_le_mul_of_nonneg_right hNlog (cast_nonneg N)
  exact_mod_cast hbound



open Finset

private abbrev aliquot (x : ℕ) : ℕ := ∑ d ∈ x.properDivisors, d

private theorem composite_bound {x : ℕ} (hx : 1 < x) (hp : ¬x.Prime) :
    x ≤ aliquot x ^ 2 := by
  let q := x / x.minFac
  have hq : q ∣ x := div_dvd_of_dvd (minFac_dvd x)
  have hlt : q < x := div_lt_self (by omega) (minFac_prime (by omega : x ≠ 1)).one_lt
  have hsum : q ≤ aliquot x :=
    single_le_sum (f := fun i : ℕ => i) (fun i _ => zero_le i)
      (Nat.mem_properDivisors.mpr ⟨hq, hlt⟩)
  have hmin : x.minFac ≤ q := minFac_le_div (by omega) hp
  calc
    x = q * x.minFac := (div_mul_cancel (minFac_dvd x)).symm
    _ ≤ aliquot x * aliquot x := mul_le_mul hsum (hmin.trans hsum)
    _ = _ := by ring

private theorem small_index {k N x : ℕ} (hk : 1 ≤ k) (hN : k^3 ≤ N)
    (hp : ¬x.Prime) (hsmall : aliquot x ^ 3 ≤ N) : k * x ≤ N := by
  by_cases hx : 1 < x
  · have hb := composite_bound hx hp
    by_cases hs : k ≤ aliquot x
    · calc
        k * x ≤ aliquot x * aliquot x ^ 2 := mul_le_mul hs hb
        _ = _ := by ring
        _ ≤ N := hsmall
    · have hs' : aliquot x ≤ k := by omega
      calc
        k * x ≤ k * k ^ 2 := mul_le_mul_left k (hb.trans (pow_le_pow_left hs' 2))
        _ = _ := by ring
        _ ≤ N := hN
  · have hk' : k ≤ k^3 := by nlinarith [mul_self_le_mul_self hk]
    exact (show k * x ≤ k by simpa using mul_le_mul_left k (show x ≤ 1 by omega)).trans (hk'.trans hN)

private theorem sparse_window {m N : ℕ} (hm : 1 ≤ m) (hN : (4*m)^3 ≤ N) :
    2*m*((range N).filter (fun x => ¬x.Prime ∧ aliquot x ^ 3 ≤ N)).card ≤ N := by
  let k := 4*m
  have hk : 0 < k := by dsimp [k]; omega
  have hsub : ((range N).filter (fun x => ¬x.Prime ∧ aliquot x ^ 3 ≤ N)) ⊆
      range (N / k + 1) := by
    intro x hx
    obtain ⟨hxp, hxs⟩ := (Finset.mem_filter.mp hx).2
    simpa using (le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using small_index hk hN hxp hxs)
  have hc := card_le_card hsub
  rw [card_range] at hc
  have hdiv := div_mul_le_self N k
  have hkN : k ≤ N := by
    change k^3 ≤ N at hN
    have : k ≤ k^3 := by nlinarith [mul_self_le_mul_self (show 1 ≤ k by omega)]
    omega
  dsimp [k] at hc hdiv hkN ⊢
  nlinarith [mul_le_mul_left (2*m) hc]

theorem OMA.solution : OMA.R_Erdos955_erdos_955_R1_H2_R1.H1 := by
  intro m hm
  obtain ⟨N₁, h₁⟩ := eventually_mul_card_primesBelow_le (2*m) (by omega)
  refine ⟨max N₁ ((4*m)^3), fun N hN => ?_⟩
  specialize h₁ N (by omega)
  have h₂ := sparse_window hm (N := N) (by omega)
  let primes := (range N).filter Prime
  let small := (range N).filter (fun x => ¬x.Prime ∧ aliquot x ^ 3 ≤ N)
  let exc := (range N).filter (fun x => x.Prime ∨ aliquot x ^ 3 ≤ N)
  have hsub : exc ⊆ primes ∪ small := by
    intro x hx
    obtain ⟨hr, ha⟩ := Finset.mem_filter.mp hx
    by_cases hp : x.Prime
    · exact mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hp⟩)
    · exact mem_union_right _ (Finset.mem_filter.mpr ⟨hr,hp,ha.resolve_left hp⟩)
  have hc := (card_le_card hsub).trans (card_union_le primes small)
  change 2*m*primes.card ≤ N at h₁
  change 2*m*small.card ≤ N at h₂
  change m*exc.card ≤ N
  nlinarith [mul_le_mul_left m hc]
