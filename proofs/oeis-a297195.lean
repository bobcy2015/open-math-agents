import OMAStatements.S_oeis_a297195
import Mathlib

namespace Somos

open OMA.S_oeis_a297195 Nat Finset Polynomial PowerSeries
open Finset Polynomial Filter Topology

noncomputable def binTerm (n j : ℕ) : ℝ := ((choose (n-1) j:ℝ)⁻¹)^2

private noncomputable def col (j : ℕ) : PowerSeries ℝ :=
  mk fun i => (stirlingSecond i j : ℝ)

private noncomputable def den : ℕ → ℝ[X]
  | 0 => 1
  | j+1 => den j * (1-C (j+1:ℝ)*X)

private noncomputable def num (j : ℕ) : ℝ[X] := C ((j.factorial:ℝ)^2) * X^(2*j)

private noncomputable def seriesTerm (j : ℕ) : PowerSeries ℝ :=
  C ((j.factorial:ℝ)^2) * (col j)^2

private lemma col_step (j : ℕ) :
    (1-C (j+1:ℝ)*X)*col (j+1)=X*col j := by
  ext i
  rw [sub_mul,one_mul,mul_assoc]
  cases i with
  | zero => simp [col]
  | succ i =>
    simp only [map_sub,coeff_C_mul,coeff_succ_X_mul,
      col,coeff_mk,stirlingSecond_succ_succ,cast_add,
      cast_mul,cast_one]
    ring

private lemma col_den (j : ℕ) :
    ((den j : ℝ[X]):PowerSeries ℝ)*col j=X^j := by
  induction j with
  | zero =>
    simp only [den,Polynomial.coe_one,one_mul,pow_zero]
    ext i
    cases i <;> simp [col,PowerSeries.PowerSeries.coeff_one]
  | succ j ih =>
    rw [den,Polynomial.coe_mul,coe_sub,coe_mul,coe_C,
      coe_one,coe_X,mul_assoc,col_step,pow_succ,←ih]
    ring

private lemma clearing (j : ℕ) :
    ((den j ^2 : ℝ[X]) : PowerSeries ℝ)*seriesTerm j = (num j : PowerSeries ℝ) := by
  rw [seriesTerm,num,Polynomial.coe_pow,Polynomial.coe_mul,coe_C,Polynomial.coe_pow,
    coe_X,show (2*j)=j*2 by omega,pow_mul,←col_den]
  ring

private lemma remainder_poly (K j : ℕ) : ∃ r : ℝ[X],
    num j-den j^2*trunc (K+1) (seriesTerm j) = Polynomial.X^(K+1)*r := by
  let T := trunc (K+1) (seriesTerm j)
  have he : (X : PowerSeries ℝ)^(K+1) ∣ seriesTerm j - (T:PowerSeries ℝ) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    simp [T,Polynomial.coeff_coe,coeff_trunc,hi]
  have hd : (X : PowerSeries ℝ)^(K+1) ∣
      ((num j-den j^2*T : ℝ[X]):PowerSeries ℝ) := by
    rw [Polynomial.coe_sub,Polynomial.coe_mul,←clearing j,←mul_sub]
    exact dvd_mul_of_dvd_right he _
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  simpa only [Polynomial.coeff_coe,T] using (PowerSeries.X_pow_dvd_iff.mp hd) i hi

private lemma den_zero (j : ℕ) : (den j).eval 0=1 := by
  induction j with
  | zero => simp [den]
  | succ j ih => simp [den,ih]

private lemma den_value (j n : ℕ) (hn : j<n) :
    (den j).eval (n:ℝ)⁻¹ * (n:ℝ)^j = ((n-1).descFactorial j:ℝ) := by
  induction j with
  | zero => simp [den]
  | succ j ih =>
    have hi := ih (by omega)
    have hn' : (n:ℝ)≠0 := by exact_mod_cast (by omega : n ≠ 0)
    have hg : (j:ℝ)+1≤n := by exact_mod_cast (by omega : j+1≤n)
    rw [den,eval_mul,eval_sub,eval_one,eval_mul,eval_C,eval_X,pow_succ,descFactorial_succ]
    push_cast [cast_sub (by omega : j≤n-1),cast_sub (by omega : 1≤n)]
    rw [←hi]
    field_simp
    ring

private lemma bin_eval (j n : ℕ) (hn : j<n) :
    binTerm n j * ((den j).eval (n:ℝ)⁻¹)^2 = (num j).eval (n:ℝ)⁻¹ := by
  have hv := den_value j n hn
  rw [descFactorial_eq_factorial_mul_choose] at hv
  push_cast at hv
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc : ((n-1).choose j:ℝ)≠0 := by exact_mod_cast (choose_pos (by omega : j≤n-1)).ne'
  have he : (den j).eval (n:ℝ)⁻¹ = (j.factorial:ℝ)*((n-1).choose j:ℝ)/(n:ℝ)^j :=
    (eq_div_iff (pow_ne_zero _ hn')).mpr hv
  rw [he,num,eval_mul,eval_C,eval_pow,eval_X,binTerm,show 2*j=j*2 by omega,pow_mul]
  simp only [inv_pow]
  field_simp

/-- A polynomial divided by a polynomial with nonzero constant term is bounded
on the reciprocals of sufficiently large positive integers. -/
private lemma rational_bound (p q : ℝ[X]) (hq : q.eval 0 ≠ 0) :
    ∃ B : ℝ, ∃ N : ℕ, ∀ n≥N, q.eval (n:ℝ)⁻¹≠0 ∧
      |p.eval (n:ℝ)⁻¹ / q.eval (n:ℝ)⁻¹| ≤ B := by
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hq0 := q.continuous.continuousAt.tendsto.comp h0
  have hf := ((p.continuous.continuousAt.div q.continuous.continuousAt hq).tendsto.comp h0).abs
  have hv := hf.eventually_lt_const (show |p.eval 0/q.eval 0| < |p.eval 0/q.eval 0|+1 by linarith)
  have hnon := hq0.eventually_ne hq
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hnon.and hv)
  exact ⟨_,N,fun n hn => ⟨(hN n hn).1,(hN n hn).2.le⟩⟩

private lemma endpoint (K j : ℕ) : ∃ B : ℝ, ∃ N : ℕ, ∀ n≥N,
    |binTerm n j - (trunc (K+1) (seriesTerm j)).eval (n:ℝ)⁻¹| * (n:ℝ)^(K+1) ≤ B := by
  let T := trunc (K+1) (seriesTerm j)
  obtain ⟨r,hr⟩ := remainder_poly K j
  obtain ⟨B,N,hN⟩ := rational_bound r (den j^2) (by simp [den_zero])
  refine ⟨B,max N (j+1),?_⟩
  intro n hn
  have hn1 : j<n := by omega
  have hnp : (n:ℝ)≠0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨hq,hb⟩ := hN n (by omega)
  rw [eval_pow] at hq hb
  have hp := congrArg (fun p : ℝ[X] => p.eval (n:ℝ)⁻¹) hr
  simp only [eval_sub,eval_mul,eval_pow,eval_X,←bin_eval j n hn1] at hp
  have H : (binTerm n j-T.eval (n:ℝ)⁻¹)*(n:ℝ)^(K+1) = r.eval (n:ℝ)⁻¹ / ((den j).eval (n:ℝ)⁻¹)^2 := by
    apply (eq_div_iff hq).mpr
    change binTerm n j * _ - _ * T.eval _ = _ at hp
    have hs : ((n:ℝ)⁻¹)^(K+1) * (n:ℝ)^(K+1) = 1 := by
      rw [←mul_pow,inv_mul_cancel₀ hnp,one_pow]
    calc
      _ = (binTerm n j * (den j).eval (n:ℝ)⁻¹ ^ 2 -
          (den j).eval (n:ℝ)⁻¹ ^ 2 * T.eval (n:ℝ)⁻¹) * (n:ℝ)^(K+1) := by ring
      _ = _ := by rw [hp]; linear_combination r.eval (n:ℝ)⁻¹ * hs
  rw [←abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^(K+1)),←abs_mul,H]
  exact hb

private lemma term_coeff (i j : ℕ) : coeff i (seriesTerm j) =
    ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal i,
      ((j.factorial^2*stirlingSecond pq.1 j*stirlingSecond pq.2 j : ℕ):ℝ) := by
  rw [seriesTerm,PowerSeries.coeff_C_mul,pow_two (col _),coeff_mul,mul_sum]
  apply sum_congr rfl
  intro pq _
  simp [col,mul_assoc]

private lemma zero_above (i j : ℕ) (h : i<j) : coeff i (seriesTerm j) = 0 := by
  rw [term_coeff]
  apply sum_eq_zero
  intro pq hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  simp [stirlingSecond_eq_zero_of_lt (by omega : pq.1<j)]

private lemma zero_first (i j : ℕ) (h : i<2) :
    coeff i (seriesTerm (j+1)) = 0 := by
  rw [term_coeff]
  apply sum_eq_zero
  intro pq hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hz : pq.1<j+1 ∨ pq.2<j+1 := by omega
  rcases hz with h₁|h₂
  · simp [stirlingSecond_eq_zero_of_lt h₁]
  · simp [stirlingSecond_eq_zero_of_lt h₂]

private lemma diag (i K : ℕ) (hi : i≤K) :
    (∑ j ∈ range K, coeff i (seriesTerm (j+1))) =
      if 2 ≤ i then (a i:ℝ) else 0 := by
  split_ifs with h
  · have hs : (∑ j ∈ range i, coeff i (seriesTerm (j+1))) =
        ∑ j ∈ range K, coeff i (seriesTerm (j+1)) := by
      apply sum_subset (range_mono hi)
      intro j _ hj
      exact zero_above _ _ (by simp only [mem_range] at hj; omega)
    rw [←hs, a,if_neg (by omega : i ≠ 0)]
    push_cast
    simp_rw [term_coeff]
    rw [sum_comm]
    simp
  · exact sum_eq_zero fun j _ => zero_first _ _ (by omega)

private lemma eval_sum (K : ℕ) (x : ℝ) :
    (∑ j ∈ range K, (trunc (K+1) (seriesTerm (j+1))).eval x) =
      ∑ i ∈ Ico 2 (K+1), (a i:ℝ)*x^i := by
  have hev (f : PowerSeries ℝ) :
      (trunc (K+1) f).eval x = ∑ i ∈ range (K+1), coeff i f*x^i :=
    eval₂_trunc_eq_sum_range x (RingHom.id ℝ) _ _
  simp_rw [hev]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range (K+1), if 2 ≤ i then (a i:ℝ)*x^i else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [←sum_mul,diag i K (by simpa only [mem_range,Nat.lt_succ_iff] using hi)]
      split_ifs <;> simp
    _ = ∑ i ∈ (range (K+1)).filter (fun i => 2 ≤ i), (a i:ℝ)*x^i := by rw [sum_filter]
    _ = _ := by
      congr 1
      ext i
      simp [and_comm]

private lemma finite_error (K J : ℕ) : ∃ B : ℝ, ∃ N : ℕ, ∀ n≥N,
    |(∑ j ∈ range J, binTerm n (j+1)) -
      ∑ j ∈ range J, (trunc (K+1) (seriesTerm (j+1))).eval (n:ℝ)⁻¹| *
      (n:ℝ)^(K+1) ≤ B := by
  induction J with
  | zero => exact ⟨0,0,by simp⟩
  | succ J ih =>
    obtain ⟨b,N,hN⟩ := ih
    obtain ⟨c,M,hM⟩ := endpoint K (J+1)
    refine ⟨b+c,max N M,?_⟩
    intro n hn
    rw [sum_range_succ,sum_range_succ (f := fun j =>
      (trunc (K+1) (seriesTerm (j+1))).eval (n:ℝ)⁻¹),add_sub_add_comm]
    calc
      _ ≤ (_ + _) * (n:ℝ)^(K+1) := mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ ≤ _ := by rw [add_mul]; exact add_le_add (hN _ (by omega)) (hM _ (by omega))

/-- Pascal entries between two reflected positions dominate the endpoints. -/
private theorem middle_lower {n s j : ℕ} (hl : s ≤ j) (hu : j ≤ n-s) (hs : s ≤ n) :
    n.choose s ≤ n.choose j := by
  have increasing (i : ℕ) (hi : s ≤ i) (hh : i ≤ n/2) : n.choose s ≤ n.choose i := by
    induction i, hi using le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      exact (ih (by omega)).trans (choose_le_succ_of_lt_half_left (by omega))
  by_cases h : j ≤ n/2
  · exact increasing j hl h
  · rw [← choose_symm (by omega : j ≤ n)]
    apply increasing <;> omega

private theorem tail_point {n s j : ℕ} (hs : 0<s) (hn : 2*s+2 ≤ n)
    (hl : s ≤ j) (hu : j ≤ n-1-s) :
    binTerm n j ≤ ((2:ℝ)^s * s.factorial)^2 / ((n:ℝ)^s * n) := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hj : j ≤ n-1 := by omega
  have hpos : (0:ℝ) < (n-1).choose j := by exact_mod_cast choose_pos hj
  have hside := pow_le_choose (α:=ℝ) s (n-1)
  have hraw : (n:ℝ)^s ≤ 2^s * (((n-1+1-s:ℕ):ℝ)^s) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : n ≤ 2*(n-1+1-s))) s
  have hadd : ((n-1+1-s:ℕ):ℝ)^s ≤ ((n-1).choose s:ℝ) * (s.factorial:ℝ) := by
    exact (div_le_iff₀ (by positivity)).mp hside
  have hch : ((n-1).choose s:ℝ) ≤ (n-1).choose j := by exact_mod_cast middle_lower hl hu (by omega : s ≤ n-1)
  have hb : (n:ℝ)^s ≤ ((2:ℝ)^s * s.factorial) * (n-1).choose j := by
    calc _ ≤ _ := hraw
         _ ≤ (2:ℝ)^s * (((n-1).choose j:ℝ) * (s.factorial:ℝ)) := by
           exact mul_le_mul_of_nonneg_left (hadd.trans (mul_le_mul_of_nonneg_right hch (by positivity))) (by positivity)
         _ = _ := by ring
  have hn2 : (n:ℝ)^s * n ≤ ((n:ℝ)^s)^2 := by
    rw [←pow_succ,←pow_mul]
    exact pow_le_pow_right₀ nn (by omega)
  have h2 := hn2.trans (pow_le_pow_left₀ (by positivity) hb 2)
  unfold binTerm
  rw [inv_pow, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  simpa [mul_pow] using h2

private theorem tail_bound (K : ℕ) : ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
    |c n - 2 * (∑ j ∈ range K, binTerm n (j+1))| * (n:ℝ)^(K+1) ≤ C := by
  let s := K+1
  let B : ℝ := ((2:ℝ)^s * s.factorial)^2
  refine ⟨B,2*s+2,?_⟩
  intro n hn
  have hs : 0 < s := by simp [s]
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have reflected := sum_Ico_reflect (binTerm n) 1 (m:=s) (n:=n-1) (by omega)
  have symm : (∑ j ∈ Ico 1 s, binTerm n (n-1-j)) = ∑ j ∈ Ico 1 s, binTerm n j := by
    apply sum_congr rfl
    intro j hj
    rw [binTerm,binTerm,choose_symm (by have := mem_Ico.mp hj; omega : j ≤ n-1)]
  have upper : (∑ j ∈ Ico (n-s) (n-1), binTerm n j) = ∑ j ∈ Ico 1 s, binTerm n j := by
    rw [symm,show n-1+1=n by omega] at reflected
    exact reflected.symm
  have low : (∑ j ∈ Ico 1 s, binTerm n j) = ∑ j ∈ range K, binTerm n (j+1) := by
    rw [sum_Ico_eq_sum_range]
    simp [s, add_comm]
  let mid := ∑ j ∈ Ico s (n-s), binTerm n j
  have eq : c n - 2 * (∑ j ∈ range K, binTerm n (j+1)) = mid := by
    change (∑ j ∈ Ico 1 (n-1), binTerm n j) - _ = _
    rw [← sum_Ico_consecutive (binTerm n) (by omega : 1 ≤ n-s) (by omega : n-s ≤ n-1),
      ← sum_Ico_consecutive (binTerm n) (by omega : 1 ≤ s) (by omega : s ≤ n-s),upper,low]
    dsimp [mid]
    ring
  have mpos : 0 ≤ mid := sum_nonneg (fun j _ => sq_nonneg _)
  have hmid : mid ≤ (n:ℝ) * (B / ((n:ℝ)^s * n)) := by
    calc
      mid ≤ ∑ _j ∈ Ico s (n-s), B / ((n:ℝ)^s * n) := by
        apply sum_le_sum
        intro j hj
        have H := mem_Ico.mp hj
        exact tail_point hs hn H.1 (by omega)
      _ = ((n-s-s:ℕ):ℝ)*(B / ((n:ℝ)^s*n)) := by simp
      _ ≤ _ := by
        gcongr
        exact_mod_cast (by omega : n-s-s ≤ n)
  rw [eq,abs_of_nonneg mpos]
  change mid * (n:ℝ)^s ≤ B
  refine (mul_le_mul_of_nonneg_right hmid (by positivity)).trans_eq ?_
  field_simp

private lemma combine (x y z u B C : ℝ) (hu : 0 ≤ u)
    (h₁ : |x-2*y| * u ≤ B) (h₂ : |y-z| * u ≤ C) :
    |x-2*z| * u ≤ B+2*C := by
  have h := abs_add_le (x-2*y) (2*(y-z))
  rw [show x-2*y+2*(y-z)=x-2*z by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  have H := mul_le_mul_of_nonneg_right h hu
  linarith only [H,h₁,h₂]

theorem solved : type_of% @OMA.S_oeis_a297195.main := by
  intro K
  obtain ⟨B,N,hN⟩ := tail_bound K
  obtain ⟨C,M,hM⟩ := finite_error K K
  refine ⟨B+2*C,max N M,?_⟩
  intro n hn
  have he := eval_sum K (n:ℝ)⁻¹
  simp only [inv_pow,←div_eq_mul_inv] at he
  exact combine _ _ _ _ _ _ (by positivity) (hN n (by omega)) (he ▸ hM n (by omega))

end Somos

theorem OMA.solution : type_of% @OMA.S_oeis_a297195.main := Somos.solved
