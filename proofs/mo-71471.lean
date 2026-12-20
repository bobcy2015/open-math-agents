import OMAStatements.S_mo_71471

open MeasureTheory Finset OMA.S_mo_71471 Set Nat Measure

private lemma moment_swap (b a : ℝ) (j : ℕ) : moment b a j = -moment a b j := by
  simp only [moment]
  ring

private lemma integral_Ioc_pow {b a : ℝ} (h : b ≤ a) (j : ℕ) :
    ∫ t : ℝ, t ^ j ∂volume.restrict (Ioc b a) = moment b a j := by
  rw [← intervalIntegral.integral_of_le h, integral_pow, moment]

private lemma integrable_Ioc_pow (b a : ℝ) (j : ℕ) :
    Integrable (fun t : ℝ => t ^ j) (volume.restrict (Ioc b a)) :=
  (continuous_pow j).integrableOn_Ioc

private lemma boxIntegrand_eq (n k m : ℕ) (x : Fin n → ℝ) :
    (∑ i : Fin n, x i ^ 2) ^ k * (∑ i : Fin n, x i) ^ m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (multinomial univ p : ℝ) * (multinomial univ q : ℝ) *
            ∏ i : Fin n, x i ^ (2 * p i + q i) := by
  rw [sum_pow_eq_sum_piAntidiag, sum_pow_eq_sum_piAntidiag, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_mul_mul_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add]

private lemma boxIntegrable (b a : ℝ) (n k m : ℕ) :
    Integrable (fun x : Fin n → ℝ => (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m)
      (pi fun _ : Fin n => volume.restrict (Ioc b a)) := by
  simp_rw [boxIntegrand_eq]
  refine integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => ?_
  exact (Integrable.fintype_prod fun i => integrable_Ioc_pow b a (2 * p i + q i)).const_mul _

private lemma boxMoment_eq_multinomial {b a : ℝ} (h : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (multinomial univ p : ℝ) * (multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * p i + q i) := by
  unfold boxMoment
  simp_rw [boxIntegrand_eq]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    (Integrable.fintype_prod fun i => integrable_Ioc_pow b a (2 * p i + q i)).const_mul _]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ =>
    (Integrable.fintype_prod fun i => integrable_Ioc_pow b a (2 * p i + q i)).const_mul _]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (f := fun i t => t ^ (2 * p i + q i))]
  simp_rw [integral_Ioc_pow h]

private lemma boxMoment_eq_boxTable {b a : ℝ} (h : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m = boxTable b a n k m := by
  induction n generalizing k m with
  | zero =>
    unfold boxMoment boxTable
    have huniv : (univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ => univ := by simp
    have hμ : (pi (fun _ : Fin 0 => volume.restrict (Ioc b a))).real univ = 1 := by
      rw [real, huniv, pi_pi]
      simp
    simp only [univ_eq_empty, sum_empty, integral_const, smul_eq_mul, hμ, one_mul,
      zero_pow_eq]
    split_ifs <;> simp_all
  | succ n ih =>
    let μ : Measure ℝ := volume.restrict (Ioc b a)
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hcomp :
        boxMoment b a (n + 1) k m =
          ∫ z : ℝ × (Fin n → ℝ),
            (z.1 ^ 2 + ∑ i : Fin n, z.2 i ^ 2) ^ k * (z.1 + ∑ i : Fin n, z.2 i) ^ m
              ∂(μ.prod (pi fun _ : Fin n => μ)) := by
      unfold boxMoment
      rw [← he.symm.integral_comp']
      congr 1
      ext z
      simp [Fin.sum_univ_succ]
    rw [hcomp]
    have hexpand : ∀ z : ℝ × (Fin n → ℝ),
        (z.1 ^ 2 + ∑ i : Fin n, z.2 i ^ 2) ^ k * (z.1 + ∑ i : Fin n, z.2 i) ^ m =
          ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
            ((k.choose p : ℝ) * (m.choose q : ℝ)) *
              (z.1 ^ (2 * p + q) *
                ((∑ i : Fin n, z.2 i ^ 2) ^ (k - p) * (∑ i : Fin n, z.2 i) ^ (m - q))) := by
      intro z
      rw [add_pow, add_pow, sum_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [← pow_mul, pow_add]
      ring
    simp_rw [hexpand]
    have hint : ∀ p q,
        Integrable
          (fun z : ℝ × (Fin n → ℝ) =>
            ((k.choose p : ℝ) * (m.choose q : ℝ)) *
              (z.1 ^ (2 * p + q) *
                ((∑ i : Fin n, z.2 i ^ 2) ^ (k - p) * (∑ i : Fin n, z.2 i) ^ (m - q))))
          (μ.prod (pi fun _ : Fin n => μ)) := fun p q =>
      ((integrable_Ioc_pow b a (2 * p + q)).mul_prod
        (boxIntegrable b a n (k - p) (m - q))).const_mul _
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
    simp only [boxTable]
    refine sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => hint p q]
    refine sum_congr rfl fun q _ => ?_
    rw [integral_const_mul,
      integral_prod_mul (f := fun t : ℝ => t ^ (2 * p + q))
        (g := fun y : Fin n → ℝ => (∑ i, y i ^ 2) ^ (k - p) * (∑ i, y i) ^ (m - q)),
      integral_Ioc_pow h, ← boxMoment, ih]
    ring

private lemma boxTable_swap (b a : ℝ) (n k m : ℕ) :
    boxTable b a n k m = (-1 : ℝ) ^ n * boxTable a b n k m := by
  induction n generalizing k m with
  | zero => simp [boxTable]
  | succ n ih =>
    simp only [boxTable, mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [moment_swap b a, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_71471.main := by
  intro b a n k m
  unfold orientedBoxMoment
  split_ifs with h
  · exact ⟨boxMoment_eq_boxTable h n k m, boxMoment_eq_multinomial h n k m⟩
  · have hle : a ≤ b := le_of_not_ge h
    constructor
    · rw [boxMoment_eq_boxTable hle, boxTable_swap b a]
    · rw [boxMoment_eq_multinomial hle]
      simp_rw [moment_swap b a, prod_neg, card_univ, Fintype.card_fin,
        mul_sum]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
