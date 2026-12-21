import OMAStatements.S_mo_469700

/-!
# Disproof of MathOverflow 469700

We refute `OMA.S_mo_469700.main` in ZFC at `n = 1`, `p = 2`, `q = 2`, `q' = 2`.
We construct a subset `S ⊆ [0, 1] × [1/4, 3/4]` via transfinite recursion of length
`continuum` such that:
1. every vertical slice `{y | (x, y) ∈ S}` has at most one point, and
2. `S` intersects every compact subset `K ⊆ [0, 1] × [1/4, 3/4]` of positive Lebesgue
   measure.

Taking `F` to be the indicator of `S` (transferred to `(Fin 1 → ℝ) × ℝ`) makes every
vertical slice `r ↦ F (x, r)` Borel measurable and equal to `0` a.e., so the `L^2(L^2)`
norm and all pairings `g(x) = ∫_0^∞ F(x, r) h(r) dr` vanish identically. Yet `S` cannot be
Lebesgue measurable (`NullMeasurableSet`), by Tonelli's theorem and inner regularity of
Lebesgue measure.
-/

namespace Mo469700Disproof

open MeasureTheory Cardinal Set Function Nat Classical Measure Metric Real ENNReal Subtype

noncomputable section

private def boxB : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (1 / 4 : ℝ) (3 / 4 : ℝ)

private lemma measurableSet_boxB : MeasurableSet boxB :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma volume_boxB : volume boxB = ofReal (1 / 2 : ℝ) := by
  rw [boxB, volume_eq_prod, prod_prod, volume_Icc, volume_Icc,
    ← ofReal_mul (by norm_num)]
  norm_num

private def compactFamily : Type :=
  { K : Set (ℝ × ℝ) // IsCompact K ∧ K ⊆ boxB ∧ 0 < volume K }

private instance : Nonempty compactFamily :=
  ⟨⟨boxB, isCompact_Icc.prod isCompact_Icc, Set.Subset.rfl,
    by rw [volume_boxB]; exact ENNReal.ofReal_pos.mpr (by norm_num)⟩⟩

private def ratBox (q : ℚ × ℚ × ℚ × ℚ) : Set (ℝ × ℝ) :=
  Ioo (q.1 : ℝ) q.2.1 ×ˢ Ioo (q.2.2.1 : ℝ) q.2.2.2

private lemma card_compactFamily_le : #compactFamily ≤ continuum := by
  let φ : compactFamily → Set (ℚ × ℚ × ℚ × ℚ) :=
    fun K => { q | Disjoint (K.1 : Set (ℝ × ℝ)) (ratBox q) }
  have hφ : Injective φ := by
    intro K₁ K₂ hEq
    apply ext
    ext p
    by_contra hne
    have hcases : (p ∈ K₁.1 ∧ p ∉ K₂.1) ∨ (p ∈ K₂.1 ∧ p ∉ K₁.1) := by tauto
    have sep : ∀ {A B : Set (ℝ × ℝ)} {x : ℝ × ℝ},
        IsCompact A → x ∉ A → x ∈ B →
          { q | Disjoint A (ratBox q) } ≠ { q | Disjoint B (ratBox q) } := by
      intro A B x hAc hxA hxB hsets
      have hopen : IsOpen Aᶜ := hAc.isClosed.isOpen_compl
      rcases isOpen_prod_iff.mp hopen x.1 x.2 hxA with ⟨U, V, hUo, hVo, hxU, hxV, hUV⟩
      rcases Metric.isOpen_iff.mp hUo x.1 hxU with ⟨ε₁, hε₁, hball₁⟩
      rcases Metric.isOpen_iff.mp hVo x.2 hxV with ⟨ε₂, hε₂, hball₂⟩
      rcases exists_rat_btwn (sub_lt_self x.1 hε₁) with ⟨a₁, ha₁, ha₁'⟩
      rcases exists_rat_btwn (lt_add_of_pos_right x.1 hε₁) with ⟨b₁, hb₁, hb₁'⟩
      rcases exists_rat_btwn (sub_lt_self x.2 hε₂) with ⟨a₂, ha₂, ha₂'⟩
      rcases exists_rat_btwn (lt_add_of_pos_right x.2 hε₂) with ⟨b₂, hb₂, hb₂'⟩
      let q : ℚ × ℚ × ℚ × ℚ := (a₁, b₁, a₂, b₂)
      have hdisjA : Disjoint A (ratBox q) := by
        rw [disjoint_left]
        intro y hyA hyq
        have h1 : (a₁ : ℝ) < y.1 ∧ y.1 < (b₁ : ℝ) := hyq.1
        have h2 : (a₂ : ℝ) < y.2 ∧ y.2 < (b₂ : ℝ) := hyq.2
        have hyU : y.1 ∈ U :=
          hball₁ (Metric.mem_ball.mpr (by rw [dist_eq, abs_lt]; constructor <;> linarith))
        have hyV : y.2 ∈ V :=
          hball₂ (Metric.mem_ball.mpr (by rw [dist_eq, abs_lt]; constructor <;> linarith))
        exact hUV (mk_mem_prod hyU hyV) hyA
      have hmemA : q ∈ { q | Disjoint A (ratBox q) } := hdisjA
      rw [hsets] at hmemA
      exact (Set.disjoint_left.mp hmemA hxB) ⟨⟨ha₁', hb₁⟩, ⟨ha₂', hb₂⟩⟩
    rcases hcases with ⟨hp₁, hp₂⟩ | ⟨hp₂, hp₁⟩
    · exact sep K₂.2.1 hp₂ hp₁ hEq.symm
    · exact sep K₁.2.1 hp₁ hp₂ hEq
  calc
    #compactFamily ≤ #(Set (ℚ × ℚ × ℚ × ℚ)) := mk_le_of_injective hφ
    _ = 2 ^ #(ℚ × ℚ × ℚ × ℚ) := mk_set
    _ = 2 ^ ℵ₀ := by simp
    _ = continuum := (two_power_aleph0).symm

private lemma volume_fst_image_pos {K : Set (ℝ × ℝ)} (hKc : IsCompact K) (hKpos : 0 < volume K) :
    0 < volume (Prod.fst '' K) := by
  by_contra h0
  have hzero : volume (Prod.fst '' K) = 0 := le_antisymm (not_lt.mp h0) bot_le
  have hprod : volume K = ∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' K) := by
    rw [volume_eq_prod, prod_apply hKc.isClosed.measurableSet]
  have hae : (fun x : ℝ => volume (Prod.mk x ⁻¹' K)) =ᵐ[volume] fun _ => 0 := by
    have h0_ae : ∀ᵐ x : ℝ ∂volume, x ∉ Prod.fst '' K := by
      rw [ae_iff]
      convert hzero using 2
      ext x
      simp
    filter_upwards [h0_ae] with x hx
    have hEmpty : Prod.mk x ⁻¹' K = ∅ := by
      ext y
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hmem
      exact hx ⟨(x, y), hmem, rfl⟩
    simp [hEmpty]
  rw [hprod, lintegral_congr_ae hae, lintegral_zero] at hKpos
  exact lt_irrefl 0 hKpos

private lemma lipschitz_measure_Iic (E : Set ℝ) (hEc : IsCompact E) :
    LipschitzWith 1 (fun t : ℝ => (volume (E ∩ Iic t)).toReal) := by
  refine LipschitzWith.of_le_add_mul 1 fun s t => ?_
  by_cases hst : s ≤ t
  · have hmono : (volume (E ∩ Iic s)).toReal ≤ (volume (E ∩ Iic t)).toReal :=
      toReal_mono
        (lt_of_le_of_lt (measure_mono inter_subset_left) hEc.measure_lt_top).ne
        (measure_mono (inter_subset_inter_right E (Set.Iic_subset_Iic.mpr hst)))
    linarith [show 0 ≤ ((1 : NNReal) : ℝ) * dist s t from mul_nonneg (by positivity) dist_nonneg]
  · have hts : t ≤ s := le_of_not_ge hst
    have hsplit : E ∩ Iic s = (E ∩ Iic t) ∪ (E ∩ Ioc t s) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_union, mem_Ioc]
      constructor
      · rintro ⟨hxE, hxs⟩
        rcases le_or_gt x t with hxt | hxt
        · exact Or.inl ⟨hxE, hxt⟩
        · exact Or.inr ⟨hxE, hxt, hxs⟩
      · rintro (⟨hxE, hxt⟩ | ⟨hxE, _, hxs⟩)
        · exact ⟨hxE, hxt.trans hts⟩
        · exact ⟨hxE, hxs⟩
    have hdisj : Disjoint (E ∩ Iic t) (E ∩ Ioc t s) := by
      rw [disjoint_left]
      intro x hx₁ hx₂
      exact absurd hx₂.2.1 (not_lt.mpr hx₁.2)
    have hmeas₂ : MeasurableSet (E ∩ Ioc t s) :=
      hEc.isClosed.measurableSet.inter measurableSet_Ioc
    have hfin₁ : volume (E ∩ Iic t) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_left) hEc.measure_lt_top).ne
    have hfin₂ : volume (E ∩ Ioc t s) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_left) hEc.measure_lt_top).ne
    have hmeas_add : volume (E ∩ Iic s) = volume (E ∩ Iic t) + volume (E ∩ Ioc t s) := by
      rw [hsplit, measure_union hdisj hmeas₂]
    have hreal_add : (volume (E ∩ Iic s)).toReal =
        (volume (E ∩ Iic t)).toReal + (volume (E ∩ Ioc t s)).toReal := by
      rw [hmeas_add, toReal_add hfin₁ hfin₂]
    have hle : (volume (E ∩ Ioc t s)).toReal ≤ s - t := by
      calc
        (volume (E ∩ Ioc t s)).toReal ≤ (volume (Ioc t s)).toReal :=
          toReal_mono (by rw [volume_Ioc]; exact ofReal_ne_top)
            (measure_mono inter_subset_right)
        _ = s - t := by
          rw [volume_Ioc, toReal_ofReal (sub_nonneg.mpr hts)]
    have hdist : dist s t = s - t := by rw [dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    rw [hreal_add, hdist, NNReal.coe_one, one_mul]
    linarith

private structure CompactPos where
  set : Set ℝ
  compact : IsCompact set
  pos : 0 < volume set

private def splitCompactPos (E : CompactPos) :
    { p : CompactPos × CompactPos //
      p.1.set ⊆ E.set ∧ p.2.set ⊆ E.set ∧ Disjoint p.1.set p.2.set } :=
  let m : ℝ := (volume E.set).toReal
  have hm_pos : 0 < m := toReal_pos E.pos.ne' E.compact.measure_lt_top.ne
  have hne : E.set.Nonempty := nonempty_of_measure_ne_zero E.pos.ne'
  let a : ℝ := sInf E.set - 1
  let b : ℝ := sSup E.set + 1
  have hab : a ≤ b := by
    have hle : sInf E.set ≤ sSup E.set :=
      (csInf_le E.compact.bddBelow hne.some_mem).trans (le_csSup E.compact.bddAbove hne.some_mem)
    linarith
  let g : ℝ → ℝ := fun t => (volume (E.set ∩ Iic t)).toReal
  have hg_cont : Continuous g := (lipschitz_measure_Iic E.set E.compact).continuous
  have hga : g a = 0 := by
    have hdisj : E.set ∩ Iic a = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hx
      have : sInf E.set ≤ x := csInf_le E.compact.bddBelow hx
      linarith
    simp [g, hdisj]
  have hgb : g b = m := by
    have hsub : E.set ∩ Iic b = E.set := by
      ext x
      simp only [mem_inter_iff, mem_Iic, and_iff_left_iff_imp]
      intro hx
      have : x ≤ sSup E.set := le_csSup E.compact.bddAbove hx
      linarith
    simp [g, m, hsub]
  have ht1 : ∃ t₁ ∈ Icc a b, g t₁ = m / 3 :=
    intermediate_value_Icc hab hg_cont.continuousOn (by rw [hga, hgb]; constructor <;> linarith)
  have ht2 : ∃ t₂ ∈ Icc a b, g t₂ = 2 * m / 3 :=
    intermediate_value_Icc hab hg_cont.continuousOn (by rw [hga, hgb]; constructor <;> linarith)
  let t₁ : ℝ := choose ht1
  let t₂ : ℝ := choose ht2
  have hgt₁ : g t₁ = m / 3 := (choose_spec ht1).2
  have hgt₂ : g t₂ = 2 * m / 3 := (choose_spec ht2).2
  have ht12 : t₁ < t₂ := by
    by_contra hle
    have h21 : t₂ ≤ t₁ := not_lt.mp hle
    have hg21 : g t₂ ≤ g t₁ :=
      toReal_mono
        (lt_of_le_of_lt (measure_mono inter_subset_left) E.compact.measure_lt_top).ne
        (measure_mono (inter_subset_inter_right E.set (Set.Iic_subset_Iic.mpr h21)))
    linarith
  let E₀ : Set ℝ := E.set ∩ Iic t₁
  let E₁ : Set ℝ := E.set ∩ Ici t₂
  have hE₀_c : IsCompact E₀ := E.compact.inter_right isClosed_Iic
  have hE₁_c : IsCompact E₁ := E.compact.inter_right isClosed_Ici
  have hE₀_pos : 0 < volume E₀ := by
    by_contra h0
    have hzero : volume E₀ = 0 := le_antisymm (not_lt.mp h0) bot_le
    have : g t₁ = 0 := by simp [g, E₀, hzero]
    linarith
  have hE₁_pos : 0 < volume E₁ := by
    have hsplit : E.set = (E.set ∩ Iic t₂) ∪ E₁ := by
      ext x
      simp only [E₁, mem_union, mem_inter_iff, mem_Iic, mem_Ici]
      constructor
      · intro hx
        rcases le_total x t₂ with hx₂ | hx₂
        · exact Or.inl ⟨hx, hx₂⟩
        · exact Or.inr ⟨hx, hx₂⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hle : volume E.set ≤ volume (E.set ∩ Iic t₂) + volume E₁ := by
      calc
        volume E.set = volume ((E.set ∩ Iic t₂) ∪ E₁) := by rw [← hsplit]
        _ ≤ volume (E.set ∩ Iic t₂) + volume E₁ := measure_union_le _ _
    have hfin₂ : volume (E.set ∩ Iic t₂) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_left) E.compact.measure_lt_top).ne
    have hfin₁ : volume E₁ ≠ ⊤ := hE₁_c.measure_lt_top.ne
    have hreal : m ≤ g t₂ + (volume E₁).toReal := by
      have := toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₂, hfin₁⟩) hle
      rwa [toReal_add hfin₂ hfin₁] at this
    have hpos1 : 0 < (volume E₁).toReal := by linarith
    by_contra h0
    have hzero : volume E₁ = 0 := le_antisymm (not_lt.mp h0) bot_le
    rw [hzero, toReal_zero] at hpos1
    exact lt_irrefl 0 hpos1
  have hdisj : Disjoint E₀ E₁ := by
    rw [disjoint_left]
    intro x hx₀ hx₁
    exact absurd (hx₀.2.trans_lt ht12) (not_lt.mpr hx₁.2)
  ⟨(⟨E₀, hE₀_c, hE₀_pos⟩, ⟨E₁, hE₁_c, hE₁_pos⟩),
    inter_subset_left, inter_subset_left, hdisj⟩

private def treeSeq (E : CompactPos) (s : ℕ → Bool) : ℕ → CompactPos
  | 0 => E
  | n + 1 =>
    if s n then (splitCompactPos (treeSeq E s n)).1.2
    else (splitCompactPos (treeSeq E s n)).1.1

private lemma treeSeq_subset (E : CompactPos) (s : ℕ → Bool) (n : ℕ) :
    (treeSeq E s (n + 1)).set ⊆ (treeSeq E s n).set := by
  dsimp [treeSeq]
  split_ifs
  · exact (splitCompactPos _).2.2.1
  · exact (splitCompactPos _).2.1

private lemma treeSeq_subset_base (E : CompactPos) (s : ℕ → Bool) :
    ∀ n : ℕ, (treeSeq E s n).set ⊆ E.set
  | 0 => Set.Subset.rfl
  | n + 1 => (treeSeq_subset E s n).trans (treeSeq_subset_base E s n)

private lemma treeSeq_eq_of_prefix (E : CompactPos) {s₁ s₂ : ℕ → Bool} :
    ∀ n : ℕ, (∀ k < n, s₁ k = s₂ k) → treeSeq E s₁ n = treeSeq E s₂ n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := treeSeq_eq_of_prefix E n fun k hk => h k (lt_succ_of_lt hk)
    dsimp [treeSeq]
    rw [ih, h n (lt_succ_self n)]

private lemma continuum_le_card_compactPos (E : CompactPos) :
    continuum ≤ #(E.set) := by
  have hnonempty : ∀ s : ℕ → Bool, (⋂ n : ℕ, (treeSeq E s n).set).Nonempty := by
    intro s
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (treeSeq E s n).set)
      (treeSeq_subset E s)
      (fun n => nonempty_of_measure_ne_zero (treeSeq E s n).pos.ne')
      E.compact
      (fun n => (treeSeq E s n).compact.isClosed)
  let f : (ℕ → Bool) → E.set := fun s =>
    ⟨(hnonempty s).some,
      treeSeq_subset_base E s 0 ((Set.mem_iInter.mp (hnonempty s).some_mem) 0)⟩
  have hf : Injective f := by
    intro s₁ s₂ hEq
    by_contra hne
    have hdiff : ∃ n : ℕ, s₁ n ≠ s₂ n := by
      by_contra hall
      apply hne
      ext n
      by_contra hbn
      exact hall ⟨n, hbn⟩
    let n : ℕ := find hdiff
    have hn_ne : s₁ n ≠ s₂ n := find_spec hdiff
    have hpref : ∀ k < n, s₁ k = s₂ k := by
      intro k hk
      by_contra hk_ne
      exact find_min hdiff hk hk_ne
    have hnode : treeSeq E s₁ n = treeSeq E s₂ n := treeSeq_eq_of_prefix E n hpref
    have hx₁ : (f s₁ : ℝ) ∈ (treeSeq E s₁ (n + 1)).set :=
      Set.mem_iInter.mp (hnonempty s₁).some_mem (n + 1)
    have hx₂ : (f s₂ : ℝ) ∈ (treeSeq E s₂ (n + 1)).set :=
      Set.mem_iInter.mp (hnonempty s₂).some_mem (n + 1)
    have hval : (f s₁ : ℝ) = (f s₂ : ℝ) := congrArg val hEq
    rw [← hval] at hx₂
    dsimp [treeSeq] at hx₁ hx₂
    rw [hnode] at hx₁
    have hdisj := (splitCompactPos (treeSeq E s₂ n)).2.2.2
    cases h1 : s₁ n <;> cases h2 : s₂ n
    · exact hn_ne (h1.trans h2.symm)
    · rw [h1] at hx₁; rw [h2] at hx₂; exact Set.disjoint_left.mp hdisj hx₁ hx₂
    · rw [h1] at hx₁; rw [h2] at hx₂; exact Set.disjoint_right.mp hdisj hx₁ hx₂
    · exact hn_ne (h1.trans h2.symm)
  calc
    continuum = (2 : Cardinal) ^ ℵ₀ := two_power_aleph0
    _ = #(ℕ → Bool) := by simp
    _ ≤ #(E.set) := mk_le_of_injective hf

private lemma continuum_le_card_fst_image (K : compactFamily) :
    continuum ≤ #(Prod.fst '' K.1) :=
  continuum_le_card_compactPos
    ⟨Prod.fst '' K.1, K.2.1.image continuous_fst, volume_fst_image_pos K.2.1 K.2.2.2⟩

private lemma exists_sierpinski_graph :
    ∃ S : Set (ℝ × ℝ),
      S ⊆ boxB ∧
      (∀ x y₁ y₂ : ℝ, (x, y₁) ∈ S → (x, y₂) ∈ S → y₁ = y₂) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ boxB → 0 < volume K → (S ∩ K).Nonempty) := by
  let I : Type := Cardinal.continuum.ord.ToType
  have hI_card : #I = continuum := mk_ord_toType continuum
  have hle_I : #compactFamily ≤ #I := hI_card ▸ card_compactFamily_le
  obtain ⟨e, he⟩ := (le_def compactFamily I).mp hle_I
  let Kseq : I → compactFamily := invFun e
  have hKseq_surj : Surjective Kseq := invFun_surjective he
  have hpick_exists : ∀ (α : I) (prev : ∀ β : I, β < α → ℝ × ℝ),
      ∃ p ∈ (Kseq α).1, p.1 ∉ range (fun β : { β : I // β < α } => (prev β.1 β.2).1) := by
    intro α prev
    let used : Set ℝ := range (fun β : { β : I // β < α } => (prev β.1 β.2).1)
    have hnot : ¬ (Prod.fst '' (Kseq α).1 ⊆ used) := by
      intro hsub
      have hcard_used : #used ≤ #{ β : I // β < α } := mk_range_le
      have hlt_I : #(Iio α) < #I :=
        mk_Iio_lt α (by rw [hI_card, Ordinal.type_toType])
      have hlt_c : #{ β : I // β < α } < continuum :=
        lt_of_lt_of_eq hlt_I hI_card
      have hcard_fst : continuum ≤ #(Prod.fst '' (Kseq α).1) :=
        continuum_le_card_fst_image (Kseq α)
      have hle_fst : #(Prod.fst '' (Kseq α).1) ≤ #used := mk_le_mk_of_subset hsub
      exact (hlt_c.trans_le (hcard_fst.trans (hle_fst.trans hcard_used))).false
    obtain ⟨x, ⟨p, hpK, rfl⟩, hx_nmem⟩ := Set.not_subset.mp hnot
    exact ⟨p, hpK, hx_nmem⟩
  let step : ∀ (α : I), (∀ β : I, β < α → ℝ × ℝ) → ℝ × ℝ := fun α prev =>
    choose (hpick_exists α prev)
  let pick : I → ℝ × ℝ := WellFounded.fix wellFounded_lt step
  have hpick_spec : ∀ α : I,
      pick α ∈ (Kseq α).1 ∧
      (pick α).1 ∉ range (fun β : { β : I // β < α } => (pick β.1).1) := by
    intro α
    have hfix : pick α = step α (fun β _ => pick β) := WellFounded.fix_eq wellFounded_lt step α
    rw [hfix]
    dsimp [step]
    exact choose_spec (hpick_exists α fun β _ => pick β)
  refine ⟨range pick, ?_, ?_, ?_⟩
  · rintro p ⟨α, rfl⟩
    exact (Kseq α).2.2.1 (hpick_spec α).1
  · intro x y₁ y₂ h₁ h₂
    rcases h₁ with ⟨α, hα⟩
    rcases h₂ with ⟨β, hβ⟩
    have hfst : (pick α).1 = (pick β).1 := by rw [hα, hβ]
    have hαβ : α = β := by
      rcases lt_trichotomy α β with hlt | heq | hgt
      · exfalso
        exact (hpick_spec β).2 ⟨⟨α, hlt⟩, hfst⟩
      · exact heq
      · exfalso
        exact (hpick_spec α).2 ⟨⟨β, hgt⟩, hfst.symm⟩
    subst hαβ
    have := hα.symm.trans hβ
    exact (Prod.mk.inj this).2
  · intro K hKc hKsub hKpos
    obtain ⟨α, hα⟩ := hKseq_surj ⟨K, hKc, hKsub, hKpos⟩
    refine ⟨pick α, ⟨α, rfl⟩, ?_⟩
    have hmem := (hpick_spec α).1
    rwa [hα] at hmem

private lemma not_nullMeasurableSet_sierpinski
    {S : Set (ℝ × ℝ)}
    (hS_graph : ∀ x y₁ y₂ : ℝ, (x, y₁) ∈ S → (x, y₂) ∈ S → y₁ = y₂)
    (hS_hit : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ boxB → 0 < volume K → (S ∩ K).Nonempty) :
    ¬ NullMeasurableSet S volume := by
  intro hS_nm
  obtain ⟨T, hST, hTm, hTS⟩ := hS_nm.exists_measurable_superset_ae_eq
  obtain ⟨U, hScU, hUm, hUSc⟩ := hS_nm.compl.exists_measurable_superset_ae_eq
  let A : Set (ℝ × ℝ) := Uᶜ
  have hAS : A ⊆ S := Set.compl_subset_comm.mp hScU
  have hAm : MeasurableSet A := hUm.compl
  have hAS_ae : A =ᵐ[volume] S := by
    filter_upwards [hUSc] with x hx
    exact propext ⟨fun hnu => not_not.mp fun hns => hnu (hx.mpr hns), fun hs hu => (hx.mp hu) hs⟩
  have hvolA : volume A = 0 := by
    rw [volume_eq_prod, prod_apply hAm]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' A) = 0 := by
      intro x
      have hsub : (Prod.mk x ⁻¹' A).Subsingleton := by
        intro y₁ hy₁ y₂ hy₂
        exact hS_graph x y₁ y₂ (hAS hy₁) (hAS hy₂)
      exact hsub.countable.measure_zero volume
    simp [hslice]
  have hvolT : volume T = 0 := by
    rw [measure_congr (hTS.trans hAS_ae.symm), hvolA]
  have hBmT_meas : MeasurableSet (boxB \ T) := measurableSet_boxB.diff hTm
  have hBmT_fin : volume (boxB \ T) ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_mono sdiff_subset) ?_).ne
    rw [volume_boxB]
    exact ofReal_lt_top
  obtain ⟨K, hKsub, hKc, hKgt⟩ :=
    hBmT_meas.exists_isCompact_lt_add hBmT_fin
      (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)).ne'
  have hKpos : 0 < volume K := by
    by_contra h0
    have hK0 : volume K = 0 := le_antisymm (not_lt.mp h0) bot_le
    rw [hK0, measure_sdiff_null hvolT, volume_boxB, zero_add,
      ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 4)] at hKgt
    norm_num at hKgt
  have hKbox : K ⊆ boxB := hKsub.trans sdiff_subset
  obtain ⟨p, hpS, hpK⟩ := hS_hit K hKc hKbox hKpos
  exact (hKsub hpK).2 (hST hpS)

end

end Mo469700Disproof

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469700.main) := by
  intro hmain
  obtain ⟨S, hS_sub, hS_graph, hS_hit⟩ := Mo469700Disproof.exists_sierpinski_graph
  let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e : (Fin 1 → ℝ) × ℝ ≃ᵐ ℝ × ℝ := e1.prodCongr (MeasurableEquiv.refl ℝ)
  let S' : Set ((Fin 1 → ℝ) × ℝ) := e ⁻¹' S
  let F : (Fin 1 → ℝ) × ℝ → ℝ := indicator S' (fun _ => 1)
  have he_mp : MeasurePreserving e volume volume := by
    rw [volume_eq_prod, volume_eq_prod]
    exact (volume_preserving_funUnique (Fin 1) ℝ).prod (MeasurePreserving.id volume)
  have hslice_sub : ∀ x : Fin 1 → ℝ, (Prod.mk x ⁻¹' S').Subsingleton := by
    intro x y₁ hy₁ y₂ hy₂
    exact hS_graph (e1 x) y₁ y₂ hy₁ hy₂
  have hslice_meas : ∀ x : Fin 1 → ℝ, Measurable (fun r => F (x, r)) := by
    intro x
    have hs : MeasurableSet (Prod.mk x ⁻¹' S') :=
      (hslice_sub x).countable.measurableSet
    have hfun : (fun r => F (x, r)) = (Prod.mk x ⁻¹' S').indicator (fun _ => (1 : ℝ)) := rfl
    rw [hfun]
    exact measurable_const.indicator hs
  have hslice_ae0 : ∀ x : Fin 1 → ℝ, (fun r => F (x, r)) =ᵐ[volume] 0 := by
    intro x
    have h0 : volume (Prod.mk x ⁻¹' S') = 0 :=
      (hslice_sub x).countable.measure_zero volume
    have h0_ae : ∀ᵐ r : ℝ ∂volume, r ∉ Prod.mk x ⁻¹' S' := by
      rw [ae_iff]
      convert h0 using 2
      ext r
      simp
    filter_upwards [h0_ae] with r hr
    exact indicator_of_notMem hr (fun _ => (1 : ℝ))
  have hslice_sq : ∀ x : Fin 1 → ℝ, IntegrableOn (fun r => |F (x, r)| ^ (2 : ℝ)) (Ioi (0 : ℝ)) := by
    intro x
    refine (integrableOn_zero.congr_fun_ae ?_)
    filter_upwards [ae_restrict_of_ae (hslice_ae0 x)] with r hr
    simp [hr]
  have houter_zero : ∀ x : Fin 1 → ℝ,
      (∫ r in Ioi (0 : ℝ), |F (x, r)| ^ (2 : ℝ)) ^ ((2 : ℝ) / 2) = 0 := by
    intro x
    rw [integral_congr_ae (show (fun r => |F (x, r)| ^ (2 : ℝ)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 from by
      filter_upwards [ae_restrict_of_ae (hslice_ae0 x)] with r hr
      simp [hr])]
    simp
  have houter_int : Integrable (fun x : Fin 1 → ℝ =>
      (∫ r in Ioi (0 : ℝ), |F (x, r)| ^ (2 : ℝ)) ^ ((2 : ℝ) / 2)) := by
    simp only [houter_zero]
    exact integrable_zero _ _ _
  have hpair_meas : ∀ h : ℝ → ℝ, MemLp h 2 volume →
      NullMeasurable (fun x : Fin 1 → ℝ =>
        ∫ r in Ioi (0 : ℝ), F (x, r) * h r) volume := by
    intro h _
    have hfn : (fun x : Fin 1 → ℝ => ∫ r in Ioi (0 : ℝ), F (x, r) * h r) = 0 := by
      ext x
      rw [integral_congr_ae (show (fun r => F (x, r) * h r) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 from by
        filter_upwards [ae_restrict_of_ae (hslice_ae0 x)] with r hr
        simp [hr])]
      simp
    rw [hfn]
    exact measurable_zero.nullMeasurable
  have hconj : (ofReal (2 : ℝ)).HolderConjugate 2 := by
    norm_num
    infer_instance
  have hF_nm : NullMeasurable F (volume.restrict (univ ×ˢ Ioi (0 : ℝ))) :=
    hmain 1 2 2 2 le_rfl (by norm_num) (by norm_num) hconj F
      hslice_meas hslice_sq houter_int hpair_meas
  have hS'_nm_res : NullMeasurableSet S' (volume.restrict (univ ×ˢ Ioi (0 : ℝ))) := by
    have hpre : F ⁻¹' {1} = S' := by
      ext p
      simp [F, indicator]
    rw [← hpre]
    exact hF_nm (measurableSet_singleton 1)
  have hS'_sub : S' ⊆ univ ×ˢ Ioi (0 : ℝ) := by
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    have hpB : e p ∈ Mo469700Disproof.boxB := hS_sub hp
    have h1 : (1 / 4 : ℝ) ≤ (e p).2 := hpB.2.1
    change (1 / 4 : ℝ) ≤ p.2 at h1
    exact lt_of_lt_of_le (by norm_num) h1
  have hS'_nm : NullMeasurableSet S' volume := by
    obtain ⟨T, hS'T, hTm, hTS'⟩ := hS'_nm_res.exists_measurable_superset_ae_eq
    set U : Set ((Fin 1 → ℝ) × ℝ) := univ ×ˢ Ioi (0 : ℝ)
    have hUm : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Ioi
    refine ⟨T ∩ U, hTm.inter hUm, ?_⟩
    have hzero : volume ((T ∩ U) \ S') = 0 := by
      have hdiff : (T ∩ U) \ S' = (T \ S') ∩ U := by
        ext x
        exact ⟨fun ⟨⟨ht, hu⟩, hs⟩ => ⟨⟨ht, hs⟩, hu⟩, fun ⟨⟨ht, hs⟩, hu⟩ => ⟨⟨ht, hu⟩, hs⟩⟩
      rw [hdiff, ← restrict_apply' hUm]
      have hTS'' : (volume.restrict U) {x | ¬ (T x = S' x)} = 0 := ae_iff.mp hTS'
      refine measure_mono_null (fun x hx => ?_) hTS''
      intro heq
      exact hx.2 (Eq.mp heq hx.1)
    have hsub : S' ⊆ T ∩ U := subset_inter hS'T hS'_sub
    change ∀ᵐ x ∂volume, S' x = (T ∩ U) x
    rw [ae_iff]
    exact measure_mono_null (fun x hx => by
      have hx' : ¬ (S' x = (T ∩ U) x) := hx
      by_cases h1 : x ∈ S'
      · exact absurd (hsub h1) (fun h2 => hx' (propext (iff_of_true h1 h2)))
      · refine ⟨?_, h1⟩
        by_contra h2
        exact hx' (propext (iff_of_false h1 h2))) hzero
  have hS_nm : NullMeasurableSet S volume := by
    have hpre : e.symm ⁻¹' S' = S := by
      ext p
      simp [S']
    rw [← hpre]
    exact hS'_nm.preimage (he_mp.symm e).quasiMeasurePreserving
  exact Mo469700Disproof.not_nullMeasurableSet_sierpinski hS_graph hS_hit hS_nm
