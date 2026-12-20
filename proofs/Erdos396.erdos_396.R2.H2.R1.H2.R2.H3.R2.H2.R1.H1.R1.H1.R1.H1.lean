import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R1_H1_R1
import Mathlib

open Nat Finset

/-!
# Counting low digits with a prescribed units digit

Division by the base removes one digit at a time. A prescribed units digit
saves a factor of the base, which compensates for the number of bases in a
dyadic interval.
-/

-- The coefficient decreases by one for each factor of p + 1.
private theorem weighted_pow_le {p : ℕ} (a : ℕ) {b : ℕ} (h : a + b ≤ p) :
    b * (p + 1) ^ a ≤ p * p ^ a := by
  induction a generalizing b with
  | zero => simpa using h
  | succ a ih =>
    have hb : b * p + b ≤ (b + 1) * p := by
      rw [add_mul, one_mul]
      exact add_le_add_left (by omega) _
    calc
      b * (p + 1) ^ (a + 1) = (b * p + b) * (p + 1) ^ a := by rw [pow_succ]; ring
      _ ≤ ((b + 1) * p) * (p + 1) ^ a := mul_le_mul_right _ hb
      _ = p * ((b + 1) * (p + 1) ^ a) := by ring
      _ ≤ p * (p * p ^ a) := mul_le_mul_left _ (ih (b := b + 1) (by omega))
      _ = p * p ^ (a + 1) := by rw [pow_succ]; ring

private theorem low_digit_pow_le {p a : ℕ} (hp : 0 < p) (ha : 2 * a ≤ p) :
    2 ^ a * ((p + 1) / 2) ^ a ≤ 2 * p ^ a := by
  rw [← mul_pow]
  refine (pow_le_pow_left (by omega : 2 * ((p + 1) / 2) ≤ p + 1) a).trans ?_
  apply le_of_mul_le_mul_left _ hp
  calc
    p * (p + 1) ^ a ≤ (2 * (p - a)) * (p + 1) ^ a :=
      mul_le_mul_right _ (by omega)
    _ = 2 * ((p - a) * (p + 1) ^ a) := by ring
    _ ≤ 2 * (p * p ^ a) := mul_le_mul_left _ (weighted_pow_le a (by omega))
    _ = p * (2 * p ^ a) := by ring

-- The quotient-remainder count extends the digit induction in
-- proofs/Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R1.H1.lean.
private theorem low_digit_card {p Q : ℕ} (hp : 0 < p) (a : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n < p ^ a * Q ∧ ∀ j < a, 2 * (n / p ^ j % p) < p) :
    S.card ≤ Q * ((p + 1) / 2) ^ a := by
  induction a generalizing S with
  | zero =>
    simpa using card_le_card (t := range Q) (fun n hn =>
      mem_range.mpr (by simpa using (hS n hn).1))
  | succ a ih =>
    let U := S.image (fun n => n / p)
    have hU : U.card ≤ Q * ((p + 1) / 2) ^ a := by
      apply ih
      intro q hq
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
      obtain ⟨hnlt, hndigits⟩ := hS n hn
      refine ⟨(div_lt_iff_lt_mul hp).2 ?_, ?_⟩
      · simpa only [pow_succ, mul_assoc, mul_comm p Q] using hnlt
      · intro j hj
        rw [div_div_eq_div_mul, ← pow_succ']
        exact hndigits (j + 1) (by omega)
    calc
      S.card ≤ (U ×ˢ range ((p + 1) / 2)).card := by
        refine card_le_card_of_injOn (fun n => (n / p, n % p)) ?_ ?_
        · intro n hn
          have hd := (hS n hn).2 0 (zero_lt_succ a)
          simp only [pow_zero, div_one] at hd
          have hmod : n % p < (p + 1) / 2 := by omega
          exact mem_product.mpr
            ⟨mem_image_of_mem _ hn, mem_range.mpr hmod⟩
        · intro x _ y _ hxy
          have hq : x / p = y / p := congrArg Prod.fst hxy
          have hr : x % p = y % p := congrArg Prod.snd hxy
          rw [← div_add_mod x p, hq, hr, div_add_mod]
      _ = U.card * ((p + 1) / 2) := by simp
      _ ≤ (Q * ((p + 1) / 2) ^ a) * ((p + 1) / 2) := mul_le_mul_right _ hU
      _ = Q * ((p + 1) / 2) ^ (a + 1) := by rw [pow_succ, mul_assoc]

private theorem fixed_base_card {p a X i : ℕ} (hp : 0 < p) (ha : 2 * a ≤ p)
    (hfit : p ^ (a + 1) ≤ X) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n < X ∧ n % p = i ∧ ∀ j < a, 2 * (n / p / p ^ j % p) < p) :
    p * (2 ^ a * S.card) ≤ 4 * X := by
  let Q := X / p ^ (a + 1) + 1
  let U := S.image (fun n => n / p)
  have hQ : X < p ^ (a + 1) * Q := lt_mul_div_succ X (pow_pos hp _)
  have hQbound : p ^ (a + 1) * Q ≤ X + X := by
    dsimp only [Q]
    rw [mul_add, mul_one]
    exact add_le_add (mul_div_le _ _) hfit
  have hcard : U.card = S.card := by
    apply card_image_of_injOn
    intro n hn t ht hquot
    change n / p = t / p at hquot
    rw [← div_add_mod n p, hquot, (hS n hn).2.1,
      ← (hS t ht).2.1, div_add_mod]
  have hU : U.card ≤ Q * ((p + 1) / 2) ^ a := by
    apply low_digit_card hp a U
    intro q hq
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
    obtain ⟨hnlt, _, hdigits⟩ := hS n hn
    refine ⟨(div_lt_iff_lt_mul hp).2 ?_, hdigits⟩
    calc
      n < p ^ (a + 1) * Q := hnlt.trans hQ
      _ = p ^ a * Q * p := by rw [pow_succ]; ring
  rw [hcard] at hU
  calc
    p * (2 ^ a * S.card) ≤ p * (2 ^ a * (Q * ((p + 1) / 2) ^ a)) :=
      mul_le_mul_left _ (mul_le_mul_left _ hU)
    _ = (p * Q) * (2 ^ a * ((p + 1) / 2) ^ a) := by ring
    _ ≤ (p * Q) * (2 * p ^ a) := mul_le_mul_left _ (low_digit_pow_le hp ha)
    _ = 2 * (p ^ (a + 1) * Q) := by rw [pow_succ]; ring
    _ ≤ 4 * X := by omega

private theorem weighted_biUnion_card_le {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (F : ι → Finset α) {w C : ℕ} (h : ∀ i ∈ I, w * (F i).card ≤ C) :
    w * (I.biUnion F).card ≤ I.card * C := by
  calc
    w * (I.biUnion F).card ≤ w * ∑ i ∈ I, (F i).card :=
      mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ I, w * (F i).card := mul_sum ..
    _ ≤ ∑ _i ∈ I, C := sum_le_sum h
    _ = I.card * C := sum_const_nat (fun _ _ => rfl)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro k M m s K hM hs _hK T hT hwitness
  obtain ⟨a, rfl⟩ := exists_eq_add_of_le' hs
  simp only [add_sub_cancel] at hwitness ⊢
  let X := M * 4 ^ m
  let N (t : ℕ) := M * (t + 1) - 1
  let block (r : ℕ) : Finset ℕ := Ico (2 ^ r) (2 ^ (r + 1))
  let fiber (i p : ℕ) := (range X).filter fun n =>
    2 * a ≤ p ∧ p ^ (a + 1) ≤ X ∧ n % p = i ∧
      ∀ j < a, 2 * (n / p / p ^ j % p) < p
  let forShift (i : ℕ) := (range K).biUnion fun r => (block r).biUnion (fiber i)
  let cover := (range (k + 1)).biUnion forShift
  have hblock (i r : ℕ) : 2 ^ a * ((block r).biUnion (fiber i)).card ≤ 4 * X := by
    have hc : (block r).card = 2 ^ r := by
      dsimp only [block]
      rw [card_Ico, pow_succ]
      omega
    -- The left endpoint 2 ^ r is also the number of bases in the block.
    have hpos : 0 < (2 : ℕ) ^ r := by positivity
    apply le_of_mul_le_mul_left _ hpos
    rw [← hc, ← mul_assoc]
    apply weighted_biUnion_card_le
    intro p hp
    have hlow : 2 ^ r ≤ p := (mem_Ico.mp hp).1
    by_cases h : (fiber i p).Nonempty
    · obtain ⟨n, hn⟩ := h
      obtain ⟨_, ha, hfit, _, _⟩ := mem_filter.mp hn
      rw [hc, mul_assoc]
      calc
        2 ^ r * (2 ^ a * (fiber i p).card) ≤ p * (2 ^ a * (fiber i p).card) :=
          mul_le_mul_right _ hlow
        _ ≤ 4 * X := by
          refine fixed_base_card (i := i) (hpos.trans_le hlow) ha hfit _ ?_
          intro x hx
          obtain ⟨hxl, _, _, hmod, hdigits⟩ := mem_filter.mp hx
          exact ⟨mem_range.mp hxl, hmod, hdigits⟩
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hshift (i : ℕ) : 2 ^ a * (forShift i).card ≤ K * (4 * X) := by
    simpa only [card_range] using
      weighted_biUnion_card_le (range K) (fun r => (block r).biUnion (fiber i))
        (fun r _ => hblock i r)
  have hMle (t : ℕ) : M ≤ M * (t + 1) := le_mul_of_pos_right M (succ_pos t)
  have hcard : T.card ≤ cover.card := by
    apply card_le_card_of_injOn N
    · intro t ht
      obtain ⟨p, i, hik, hkp, ha, hpK, hfit, hdvd, hdigits⟩ := hwitness t ht
      have hp : 0 < p := by omega
      let r := log 2 p
      have hlow : 2 ^ r ≤ p := pow_log_le_self _ hp.ne'
      have hhigh : p < 2 ^ (r + 1) := lt_pow_succ_log_self (by decide) p
      have hrK : r < K := by
        by_contra! h
        exact hpK.not_ge ((pow_le_pow_right (by decide) h).trans hlow)
      refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
      refine mem_biUnion.mpr ⟨r, mem_range.mpr hrK, ?_⟩
      refine mem_biUnion.mpr ⟨p, mem_Ico.mpr ⟨hlow, hhigh⟩, ?_⟩
      refine mem_filter.mpr ⟨mem_range.mpr ?_, ha, hfit, ?_, ?_⟩
      · have ht1 : t + 1 ≤ 4 ^ m := succ_le_of_lt (mem_range.mp (hT ht))
        have hNt := mul_le_mul_left M ht1
        have hMt := hMle t
        dsimp only [N, X]
        omega
      · have hiN : i ≤ N t := by
          have hMt := hMle t
          dsimp only [N]
          omega
        -- Take the residue of N t = p * q + i, following @weed1231's argument in
        -- proofs/Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R2.H1.lean.
        obtain ⟨q, hq⟩ := (show p ∣ N t - i from hdvd)
        have hn : N t = p * q + i := by omega
        rw [hn, mul_add_mod, mod_eq_of_lt (hik.trans_lt hkp)]
      · intro j hj
        rw [div_div_eq_div_mul, ← pow_succ']
        exact hdigits (j + 1) (by omega)
    · intro t _ u _ htu
      change M * (t + 1) - 1 = M * (u + 1) - 1 at htu
      have htpos := hMle t
      have hupos := hMle u
      have hmul : M * (t + 1) = M * (u + 1) := by omega
      have htu' := eq_of_mul_eq_mul_left (by omega : 0 < M) hmul
      omega
  calc
    2 ^ a * T.card ≤ 2 ^ a * cover.card := mul_le_mul_left _ hcard
    _ ≤ (k + 1) * (K * (4 * X)) := by
      simpa only [cover, card_range] using
        weighted_biUnion_card_le (range (k + 1)) forShift (fun i _ => hshift i)
    _ = 4 * (k + 1) * K * M * 4 ^ m := by dsimp only [X]; ring
