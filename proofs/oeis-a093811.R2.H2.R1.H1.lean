import OMAReductions.R_oeis_a093811_R2_H2_R1

open OMA.S_oeis_a093811

-- Step oeis-a093811.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a093811.R2.H2.R1
-- Credit: @bobcy2015
-- H1 := recordAt (10 ^ 4 - 4)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem digit_product_9996 : digitProductSum 9996 = 9119 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem group0 : ∀ k : Fin 7, ∀ i : Fin 238,
    digitProductSum (238 * (7 * 0 + k.val) + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem group1 : ∀ k : Fin 7, ∀ i : Fin 238,
    digitProductSum (238 * (7 * 1 + k.val) + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem group2 : ∀ k : Fin 7, ∀ i : Fin 238,
    digitProductSum (238 * (7 * 2 + k.val) + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem group3 : ∀ k : Fin 7, ∀ i : Fin 238,
    digitProductSum (238 * (7 * 3 + k.val) + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem group4 : ∀ k : Fin 7, ∀ i : Fin 238,
    digitProductSum (238 * (7 * 4 + k.val) + i.val) < 9119 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem group5 : ∀ k : Fin 7, ∀ i : Fin 238,
    digitProductSum (238 * (7 * 5 + k.val) + i.val) < 9119 := by
  decide +kernel

private theorem below_9996 (m : ℕ) (hm : m < 9996) : digitProductSum m < 9119 := by
  have hj : m / 238 < 42 := by omega
  have hmod : m % 238 < 238 := Nat.mod_lt _ (by decide)
  have hm' : m = 238 * (m / 238) + m % 238 := by
    have := Nat.div_add_mod m 238
    omega
  rw [hm']
  obtain ⟨j, hjdef⟩ : ∃ j : Fin 42, m / 238 = j.val := ⟨⟨m / 238, hj⟩, rfl⟩
  obtain ⟨i, hidef⟩ : ∃ i : Fin 238, m % 238 = i.val := ⟨⟨m % 238, hmod⟩, rfl⟩
  rw [hjdef, hidef]
  have hq : j.val / 7 < 6 := by omega
  have hr : j.val % 7 < 7 := Nat.mod_lt _ (by decide)
  obtain ⟨q, hqdef⟩ : ∃ q : Fin 6, j.val / 7 = q.val := ⟨⟨j.val / 7, hq⟩, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : Fin 7, j.val % 7 = r.val := ⟨⟨j.val % 7, hr⟩, rfl⟩
  have hjeq : j.val = 7 * (j.val / 7) + j.val % 7 := by
    have := Nat.div_add_mod j.val 7
    omega
  rw [hjeq, hqdef, hrdef]
  fin_cases q
  · exact group0 r i
  · exact group1 r i
  · exact group2 r i
  · exact group3 r i
  · exact group4 r i
  · exact group5 r i

theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1.H1 := by
  intro m hm hmlt
  have hbound := below_9996 m hmlt
  change digitProductSum m < digitProductSum 9996
  rw [digit_product_9996]
  exact hbound
