import OMAStatements.S_oeis_a227368

-- Problem: A227368, the binary width of the least code of a partition of n+1 (A000267 conjecture).
-- Upstream: formal-conjectures statements/oeis-a227368.lean:0 (declaration OMA.S_oeis_a227368.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Reuse: this is the merged proof proofs/oeis-a000267.lean from main (by Bondyboy2001); the statement of
-- oeis-a227368 is textually identical to that of oeis-a000267 apart from the namespace, so only the
-- namespace references are changed.

namespace A000267for227368

open OMA.S_oeis_a227368 Nat List

private abbrev parts (first : ℕ) (rest : List ℕ) : List ℕ :=
  rest.scanl (fun part run => part + (run - 1)) first

private theorem parts_bound (rest : List ℕ) (first : ℕ) :
    (parts first rest).sum ≤ (rest.length + 1) * (first + (rest.map (· - 1)).sum) := by
  induction rest generalizing first with
  | nil => simp
  | cons run rest ih =>
    have bound := ih (first + (run - 1))
    simp only [parts, scanl_cons, sum_cons, length_cons, map_cons] at *
    let top := first + (run - 1 + (rest.map (· - 1)).sum)
    change first + _ ≤ (rest.length + 1 + 1) * top
    rw [add_mul (rest.length + 1) 1 top, one_mul, add_comm _ top]
    exact Nat.add_le_add (by dsimp [top]; omega) (by simpa only [top, add_assoc] using bound)

private theorem increments_sum (runs : List ℕ) (h : ∀ x ∈ runs, 0 < x) :
    (runs.map (· - 1)).sum + runs.length = runs.sum := by
  induction runs with
  | nil => rfl
  | cons run runs ih =>
    have hr := h run (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [map_cons, sum_cons, length_cons]
    omega

private theorem weight_bound (code : ℕ) :
    4 * partitionWeight code ≤ (code.log2 + 2)^2 := by
  by_cases hz : code = 0
  · simp [hz, partitionWeight]
  let bits := (range (code.log2 + 1)).map code.testBit
  let groups := bits.splitBy (· == ·)
  have hsum : (groups.map length).sum = code.log2 + 1 := by
    rw [← length_flatten, show groups.flatten = bits from flatten_splitBy _ _]
    simp [bits]
  have hpos (x : ℕ) (hx : x ∈ groups.map length) : 0 < x := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact List.length_pos_iff.mpr (ne_nil_of_mem_splitBy hg)
  unfold partitionWeight
  rw [if_neg hz]
  change 4 * (match groups.map length with
    | [] => 0
    | first :: rest => (parts first rest).sum) ≤ _
  cases hruns : groups.map length with
  | nil => simp
  | cons first rest =>
    have hinc := increments_sum rest (fun x hx => hpos x (by simp [hruns, hx]))
    have htotal : (rest.length + 1) + (first + (rest.map (· - 1)).sum) = code.log2 + 2 := by
      rw [hruns, sum_cons] at hsum
      omega
    let tail := (rest.map (· - 1)).sum
    have h : (parts first rest).sum ≤ (rest.length + 1) * (first + tail) :=
      parts_bound rest first
    rw [← htotal]
    change 4 * (parts first rest).sum ≤ (rest.length + 1 + (first + tail))^2
    zify at h ⊢
    nlinarith [sq_nonneg ((rest.length : ℤ) + 1 - ((first : ℤ) + (tail : ℤ)))]

private def runBit : List ℕ → Bool
  | [] => false
  | _ :: rest => !runBit rest

private def runGroups : List ℕ → List (List Bool)
  | [] => []
  | run :: rest => replicate run (runBit (run :: rest)) :: runGroups rest

private theorem runGroups_lengths (runs : List ℕ) :
    (runGroups runs).map length = runs := by
  induction runs with
  | nil => rfl
  | cons run rest ih => simp [runGroups, ih]

private theorem runGroups_length (runs : List ℕ) : (runGroups runs).flatten.length = runs.sum := by
  rw [length_flatten, runGroups_lengths]

private theorem runGroups_last (runs : List ℕ) (h : ∀ x ∈ runs, 0 < x) (hne : runs ≠ []) :
    (runGroups runs).flatten.getLast? = some true := by
  induction runs with
  | nil => contradiction
  | cons run rest ih =>
    have hr := h run (by simp)
    cases rest with
    | nil =>
      obtain ⟨k, rfl⟩ := exists_eq_succ_of_ne_zero (by omega : run ≠ 0)
      simp [runGroups, runBit, getLast?_replicate]
    | cons next rest =>
      have ht := ih (fun x hx => h x (by simp [hx])) (by simp)
      change (replicate run (runBit (run :: next :: rest)) ++
        (runGroups (next :: rest)).flatten).getLast? = some true
      rw [getLast?_append, ht]
      rfl

private theorem split_runGroups (runs : List ℕ) (h : ∀ x ∈ runs, 0 < x) :
    (runGroups runs).flatten.splitBy (· == ·) = runGroups runs := by
  induction runs with
  | nil => rfl
  | cons run rest ih =>
    have hr := h run (by simp)
    obtain ⟨k, rfl⟩ := exists_eq_succ_of_ne_zero (by omega : run ≠ 0)
    have hs : (replicate (k + 1) (runBit ((k + 1) :: rest))).splitBy (· == ·) =
        [replicate (k + 1) (runBit ((k + 1) :: rest))] := by
      apply splitBy_of_isChain
      · simp
      · exact isChain_replicate_of_rel _ (by simp)
    simp only [runGroups, flatten_cons]
    rw [splitBy_append, hs, ih (fun x hx => h x (by simp [hx]))]
    · rfl
    · intro x hx y hy
      have hx' : x = runBit ((k + 1) :: rest) := by
        simpa [getLast?_replicate, eq_comm] using hx
      cases rest with
      | nil => simp [runGroups] at hy
      | cons next rest =>
        have hn := h next (by simp)
        obtain ⟨j, rfl⟩ := exists_eq_succ_of_ne_zero (by omega : next ≠ 0)
        have hy' : y = runBit ((j + 1) :: rest) := by
          simpa [runGroups, replicate_succ, eq_comm] using hy
        rw [hx', hy', runBit]
        cases runBit ((j + 1) :: rest) <;> rfl

private theorem bits_code (bits : List Bool) (h : bits.getLast? = some true) :
    ∃ code : ℕ, code ≠ 0 ∧ code.bits = bits ∧ code.log2 + 1 = bits.length := by
  induction bits with
  | nil => simp at h
  | cons bit rest ih =>
    cases rest with
    | nil =>
      have hb : bit = true := by simpa using h
      subst bit
      exact ⟨1, by decide, one_bits, by decide⟩
    | cons next rest =>
      obtain ⟨code, hc, hbits, hlen⟩ := ih (by simpa using h)
      refine ⟨bit bit code, bit_ne_zero _ hc, ?_, ?_⟩
      · rw [bits_append_bit _ _ (fun hz => (hc hz).elim), hbits]
      · have hd : bit bit code / 2 = code := by
          rw [← div2_val, div2_bit]
        have hg : 2 ≤ bit bit code := by omega
        simp only [log2_def (bit bit code), if_pos hg, hd, length_cons] at *
        omega

private theorem bits_from_range (code : ℕ) (hlen : code.log2 + 1 = code.bits.length) :
    (range (code.log2 + 1)).map code.testBit = code.bits := by
  apply ext_getElem
  · simp [hlen]
  · intro i hi hj
    rw [getElem_map, getElem_range, testBit_eq_inth, getI_eq_getElem _ hj]

private theorem code_for_runs (first : ℕ) (rest : List ℕ)
    (h : ∀ x ∈ first :: rest, 0 < x) :
    ∃ code : ℕ, partitionWeight code = (parts first rest).sum ∧
      code.log2 + 1 = first + rest.sum := by
  let runs := first :: rest
  obtain ⟨code, hc, hb, hl⟩ := bits_code (runGroups runs).flatten (runGroups_last runs h (by simp [runs]))
  have hbits := bits_from_range code (by rw [hb]; exact hl)
  rw [hb] at hbits
  refine ⟨code, ?_, ?_⟩
  · simp only [partitionWeight, if_neg hc, hbits, split_runGroups runs h, runGroups_lengths]
    rfl
  · rw [hl, runGroups_length]
    rfl

private theorem parts_ones (first count : ℕ) :
    (parts first (replicate count 1)).sum = (count + 1) * first := by
  induction count with
  | zero => simp
  | succ count ih =>
    simp only [replicate_succ, parts, scanl_cons, sub_self, add_zero, sum_cons] at *
    rw [ih]
    ring

private theorem balanced_bounds (n L r w : ℕ)
    (hL : L = sqrt (4 * n + 1)) (hr : r = (L + 1) / 2) (hw : w = L + 1 - r) :
    (r - 1) * w < n + 1 ∧ n + 1 ≤ r * w := by
  have hlo : L * L ≤ 4 * n + 1 := hL ▸ sqrt_le _
  have hhi : 4 * n + 1 < (L + 1) * (L + 1) := hL ▸ lt_succ_sqrt _
  have hpos : 1 ≤ L := by
    rw [hL]
    exact Nat.le_sqrt.mpr (by omega)
  have hsides : w = r ∨ w = r + 1 := by omega
  have hsmall : 4 * ((r - 1) * w) ≤ L * L := by
    rcases hsides with hs | hs
    · have h : 2 * (r - 1) + 1 = L := by omega
      have hw' : w = (r - 1) + 1 := by omega
      rw [← h, hw']
      nlinarith
    · have h : 2 * (r - 1) + 2 = L := by omega
      have hw' : w = (r - 1) + 2 := by omega
      rw [← h, hw']
      nlinarith
  have hlarge : (L + 1) * (L + 1) ≤ 4 * (r * w) + 1 := by
    rcases hsides with hs | hs
    · have h : L + 1 = 2 * r := by omega
      rw [h, hs]
      nlinarith
    · have h : L + 1 = 2 * r + 1 := by omega
      rw [h, hs]
      nlinarith
  omega

private theorem witness (n : ℕ) :
    ∃ code, partitionWeight code = n + 1 ∧ code.log2 + 1 = sqrt (4 * n + 1) := by
  let L := sqrt (4 * n + 1)
  let r := (L + 1) / 2
  let w := L + 1 - r
  have hL : 1 ≤ L := Nat.le_sqrt.mpr (by omega)
  have hr : r = (L + 1) / 2 := rfl
  have hw : w = L + 1 - r := rfl
  have hrpos : 1 ≤ r := by omega
  have hwpos : 1 ≤ w := by omega
  obtain ⟨hlo, hhi⟩ := balanced_bounds n L r w rfl hr hw
  let t := n + 1 - (r - 1) * w
  have harea : (r - 1) * w + w = r * w := by
    calc
      (r - 1) * w + w = (r - 1 + 1) * w := by rw [add_mul, one_mul]
      _ = r * w := by rw [show r - 1 + 1 = r by omega]
  have htpos : 0 < t := by dsimp [t]; omega
  have htw : t ≤ w := by dsimp [t]; omega
  by_cases heq : t = w
  · obtain ⟨code, hweight, hlen⟩ := code_for_runs w (replicate (r - 1) 1) (by
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> omega)
    rw [parts_ones, show r - 1 + 1 = r by omega] at hweight
    simp at hlen
    exact ⟨code, by dsimp [t] at heq; omega, by omega⟩
  · have hr2 : 2 ≤ r := by
      by_contra! hn
      have hr1 : r = 1 := by omega
      have hLn : L * L ≤ 4 * n + 1 := sqrt_le _
      have hL12 : L = 1 ∨ L = 2 := by omega
      have htn : t = n + 1 := by simp [t, hr1]
      rcases hL12 with hh | hh
      · omega
      · rw [hh] at hLn
        omega
    obtain ⟨code, hweight, hlen⟩ :=
      code_for_runs t ((w - t + 1) :: replicate (r - 2) 1) (by
        intro x hx
        simp at hx
        rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega)
    simp only [parts, scanl_cons, sum_cons, add_sub_cancel] at hweight
    change partitionWeight code =
      t + (parts (t + (w - t)) (replicate (r - 2) 1)).sum at hweight
    rw [show t + (w - t) = w by omega, parts_ones, show r - 2 + 1 = r - 1 by omega] at hweight
    simp at hlen
    exact ⟨code, by dsimp [t] at hweight ⊢; omega, by omega⟩

end A000267for227368

theorem OMA.solution : type_of% @OMA.S_oeis_a227368.main := by
  intro n
  classical
  obtain ⟨code, hcode, hlen⟩ := A000267for227368.witness n
  have hex : ∃ k, OMA.S_oeis_a227368.partitionWeight k = n + 1 := ⟨code, hcode⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk, ?_⟩
  have hupper : (Nat.find hex).log2 ≤ code.log2 := by
    have hle := Nat.find_min' hex hcode
    by_cases hz : find hex = 0
    · simp [hz]
    · exact (le_log2 (by omega)).2 (le_trans (log2_self_le hz) hle)
  have hweight := A000267for227368.weight_bound (Nat.find hex)
  rw [Nat.find_spec hex] at hweight
  have hlower : sqrt (4 * n + 1) ≤ (find hex).log2 + 1 := by
    by_contra! h
    have hsq : ((find hex).log2 + 2)^2 ≤ (sqrt (4 * n + 1))^2 :=
      pow_le_pow_left (by omega) 2
    have hs := sqrt_le (4 * n + 1)
    rw [← pow_two] at hs
    omega
  omega
