import OMAStatements.S_mo_462095

open OMA.S_mo_462095 Nat Real Int

private noncomputable def colour (n : ℕ) : Fin 12 :=
  ⟨(⌊12 * fract ((n : ℝ) / sqrt 2)⌋ : ℤ).toNat, by
    have : ⌊12 * fract ((n : ℝ) / sqrt 2)⌋ < (12 : ℤ) :=
      Int.floor_lt.mpr (by have := fract_lt_one ((n : ℝ) / sqrt 2); norm_num; linarith)
    omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_462095.main := by
  intro h
  obtain ⟨l, hl, a, hstep, hcol⟩ := h 12 colour
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hlpos : (0 : ℝ) < l := by linarith
  have hsSq : (sqrt 2) ^ 2 = 2 := sq_sqrt (by norm_num)
  let sc (n : ℕ) : ℝ := (n : ℝ) / sqrt 2
  have same_col {u v : ℕ} (hc : colour u = colour v) : |fract (sc v) - fract (sc u)| < 1 / 12 := by
    have he : (⌊12 * fract (sc u)⌋ : ℤ).toNat = (⌊12 * fract (sc v)⌋ : ℤ).toNat := congrArg Fin.val hc
    have h0 (n : ℕ) : 0 ≤ ⌊12 * fract (sc n)⌋ := Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (fract_nonneg _))
    have hf : ⌊12 * fract (sc u)⌋ = ⌊12 * fract (sc v)⌋ := by have := h0 u; have := h0 v; omega
    have hu₁ := floor_le (12 * fract (sc u)); have hu₂ := lt_floor_add_one (12 * fract (sc u))
    have hv₁ := floor_le (12 * fract (sc v)); have hv₂ := lt_floor_add_one (12 * fract (sc v))
    rw [hf] at hu₁ hu₂; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let jump (i : ℕ) : ℝ := (a (i + 1) : ℝ) - a i
  have jump_law (i : ℕ) (hi : i + 1 < 2 * l) : jump i = jump 0 + 2 * (i : ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hs : (a i : ℝ) + a (i + 2) = 2 * (a (i + 1) : ℝ) + 2 := by exact_mod_cast hstep i hi
      have hp := ih (by omega); dsimp [jump] at hp ⊢; push_cast; linarith
  let err (i : ℕ) : ℝ := fract (sc (a (i + l))) - fract (sc (a i))
  let Z (i : ℕ) : ℤ := ⌊sc (a (i + l))⌋ - ⌊sc (a i)⌋
  have err_b (i : ℕ) (hi : i < l) : |err i| < 1 / 12 := same_col (hcol i hi)
  have err_step (i : ℕ) (hi : i + 1 < l) :
      err (i + 1) - err i = sqrt 2 * (l : ℝ) - ((Z (i + 1) - Z i : ℤ) : ℝ) := by
    have hd : ((a (i + 1 + l) : ℝ) - a (i + l)) - ((a (i + 1) : ℝ) - a i) = 2 * (l : ℝ) := by
      rw [show i + 1 + l = i + l + 1 by omega]
      change jump (i + l) - jump i = _
      rw [jump_law (i + l) (by omega), jump_law i (by omega), cast_add]; ring
    have hscale : (2 * (l : ℝ)) / sqrt 2 = sqrt 2 * (l : ℝ) :=
      (div_eq_iff (by positivity : (0 : ℝ) < sqrt 2).ne').mpr (by linear_combination -((l : ℝ)) * hsSq)
    have : err (i + 1) - err i =
        (((a (i + 1 + l) : ℝ) - a (i + l)) - ((a (i + 1) : ℝ) - a i)) / sqrt 2 - ((Z (i + 1) - Z i : ℤ) : ℝ) := by
      simp only [err, Z, fract, sc, cast_sub, sub_div]; ring
    rw [this, hd, hscale]
  have step_b (i : ℕ) (hi : i + 1 < l) : |sqrt 2 * (l : ℝ) - ((Z (i + 1) - Z i : ℤ) : ℝ)| < 1 / 6 := by
    rw [← err_step i hi]; have := abs_lt.mp (err_b i (by omega)); have := abs_lt.mp (err_b (i + 1) hi)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  set z := Z 1 - Z 0
  have hz : |sqrt 2 * (l : ℝ) - (z : ℝ)| < 1 / 6 := step_b 0 (by omega)
  have steps_eq (i : ℕ) (hi : i + 1 < l) : Z (i + 1) - Z i = z := by
    have := abs_lt.mp hz; have := abs_lt.mp (step_b i hi)
    have hZ : |(Z (i + 1) - Z i) - z| < (1 : ℤ) := by
      exact_mod_cast (by rw [cast_sub]; exact abs_lt.mpr ⟨by linarith, by linarith⟩ : |(((Z (i + 1) - Z i) - z : ℤ) : ℝ)| < 1)
    have := abs_lt.mp hZ; omega
  have tele (i : ℕ) (hi : i < l) : err i - err 0 = (i : ℝ) * (sqrt 2 * (l : ℝ) - (z : ℝ)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := err_step i hi; rw [steps_eq i hi] at h; rw [cast_succ]; linear_combination h + ih (by omega)
  have hlast := tele (l - 1) (by omega)
  rw [cast_sub (by omega : 1 ≤ l), cast_one] at hlast
  have hsc : |sqrt 2 * (l : ℝ) - (z : ℝ)| * ((l : ℝ) - 1) < 1 / 6 := by
    rw [mul_comm, ← abs_of_pos (by linarith : 0 < (l : ℝ) - 1), ← abs_mul, ← hlast]
    have := abs_lt.mp (err_b 0 (by omega)); have := abs_lt.mp (err_b (l - 1) (by omega))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsmall : |sqrt 2 * (l : ℝ) - (z : ℝ)| * (l : ℝ) < 1 / 3 :=
    (mul_le_mul_of_nonneg_left (by linarith : (l : ℝ) ≤ 2 * ((l : ℝ) - 1)) (abs_nonneg _)).trans_lt (by nlinarith only [hsc])
  have hs₁ : 1 < sqrt 2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs₂ : sqrt 2 < 17 / 12 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hzpos : 0 < (z : ℝ) := by linarith [(abs_lt.mp hz).2, mul_lt_mul_of_pos_right hs₁ hlpos]
  have hsum : sqrt 2 * (l : ℝ) + (z : ℝ) < 3 * (l : ℝ) := by linarith [(abs_lt.mp hz).1, mul_lt_mul_of_pos_right hs₂ hlpos]
  set D : ℤ := 2 * (l : ℤ) ^ 2 - z ^ 2
  have hD : (D : ℝ) = (sqrt 2 * (l : ℝ) - (z : ℝ)) * (sqrt 2 * (l : ℝ) + (z : ℝ)) := by
    push_cast [D]; linear_combination -((l : ℝ) ^ 2) * hsSq
  have hDlt : |(D : ℝ)| < 1 := by
    rw [hD, abs_mul, abs_of_pos (by positivity : 0 < sqrt 2 * (l : ℝ) + (z : ℝ))]
    exact (mul_le_mul_of_nonneg_left hsum.le (abs_nonneg _)).trans_lt (by nlinarith only [hsmall])
  have hD0 : D = 0 := by have := abs_lt.mp (by exact_mod_cast hDlt : |D| < (1 : ℤ)); omega
  have he : sqrt 2 * (l : ℝ) = (z : ℝ) := by
    have : (D : ℝ) = 0 := by exact_mod_cast hD0
    rw [this] at hD; exact sub_eq_zero.mp ((mul_eq_zero.mp hD.symm).resolve_right (by positivity))
  exact (irrational_sqrt_two.ne_rational z (l : ℤ)) (by push_cast; exact (eq_div_iff hlpos.ne').mpr he)
