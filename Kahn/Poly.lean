import Kahn.Coeff

/-!
# The residual polynomial `P(t,m)` and its slopes (sections D and L of the proof)
-/

set_option linter.unusedSimpArgs false

open Polynomial

namespace Kahn

/-- `A = 1 + x`. -/
noncomputable def A : ℚ[X] := 1 + X

/-- `B = 2A^d - 1`, the independence polynomial of one block `K_{d,d}`. -/
noncomputable def B (d : ℕ) : ℚ[X] := 2 * A ^ d - 1

/-- `J = (A^d - 1)/d`. -/
noncomputable def J (d : ℕ) : ℚ[X] := C (1 / (d : ℚ)) * (A ^ d - 1)

variable {d : ℕ}

lemma nn_A : Nn A := nn_one.add nn_X

@[simp] lemma derivative_A : derivative A = 1 := by simp [A]

lemma Nn.derivative {p : ℚ[X]} (hp : Nn p) : Nn (derivative p) := fun k => by
  rw [coeff_derivative]
  exact mul_nonneg (hp _) (by positivity)

lemma nn_A_pow_sub_one (n : ℕ) : Nn (A ^ n - 1) := by
  induction n with
  | zero => simpa using nn_zero
  | succ n ih =>
    have : A ^ (n + 1) - 1 = (A ^ n - 1) * A + X := by simp only [A]; ring
    rw [this]; exact (ih.mul nn_A).add nn_X

lemma nn_J (d : ℕ) : Nn (J d) := (nn_C (by positivity)).mul (nn_A_pow_sub_one d)

lemma d_mul_J (hd : 0 < d) : (d : ℚ[X]) * J d = A ^ d - 1 := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold J
  rw [← mul_assoc, ← C_eq_natCast, ← C_mul, mul_one_div_cancel hd', C_1, one_mul]

lemma A_pow_d (hd : 0 < d) : A ^ d = 1 + d * J d := by
  rw [d_mul_J hd]; ring

lemma B_eq (hd : 0 < d) : B d = 1 + 2 * d * J d := by
  unfold B; rw [mul_assoc, d_mul_J hd]; ring

lemma nn_B (d : ℕ) : Nn (B d) := by
  have : B d = 1 + 2 * (A ^ d - 1) := by unfold B; ring
  rw [this]
  exact nn_one.add (((nn_natCast 2).mul (nn_A_pow_sub_one d)))

lemma natCast_ne_zero' {n : ℕ} (hn : 0 < n) : (n : ℚ[X]) ≠ 0 := by
  exact_mod_cast hn.ne'

lemma derivative_J (d' : ℕ) : derivative (J (d' + 1)) = A ^ d' := by
  have h := congrArg derivative (d_mul_J (Nat.succ_pos d'))
  rw [derivative_natCast_mul] at h
  simp only [derivative_sub, derivative_pow, derivative_A, derivative_one, sub_zero, mul_one,
    Nat.add_sub_cancel] at h
  rw [C_eq_natCast] at h
  exact mul_left_cancel₀ (natCast_ne_zero' (Nat.succ_pos d')) h

lemma derivative_B (d' : ℕ) : derivative (B (d' + 1)) = 2 * ((d' + 1 : ℕ) : ℚ[X]) * A ^ d' := by
  unfold B
  simp only [derivative_sub, derivative_mul, derivative_pow, derivative_A, derivative_one, sub_zero,
    mul_one, Nat.add_sub_cancel, C_eq_natCast, derivative_ofNat, zero_mul, zero_add]
  ring

@[simp] lemma A_pow_coeff_zero (n : ℕ) : (A ^ n).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero, A]

@[simp] lemma J_coeff_zero (d : ℕ) : (J d).coeff 0 = 0 := by
  simp [coeff_zero_eq_eval_zero, J, A]

@[simp] lemma B_coeff_zero (d : ℕ) : (B d).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero, B, A]; norm_num

@[simp] lemma B_pow_coeff_zero (d n : ℕ) : (B d ^ n).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero, B, A]; norm_num

/-- The slope `W_{h,v}`. -/
noncomputable def W (d h v : ℕ) : ℚ[X] :=
  if d ≤ v then A ^ (v - d) * B d ^ h * J d
  else if h = 0 then C (1 / (v : ℚ)) * (A ^ v - 1)
  else integ (A ^ (v - 1) * B d ^ (h - 1) * (1 + ((2 * (d * h + v) : ℕ) : ℚ[X]) * J d))

lemma W_full (h f : ℕ) : W d h (d + f) = A ^ f * B d ^ h * J d := by
  simp [W]

lemma W_short_zero {v : ℕ} (hv : v < d) : W d 0 v = C (1 / (v : ℚ)) * (A ^ v - 1) := by
  simp [W, Nat.not_le.mpr hv]

lemma W_short_succ {v : ℕ} (hv : v < d) (g : ℕ) :
    W d (g + 1) v =
      integ (A ^ (v - 1) * B d ^ g * (1 + ((2 * (d * (g + 1) + v) : ℕ) : ℚ[X]) * J d)) := by
  simp [W, Nat.not_le.mpr hv]

@[simp] lemma W_coeff_zero (d h v : ℕ) : (W d h v).coeff 0 = 0 := by
  unfold W
  split_ifs
  · simp [mul_coeff_zero]
  · simp [coeff_zero_eq_eval_zero, A]
  · simp

/-! ### Slope bounds `L ≼ W ≼ 2L` -/

lemma slope_lower (hd : 0 < d) (g e : ℕ) :
    A ^ (e + 1) * B d ^ g * J d ≼ W d (g + 1) (e + 1) := by
  have hA := A_pow_d hd
  have hB := B_eq hd
  by_cases hv : d ≤ e + 1
  · obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hv
    rw [hf, W_full]
    refine le_of_eq_add (r := d * A ^ f * B d ^ g * J d ^ 2) ?_ ?_
    · exact (((nn_natCast d).mul (nn_A.pow f)).mul ((nn_B d).pow g)).mul ((nn_J d).pow 2)
    · grind
  · have hv' : e + 1 < d := Nat.not_le.mp hv
    rw [W_short_succ hv']
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    apply le_of_derivative_le
    · rw [derivative_integ]
      cases g with
      | zero =>
        refine le_of_eq_add (r := ((d' + 1 + e + 1 : ℕ) : ℚ[X]) * A ^ e * J (d' + 1)) ?_ ?_
        · exact ((nn_natCast _).mul (nn_A.pow e)).mul (nn_J _)
        · simp only [derivative_mul, derivative_pow, derivative_A, derivative_J, derivative_B,
            Nat.add_sub_cancel, C_eq_natCast, pow_zero, mul_one, zero_add]
          push_cast at hA hB ⊢
          grind
      | succ g' =>
        refine le_of_eq_add (r := ((d' + 1 + e + 1 : ℕ) : ℚ[X]) * A ^ e * B (d' + 1) ^ (g' + 1)
            * J (d' + 1) + ((2 * (d' + 1) ^ 2 * (g' + 1) : ℕ) : ℚ[X]) * A ^ e * B (d' + 1) ^ g'
              * J (d' + 1) ^ 2) ?_ ?_
        · exact ((((nn_natCast _).mul (nn_A.pow e)).mul ((nn_B _).pow _)).mul (nn_J _)).add
            ((((nn_natCast _).mul (nn_A.pow e)).mul ((nn_B _).pow _)).mul ((nn_J _).pow 2))
        · simp only [derivative_mul, derivative_pow, derivative_A, derivative_J, derivative_B,
            Nat.add_sub_cancel, C_eq_natCast, mul_one]
          push_cast at hA hB ⊢
          grind
    · simp [mul_coeff_zero]

lemma slope_upper (hd : 0 < d) (g e : ℕ) :
    W d (g + 1) (e + 1) ≼ 2 * (A ^ (e + 1) * B d ^ g * J d) := by
  have hA := A_pow_d hd
  have hB := B_eq hd
  by_cases hv : d ≤ e + 1
  · obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hv
    rw [hf, W_full]
    refine le_of_eq_add (r := A ^ f * B d ^ g * J d) ?_ ?_
    · exact ((nn_A.pow f).mul ((nn_B d).pow g)).mul (nn_J d)
    · grind
  · have hv' : e + 1 < d := Nat.not_le.mp hv
    rw [W_short_succ hv']
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    apply le_of_derivative_le
    · rw [derivative_integ]
      cases g with
      | zero =>
        refine le_of_eq_add (r := A ^ e) (nn_A.pow e) ?_
        simp only [derivative_mul, derivative_pow, derivative_A, derivative_J, derivative_B,
          Nat.add_sub_cancel, C_eq_natCast, pow_zero, mul_one, zero_add, derivative_ofNat,
          zero_mul]
        push_cast at hA hB ⊢
        grind
      | succ g' =>
        refine le_of_eq_add (r := A ^ e * B (d' + 1) ^ (g' + 1)
            + ((2 * (d' + 1) * (g' + 1) : ℕ) : ℚ[X]) * A ^ e * B (d' + 1) ^ g' * J (d' + 1)) ?_ ?_
        · exact ((nn_A.pow e).mul ((nn_B _).pow _)).add
            ((((nn_natCast _).mul (nn_A.pow e)).mul ((nn_B _).pow _)).mul (nn_J _))
        · simp only [derivative_mul, derivative_pow, derivative_A, derivative_J, derivative_B,
            Nat.add_sub_cancel, C_eq_natCast, mul_one, derivative_ofNat, zero_mul, zero_add]
          push_cast at hA hB ⊢
          grind
    · simp [mul_coeff_zero]


lemma nn_W_succ (hd : 0 < d) (g e : ℕ) : Nn (W d (g + 1) (e + 1)) :=
  (Le.trans (((nn_A.pow _).mul ((nn_B d).pow g)).mul (nn_J d)).zero_le (slope_lower hd g e)).nn

lemma nn_W_zero (d a : ℕ) : Nn (W d 0 a) := by
  unfold W
  split_ifs with h1 h2
  · exact ((nn_A.pow _).mul ((nn_B d).pow _)).mul (nn_J d)
  · exact (nn_C (by positivity)).mul (nn_A_pow_sub_one a)
  · exact absurd rfl h2

/-! ### Derivative identities for the slopes -/

lemma W_der_zero (hd : 0 < d) (a : ℕ) :
    derivative (W d 0 (a + 1)) = A ^ a + (a + 1 - min d (a + 1)) • W d 0 a := by
  by_cases hv : d ≤ a + 1
  · obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hv
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have ha : a = d' + f := by omega
    subst ha
    have hmin : min (d' + 1) (d' + 1 + f) = d' + 1 := by omega
    have e0 : d' + 1 + f - (d' + 1) = f := by omega
    rw [hf, W_full, hmin, e0]
    cases f with
    | zero =>
      simp only [derivative_mul, derivative_pow, derivative_A, derivative_J, pow_zero, mul_one,
        one_mul, derivative_one, zero_mul, zero_add, add_zero, Nat.sub_self, zero_smul]
    | succ f' =>
      have e1 : d' + (f' + 1) = d' + 1 + f' := by omega
      rw [e1, W_full]
      simp only [derivative_mul, derivative_pow, derivative_A, derivative_J, pow_zero, mul_one,
        Nat.add_sub_cancel, C_eq_natCast, derivative_one, mul_zero, add_zero, nsmul_eq_mul]
      push_cast
      ring
  · have hv' : a + 1 < d := Nat.not_le.mp hv
    have hmin : min d (a + 1) = a + 1 := by omega
    rw [W_short_zero hv', hmin]
    have ha : ((a + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_pow,
      derivative_A, derivative_one, sub_zero, mul_one, Nat.add_sub_cancel, Nat.sub_self,
      zero_smul, add_zero]
    rw [← mul_assoc, ← C_mul, one_div_mul_cancel ha, C_1, one_mul]

lemma W_der_succ (hd : 0 < d) (g e : ℕ) :
    derivative (W d (g + 1) (e + 1)) =
      A ^ e * B d ^ g * (1 + ((2 * (d * (g + 1) + min d (e + 1)) : ℕ) : ℚ[X]) * J d)
        + (e + 1 - min d (e + 1)) • W d (g + 1) e := by
  have hB := B_eq hd
  by_cases hv : d ≤ e + 1
  · obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hv
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have he : e = d' + f := by omega
    subst he
    have hmin : min (d' + 1) (d' + 1 + f) = d' + 1 := by omega
    have e0 : d' + 1 + f - (d' + 1) = f := by omega
    rw [hf, W_full, hmin, e0]
    cases f with
    | zero =>
      simp only [derivative_mul, derivative_pow, derivative_A, derivative_J, derivative_B,
        pow_zero, mul_one, one_mul, derivative_one, zero_mul, zero_add, add_zero, Nat.sub_self,
        zero_smul, Nat.add_sub_cancel, C_eq_natCast]
      push_cast at hB ⊢
      grind
    | succ f' =>
      have e1 : d' + (f' + 1) = d' + 1 + f' := by omega
      rw [e1, W_full]
      simp only [derivative_mul, derivative_pow, derivative_A, derivative_J, derivative_B,
        mul_one, Nat.add_sub_cancel, C_eq_natCast, nsmul_eq_mul]
      push_cast at hB ⊢
      grind
  · have hv' : e + 1 < d := Nat.not_le.mp hv
    have hmin : min d (e + 1) = e + 1 := by omega
    rw [W_short_succ hv', hmin, derivative_integ]
    simp

/-! ### The negative tail -/

lemma tail_core (j k : ℕ) : j • (A ^ (j + k) - 1) ≼ (j + k) • (A ^ (j + k) - A ^ k) := by
  cases k with
  | zero => simpa using Le.refl _
  | succ k' =>
    apply le_of_derivative_le
    · refine le_of_eq_add
        (r := ((j + (k' + 1) : ℕ) : ℚ[X]) * ((k' + 1 : ℕ) : ℚ[X]) * A ^ k' * (A ^ j - 1)) ?_ ?_
      · exact (((nn_natCast _).mul (nn_natCast _)).mul (nn_A.pow _)).mul (nn_A_pow_sub_one j)
      · have e1 : j + (k' + 1) - 1 = j + k' := by omega
        simp only [nsmul_eq_mul, derivative_mul, derivative_natCast, zero_mul, zero_add,
          derivative_sub, derivative_pow, derivative_A, derivative_one, sub_zero, mul_one,
          Nat.add_sub_cancel, C_eq_natCast, e1]
        push_cast
        ring
    · simp [coeff_nsmul']

lemma tail_aux (j k f : ℕ) (Wp : ℚ[X]) (hjk : 0 < j + k)
    (hW : ((j + k : ℕ) : ℚ[X]) * Wp = A ^ f * (A ^ (j + k) - 1)) :
    A ^ (k + f) + j • Wp ≼ A ^ (j + k + f) := by
  apply le_of_nsmul_le hjk
  have h := ((tail_core j k).mul_nn (nn_A.pow f)).add (Le.refl ((j + k) • A ^ (k + f)))
  refine Le.trans (Le.of_eq ?_) (h.trans (Le.of_eq ?_))
  · simp only [nsmul_eq_mul] at *
    push_cast at hW ⊢
    grind
  · simp only [nsmul_eq_mul]
    push_cast
    ring

lemma W_zero_scaled (hd : 0 < d) (c f : ℕ) (hc : c = min d (c + f)) :
    (c : ℚ[X]) * W d 0 (c + f) = A ^ f * (A ^ c - 1) := by
  by_cases hv : d ≤ c + f
  · have hcd : c = d := by omega
    subst hcd
    rw [W_full, pow_zero, mul_one, ← d_mul_J hd]; ring
  · have hv' : c + f < d := Nat.not_le.mp hv
    have hf : f = 0 := by omega
    subst hf
    rw [Nat.add_zero] at hv' ⊢
    rw [W_short_zero hv', pow_zero, one_mul]
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · simp
    · have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc0.ne'
      rw [← mul_assoc, ← C_eq_natCast, ← C_mul, mul_one_div_cancel hc', C_1, one_mul]

/-- The tail inequality `A^(a-j) ≼ A^a - j W_{0,a}` for `j ≤ min(a,d)`. -/
lemma tail (hd : 0 < d) (a j : ℕ) (hj : j ≤ min d a) :
    A ^ (a - j) + j • W d 0 a ≼ A ^ a := by
  rcases Nat.eq_zero_or_pos (min d a) with h0 | hpos
  · have : j = 0 := by omega
    subst this; simpa using Le.refl _
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le (Nat.min_le_right d a)
    have ha : a = j + k + f := by omega
    have h := tail_aux j k f (W d 0 (j + k + f)) (by omega)
      (W_zero_scaled hd (j + k) f (by omega))
    have e : a - j = k + f := by omega
    rw [e, ha]; exact h

/-! ### The residual polynomial -/

/-- `P(t,m)` for `m ≥ 0`. -/
noncomputable def Pn (d t m : ℕ) : ℚ[X] :=
  A ^ (t - d * (m / d)) * B d ^ (m / d) + (m % d) • W d (m / d) (t - d * (m / d))

/-- The residual polynomial `P(t,m)`. -/
noncomputable def P (d t : ℕ) (m : ℤ) : ℚ[X] :=
  if m < 0 then A ^ ((t : ℤ) + m).toNat else Pn d t m.toNat

lemma P_natCast (t m : ℕ) : P d t (m : ℤ) = Pn d t m := by simp [P]

lemma P_neg (t : ℕ) {m : ℤ} (hm : m < 0) : P d t m = A ^ ((t : ℤ) + m).toNat := by simp [P, hm]

lemma Pn_seg (hd : 0 < d) (h v s : ℕ) (hs : s < d) :
    Pn d (d * h + v) (d * h + s) = A ^ v * B d ^ h + s • W d h v := by
  have h1 : (d * h + s) / d = h := by
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hs, add_zero]
  have h2 : (d * h + s) % d = s := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  unfold Pn
  rw [h1, h2, Nat.add_sub_cancel_left]

lemma Pn_small (t : ℕ) {m : ℕ} (hm : m < d) : Pn d t m = A ^ t + m • W d 0 t := by
  unfold Pn
  simp [Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm]

lemma Pn_left (hd : 0 < d) (g v k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ d) :
    Pn d (d * (g + 1) + v) (d * (g + 1) - k) =
      A ^ v * B d ^ (g + 1) - k • (A ^ v * B d ^ g * J d) := by
  have hA := A_pow_d hd
  have hB := B_eq hd
  have e1 : d * (g + 1) + v = d * g + (d + v) := by ring
  have e2 : d * (g + 1) - k = d * g + (d - k) := by rw [Nat.mul_succ]; omega
  rw [e1, e2, Pn_seg hd g (d + v) (d - k) (by omega), W_full]
  simp only [nsmul_eq_mul]
  rw [Nat.cast_sub hk]
  grind

lemma Pn_coeff_zero (d t m : ℕ) : (Pn d t m).coeff 0 = 1 := by
  unfold Pn
  simp [mul_coeff_zero, coeff_nsmul']

lemma P_coeff_zero (d t : ℕ) (m : ℤ) : (P d t m).coeff 0 = 1 := by
  unfold P
  split_ifs
  · simp
  · exact Pn_coeff_zero _ _ _

end Kahn
