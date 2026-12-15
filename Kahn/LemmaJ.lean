import Kahn.Poly

/-!
# The summed extension step (Lemma J of the proof)
-/

set_option linter.unusedSimpArgs false

open Polynomial

namespace Kahn

variable {d : ℕ}

lemma le_sub_iff_add_le' {p q r : ℚ[X]} : p ≼ q - r ↔ p + r ≼ q := by
  simp only [Le, coeff_sub, coeff_add, le_sub_iff_add_le]

lemma Le.of_add_right {p q r : ℚ[X]} (h : p + r ≼ q + r) : p ≼ q := fun k => by
  have := h k
  simpa [coeff_add] using this

/-- Write `m ≥ d` as `d(g+1)+s` with `s < d`. -/
lemma exists_block_decomp (hd : 0 < d) {m : ℕ} (hdm : d ≤ m) :
    ∃ g s, s < d ∧ m = d * (g + 1) + s := by
  refine ⟨m / d - 1, m % d, Nat.mod_lt _ hd, ?_⟩
  have h1 : 1 ≤ m / d := (Nat.one_le_div_iff hd).mpr hdm
  have : m / d - 1 + 1 = m / d := by omega
  rw [this]; exact (Nat.div_add_mod m d).symm

/-- The children at `m` and `m-d` against the derivative of the parent. -/
lemma step_ident (hd : 0 < d) (t m : ℕ) (hdm : d ≤ m) (hmt : m ≤ t) :
    (t - m) • Pn d (t - 1) m + (2 * m) • Pn d (t - 1) (m - d) ≼ derivative (Pn d t m) := by
  obtain ⟨g, s, hs, rfl⟩ := exists_block_decomp hd hdm
  have hD : d ≤ d * (g + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos g)
  obtain ⟨v, rfl, hsv⟩ : ∃ v, t = d * (g + 1) + v ∧ s ≤ v := ⟨t - d * (g + 1), by omega, by omega⟩
  have hA := A_pow_d hd
  have hB := B_eq hd
  have emd : d * (g + 1) + s - d = d * (g + 1) - (d - s) := by omega
  cases v with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0
    have e1 : d * (g + 1) - 1 = d * g + (d - 1) := by rw [Nat.mul_succ]; omega
    have e2 : d * (g + 1) - d = d * g + 0 := by rw [Nat.mul_succ]; omega
    have e3 : Pn d (d * (g + 1)) (d * (g + 1)) = A ^ 0 * B d ^ (g + 1) + 0 • W d (g + 1) 0 := by
      have := Pn_seg hd (g + 1) 0 0 hd
      simpa using this
    simp only [add_zero, Nat.sub_self, zero_smul, zero_add]
    rw [e1, e2, Pn_seg hd g (d - 1) 0 hd, e3]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    apply Le.of_eq
    simp only [zero_smul, add_zero, pow_zero, one_mul, derivative_pow, derivative_B,
      Nat.add_sub_cancel, C_eq_natCast, nsmul_eq_mul]
    push_cast
    ring
  | succ e =>
    have et : d * (g + 1) + (e + 1) - 1 = d * (g + 1) + e := by omega
    have etm : d * (g + 1) + (e + 1) - (d * (g + 1) + s) = e + 1 - s := by omega
    have hPmd : Pn d (d * (g + 1) + e) (d * (g + 1) + s - d) =
        A ^ e * B d ^ (g + 1) - (d - s) • (A ^ e * B d ^ g * J d) := by
      rw [emd]; exact Pn_left hd g e (d - s) (by omega) (by omega)
    have hPt : Pn d (d * (g + 1) + (e + 1)) (d * (g + 1) + s) =
        A ^ (e + 1) * B d ^ (g + 1) + s • W d (g + 1) (e + 1) := Pn_seg hd _ _ _ hs
    rw [et, etm, hPmd, hPt]
    have hder := W_der_succ hd g e
    have hw1 : min d (e + 1) ≤ e + 1 := Nat.min_le_right _ _
    have hw2 : min d (e + 1) ≤ d := Nat.min_le_left _ _
    have hw3 : s ≤ e → s ≤ min d (e + 1) := by omega
    have hw4 : s = e + 1 → min d (e + 1) = s := by omega
    generalize min d (e + 1) = w at *
    by_cases hse : s ≤ e
    · have hPm : Pn d (d * (g + 1) + e) (d * (g + 1) + s) =
          A ^ e * B d ^ (g + 1) + s • W d (g + 1) e := Pn_seg hd _ _ _ hs
      rw [hPm]
      have hsw := hw3 hse
      have hc : Nn ((s * (w - s)) • (2 * (A ^ e * B d ^ g * J d) - W d (g + 1) e)) := by
        by_cases hz : s = 0 ∨ w ≤ s
        · have : s * (w - s) = 0 := by
            rcases hz with h | h
            · simp [h]
            · simp [Nat.sub_eq_zero_of_le h]
          rw [this, zero_smul]; exact nn_zero
        · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
          exact (le_iff_nn_sub.mp (slope_upper hd g e')).nsmul _
      refine le_of_eq_add hc ?_
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp only [nsmul_eq_mul, derivative_add, derivative_mul, derivative_natCast, derivative_pow,
        derivative_A, derivative_B, hder, Nat.add_sub_cancel, C_eq_natCast, mul_one, zero_mul,
        zero_add]
      have c1 : ((e + 1 - s : ℕ) : ℚ[X]) = (e : ℚ[X]) + 1 - s := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have c2 : ((d' + 1 - s : ℕ) : ℚ[X]) = (d' : ℚ[X]) + 1 - s := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have c3 : ((e + 1 - w : ℕ) : ℚ[X]) = (e : ℚ[X]) + 1 - w := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have c4 : ((w - s : ℕ) : ℚ[X]) = (w : ℚ[X]) - s := by
        rw [Nat.cast_sub (by omega)]
      push_cast at hA hB ⊢
      rw [c1, c2, c3, c4]
      grind
    · have hs' : s = e + 1 := by omega
      have hws := hw4 hs'
      subst hws
      subst hs'
      apply Le.of_eq
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp only [nsmul_eq_mul, derivative_add, derivative_mul, derivative_natCast, derivative_pow,
        derivative_A, derivative_B, hder, Nat.add_sub_cancel, C_eq_natCast, mul_one, zero_mul,
        zero_add, Nat.sub_self, Nat.cast_zero, add_zero]
      have c2 : ((d' - e : ℕ) : ℚ[X]) = (d' : ℚ[X]) - e := by
        rw [Nat.cast_sub (by omega)]
      push_cast at hA hB ⊢
      rw [c2]
      grind

/-- Monotonicity over one block. -/
lemma Pn_step_nn (hd : 0 < d) (g v s : ℕ) (hs : s < d) (hsv : s ≤ v) :
    Nn (Pn d (d * (g + 1) + v) (d * (g + 1) + s)
      - Pn d (d * (g + 1) + v) (d * (g + 1) + s - d)) := by
  have hD : d ≤ d * (g + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos g)
  have emd : d * (g + 1) + s - d = d * (g + 1) - (d - s) := by omega
  have hPmd : Pn d (d * (g + 1) + v) (d * (g + 1) + s - d) =
      A ^ v * B d ^ (g + 1) - (d - s) • (A ^ v * B d ^ g * J d) := by
    rw [emd]; exact Pn_left hd g v (d - s) (by omega) (by omega)
  rw [Pn_seg hd (g + 1) v s hs, hPmd]
  have : A ^ v * B d ^ (g + 1) + s • W d (g + 1) v
      - (A ^ v * B d ^ (g + 1) - (d - s) • (A ^ v * B d ^ g * J d))
      = s • W d (g + 1) v + (d - s) • (A ^ v * B d ^ g * J d) := by ring
  rw [this]
  refine Nn.add ?_ ((((nn_A.pow _).mul ((nn_B d).pow g)).mul (nn_J d)).nsmul _)
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · rw [zero_smul]; exact nn_zero
  · obtain ⟨e, rfl⟩ : ∃ e, v = e + 1 := ⟨v - 1, by omega⟩
    exact (nn_W_succ hd g e).nsmul _

/-- Convexity of `P(t-1, ·)` on `[m-d, m]`, as a chord bound. -/
lemma chord (hd : 0 < d) (g v s u : ℕ) (hs : s < d) (hsv : s ≤ v) (hu : u ≤ d) :
    d • P d (d * (g + 1) + v) (((d * (g + 1) + s : ℕ) : ℤ) - (u : ℤ))
      + u • (Pn d (d * (g + 1) + v) (d * (g + 1) + s)
          - Pn d (d * (g + 1) + v) (d * (g + 1) + s - d))
      ≼ d • Pn d (d * (g + 1) + v) (d * (g + 1) + s) := by
  have hD : d ≤ d * (g + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos g)
  have emd : d * (g + 1) + s - d = d * (g + 1) - (d - s) := by omega
  have hPmd : Pn d (d * (g + 1) + v) (d * (g + 1) + s - d) =
      A ^ v * B d ^ (g + 1) - (d - s) • (A ^ v * B d ^ g * J d) := by
    rw [emd]; exact Pn_left hd g v (d - s) (by omega) (by omega)
  rw [Pn_seg hd (g + 1) v s hs, hPmd]
  have hcmp : ∀ c : ℕ, (s = 0 → c = 0) →
      c • (A ^ v * B d ^ g * J d) ≼ c • W d (g + 1) v := by
    intro c hc
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rw [hc h0, zero_smul, zero_smul]; exact Le.refl _
    · obtain ⟨e, rfl⟩ : ∃ e, v = e + 1 := ⟨v - 1, by omega⟩
      exact (slope_lower hd g e).nsmul c
  by_cases hus : u ≤ s
  · have ecast : (((d * (g + 1) + s : ℕ) : ℤ) - (u : ℤ)) = ((d * (g + 1) + (s - u) : ℕ) : ℤ) := by
      omega
    rw [ecast, P_natCast, Pn_seg hd (g + 1) v (s - u) (by omega)]
    have h := (Le.refl (d • (A ^ v * B d ^ (g + 1)) + (d * (s - u) + u * s) • W d (g + 1) v)).add
      (hcmp (u * (d - s)) (by intro h; subst h; have : u = 0 := by omega
                              simp [this]))
    refine Le.trans (Le.of_eq ?_) (h.trans (Le.of_eq ?_))
    · simp only [nsmul_eq_mul]
      push_cast [Nat.cast_sub hus, Nat.cast_sub hs.le]
      ring
    · simp only [nsmul_eq_mul]
      push_cast [Nat.cast_sub hus, Nat.cast_sub hs.le]
      ring
  · have hus' : s < u := Nat.not_le.mp hus
    have ecast : (((d * (g + 1) + s : ℕ) : ℤ) - (u : ℤ)) = ((d * (g + 1) - (u - s) : ℕ) : ℤ) := by
      omega
    rw [ecast, P_natCast, Pn_left hd g v (u - s) (by omega) (by omega)]
    have h := (Le.refl (d • (A ^ v * B d ^ (g + 1)) + (u * s) • W d (g + 1) v)).add
      (hcmp (s * (d - u)) (by intro h; simp [h]))
    refine Le.trans (Le.of_eq ?_) (h.trans (Le.of_eq ?_))
    · simp only [nsmul_eq_mul]
      push_cast [Nat.cast_sub hus'.le, Nat.cast_sub hs.le, Nat.cast_sub hu]
      ring
    · simp only [nsmul_eq_mul]
      push_cast [Nat.cast_sub hus'.le, Nat.cast_sub hs.le, Nat.cast_sub hu]
      ring

/-- Inequality (1) of the proof. -/
lemma chord_sum (hd : 0 < d) (t m : ℕ) (hdm : d ≤ m) (hmt : m < t) {ι : Type*} (S : Finset ι)
    (u : ι → ℕ) (hcard : S.card = t + m) (hu : ∀ i ∈ S, u i ≤ d)
    (hsum : 2 * d * m ≤ ∑ i ∈ S, u i) :
    (∑ i ∈ S, P d (t - 1) ((m : ℤ) - (u i : ℤ)))
      ≼ (t - m) • Pn d (t - 1) m + (2 * m) • Pn d (t - 1) (m - d) := by
  obtain ⟨g, s, hs, rfl⟩ := exists_block_decomp hd hdm
  obtain ⟨v, hv, hsv⟩ : ∃ v, t - 1 = d * (g + 1) + v ∧ s ≤ v :=
    ⟨t - 1 - d * (g + 1), by omega, by omega⟩
  rw [hv]
  have hΔ := Pn_step_nn hd g v s hs hsv
  have h1 : (∑ i ∈ S, (d • P d (d * (g + 1) + v) (((d * (g + 1) + s : ℕ) : ℤ) - (u i : ℤ))
      + u i • (Pn d (d * (g + 1) + v) (d * (g + 1) + s)
          - Pn d (d * (g + 1) + v) (d * (g + 1) + s - d))))
      ≼ ∑ _i ∈ S, d • Pn d (d * (g + 1) + v) (d * (g + 1) + s) :=
    Le.sum fun i hi => chord hd g v s (u i) hs hsv (hu i hi)
  generalize Pn d (d * (g + 1) + v) (d * (g + 1) + s) = Pm at *
  generalize Pn d (d * (g + 1) + v) (d * (g + 1) + s - d) = Pmd at *
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, Finset.sum_const, hcard] at h1
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hsum
  rw [hx] at h1
  apply le_of_nsmul_le hd
  apply Le.of_add_right (r := (2 * d * (d * (g + 1) + s) + x) • (Pm - Pmd))
  refine h1.trans ?_
  refine le_of_eq_add (hΔ.nsmul x) ?_
  simp only [nsmul_eq_mul]
  push_cast [Nat.cast_sub hmt.le]
  ring

/-- Lemma J in the range `m < d`. -/
lemma lemmaJ_small (hd : 0 < d) (t m : ℕ) (hm1 : 1 ≤ m) (hmd : m < d) (hmt : m ≤ t)
    {ι : Type*} (S : Finset ι) (u : ι → ℕ) (hcard : S.card = t + m) (hu : ∀ i ∈ S, u i ≤ d)
    (hlo : ∀ i ∈ S, u i ≤ m + (t - 1)) (hsum : 2 * d * m ≤ ∑ i ∈ S, u i) :
    (∑ i ∈ S, P d (t - 1) ((m : ℤ) - (u i : ℤ))) ≼ derivative (Pn d t m) := by
  have ht2 : 2 ≤ t := by
    by_contra hcon
    have ht1 : t = 1 := by omega
    have hm : m = 1 := by omega
    subst ht1 hm
    have h2 : ∑ i ∈ S, u i ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i hi => by simpa using hlo i hi
    rw [Finset.sum_const, hcard, smul_eq_mul] at h2
    omega
  obtain ⟨a, rfl⟩ : ∃ a, t = a + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hchild : ∀ i ∈ S, P d a ((m : ℤ) - (u i : ℤ))
      ≼ A ^ a + (m : ℚ[X]) * W d 0 a - (u i : ℚ[X]) * W d 0 a := by
    intro i hi
    by_cases him : u i ≤ m
    · have ec : ((m : ℤ) - (u i : ℤ)) = ((m - u i : ℕ) : ℤ) := by omega
      rw [ec, P_natCast, Pn_small a (by omega)]
      apply Le.of_eq
      rw [nsmul_eq_mul, Nat.cast_sub him]; ring
    · have hneg : ((m : ℤ) - (u i : ℤ)) < 0 := by omega
      have en : ((a : ℤ) + ((m : ℤ) - (u i : ℤ))).toNat = a - (u i - m) := by omega
      rw [P_neg _ hneg, en, le_sub_iff_add_le']
      have ht := tail hd a (u i - m) (by have := hu i hi; have := hlo i hi; omega)
      refine Le.trans (Le.of_eq ?_) (ht.add (Le.refl ((m : ℚ[X]) * W d 0 a)))
      rw [nsmul_eq_mul, Nat.cast_sub (by omega)]; ring
  refine (Le.sum hchild).trans ?_
  have hS : ∑ i ∈ S, (A ^ a + (m : ℚ[X]) * W d 0 a - (u i : ℚ[X]) * W d 0 a)
      = ((a + 1 + m : ℕ) : ℚ[X]) * (A ^ a + m * W d 0 a)
        - ((∑ i ∈ S, u i : ℕ) : ℚ[X]) * W d 0 a := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, ← Finset.sum_mul, nsmul_eq_mul]
    push_cast
    rfl
  rw [hS, Pn_small _ hmd]
  have hder := W_der_zero hd a
  have hw1 : min d (a + 1) ≤ a + 1 := Nat.min_le_right _ _
  have hw2 : min d (a + 1) ≤ d := Nat.min_le_left _ _
  generalize min d (a + 1) = w at *
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hsum
  obtain ⟨y, hy⟩ : ∃ y, 2 * d = w + m + y := ⟨2 * d - w - m, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, a + 1 = w + z := ⟨a + 1 - w, by omega⟩
  have hz' : a + 1 - w = z := by omega
  rw [hz'] at hder
  refine le_of_eq_add (r := (x + m * y) • W d 0 a) ((nn_W_zero d a).nsmul _) ?_
  rw [hx]
  simp only [derivative_add, derivative_pow, derivative_A, nsmul_eq_mul, derivative_mul,
    derivative_natCast, hder, Nat.add_sub_cancel, C_eq_natCast, mul_one, zero_mul, zero_add]
  have hy' : (2 : ℚ[X]) * d = w + m + y := by exact_mod_cast hy
  have hz'' : (a : ℚ[X]) + 1 = w + z := by exact_mod_cast hz
  push_cast
  grind

/-- **Lemma J**: the summed extension step. -/
theorem lemmaJ (hd : 0 < d) (t m : ℕ) (hm1 : 1 ≤ m) (hmt : m ≤ t) {ι : Type*} (S : Finset ι)
    (u : ι → ℕ) (hcard : S.card = t + m) (hu : ∀ i ∈ S, u i ≤ d)
    (hlo : ∀ i ∈ S, u i ≤ m + (t - 1)) (hsum : 2 * d * m ≤ ∑ i ∈ S, u i) :
    (∑ i ∈ S, P d (t - 1) ((m : ℤ) - (u i : ℤ))) ≼ derivative (P d t (m : ℤ)) := by
  rw [P_natCast]
  by_cases hmd : m < d
  · exact lemmaJ_small hd t m hm1 hmd hmt S u hcard hu hlo hsum
  · have hdm : d ≤ m := Nat.not_lt.mp hmd
    rcases Nat.lt_or_eq_of_le hmt with hlt | rfl
    · exact (chord_sum hd t m hdm hlt S u hcard hu hsum).trans (step_ident hd t m hdm hmt)
    · have hall : ∀ i ∈ S, u i = d := by
        by_contra hcon
        push Not at hcon
        obtain ⟨j, hj, hjd⟩ := hcon
        have hlt : ∑ i ∈ S, u i < ∑ _i ∈ S, d :=
          Finset.sum_lt_sum hu ⟨j, hj, lt_of_le_of_ne (hu j hj) hjd⟩
        rw [Finset.sum_const, hcard, smul_eq_mul] at hlt
        nlinarith
      have hS : ∑ i ∈ S, P d (m - 1) ((m : ℤ) - (u i : ℤ)) = (2 * m) • Pn d (m - 1) (m - d) := by
        have ei : ((m : ℤ) - (d : ℤ)) = ((m - d : ℕ) : ℤ) := by omega
        rw [Finset.sum_congr rfl (fun i hi => by rw [hall i hi, ei, P_natCast]), Finset.sum_const,
          hcard]
        congr 1; omega
      rw [hS]
      have := step_ident hd m m hdm le_rfl
      simpa using this

end Kahn
