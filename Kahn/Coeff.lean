import Mathlib

/-!
# Coefficientwise order on `ℚ[X]` and formal integration
-/

open Polynomial

namespace Kahn

/-- All coefficients are nonnegative. -/
def Nn (p : ℚ[X]) : Prop := ∀ k, 0 ≤ p.coeff k

/-- Coefficientwise order. -/
def Le (p q : ℚ[X]) : Prop := ∀ k, p.coeff k ≤ q.coeff k

@[inherit_doc] scoped infix:50 " ≼ " => Le

lemma le_iff_nn_sub {p q : ℚ[X]} : p ≼ q ↔ Nn (q - p) := by
  simp [Le, Nn]

lemma Le.refl (p : ℚ[X]) : p ≼ p := fun _ => le_rfl

lemma Le.of_eq {p q : ℚ[X]} (h : p = q) : p ≼ q := h ▸ Le.refl p

lemma Le.trans {p q r : ℚ[X]} (h₁ : p ≼ q) (h₂ : q ≼ r) : p ≼ r :=
  fun k => (h₁ k).trans (h₂ k)

lemma Le.add {p q r s : ℚ[X]} (h₁ : p ≼ q) (h₂ : r ≼ s) : p + r ≼ q + s := fun k => by
  simpa [coeff_add] using add_le_add (h₁ k) (h₂ k)

lemma Le.sum {ι : Type*} {s : Finset ι} {f g : ι → ℚ[X]} (h : ∀ i ∈ s, f i ≼ g i) :
    (∑ i ∈ s, f i) ≼ ∑ i ∈ s, g i := fun k => by
  simpa [finsetSum_coeff] using Finset.sum_le_sum fun i hi => h i hi k

lemma nn_zero : Nn 0 := fun k => by simp

lemma nn_one : Nn 1 := fun k => by
  rw [coeff_one]; split_ifs <;> norm_num

lemma nn_X : Nn X := fun k => by
  rw [coeff_X]; split_ifs <;> norm_num

lemma nn_C {c : ℚ} (h : 0 ≤ c) : Nn (C c) := fun k => by
  rw [coeff_C]; split_ifs <;> simp [h]

lemma nn_natCast (n : ℕ) : Nn (n : ℚ[X]) := by
  rw [← C_eq_natCast]; exact nn_C (Nat.cast_nonneg n)

lemma Nn.add {p q : ℚ[X]} (hp : Nn p) (hq : Nn q) : Nn (p + q) := fun k => by
  simpa [coeff_add] using add_nonneg (hp k) (hq k)

lemma Nn.mul {p q : ℚ[X]} (hp : Nn p) (hq : Nn q) : Nn (p * q) := fun k => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma Nn.pow {p : ℚ[X]} (hp : Nn p) (n : ℕ) : Nn (p ^ n) := by
  induction n with
  | zero => simpa using nn_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

lemma Nn.nsmul {p : ℚ[X]} (hp : Nn p) (n : ℕ) : Nn (n • p) := by
  rw [nsmul_eq_mul]; exact (nn_natCast n).mul hp

lemma Nn.sum {ι : Type*} {s : Finset ι} {f : ι → ℚ[X]} (h : ∀ i ∈ s, Nn (f i)) :
    Nn (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]; exact Finset.sum_nonneg fun i hi => h i hi k

lemma Nn.le_add_left {p q : ℚ[X]} (hq : Nn q) : p ≼ p + q := by
  rw [le_iff_nn_sub]; simpa using hq

lemma Le.nn {p : ℚ[X]} (h : 0 ≼ p) : Nn p := fun k => by simpa using h k

lemma Nn.zero_le {p : ℚ[X]} (h : Nn p) : 0 ≼ p := fun k => by simpa using h k

/-- `p ≼ q` as soon as `q = p + r` with `r` nonnegative. -/
lemma le_of_eq_add {p q r : ℚ[X]} (hr : Nn r) (h : q = p + r) : p ≼ q :=
  h ▸ hr.le_add_left

lemma Le.mul_nn {p q r : ℚ[X]} (h : p ≼ q) (hr : Nn r) : p * r ≼ q * r := by
  rw [le_iff_nn_sub] at h ⊢
  rw [← sub_mul]; exact h.mul hr

lemma coeff_nsmul' (n : ℕ) (p : ℚ[X]) (k : ℕ) : (n • p).coeff k = n * p.coeff k := by
  rw [nsmul_eq_mul, ← C_eq_natCast, coeff_C_mul]

lemma Le.nsmul {p q : ℚ[X]} (h : p ≼ q) (n : ℕ) : n • p ≼ n • q := fun k => by
  rw [coeff_nsmul', coeff_nsmul']
  exact mul_le_mul_of_nonneg_left (h k) (Nat.cast_nonneg n)

/-- Cancel a positive natural scalar. -/
lemma le_of_nsmul_le {p q : ℚ[X]} {n : ℕ} (hn : 0 < n) (h : n • p ≼ n • q) : p ≼ q := fun k => by
  have := h k
  rw [coeff_nsmul', coeff_nsmul'] at this
  exact le_of_mul_le_mul_left this (Nat.cast_pos.mpr hn)

/-- Integration: a coefficientwise inequality of derivatives and constant terms lifts. -/
lemma le_of_derivative_le {p q : ℚ[X]} (h : derivative p ≼ derivative q)
    (h0 : p.coeff 0 ≤ q.coeff 0) : p ≼ q := by
  intro k
  cases k with
  | zero => exact h0
  | succ k =>
    have := h k
    rw [coeff_derivative, coeff_derivative] at this
    have hk : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    exact le_of_mul_le_mul_right this hk

lemma nn_of_derivative_nn {p : ℚ[X]} (h : Nn (derivative p)) (h0 : 0 ≤ p.coeff 0) : Nn p := by
  apply Le.nn
  apply le_of_derivative_le
  · simpa using h.zero_le
  · simpa using h0

/-- Formal integration from zero. -/
noncomputable def integ (p : ℚ[X]) : ℚ[X] :=
  ∑ n ∈ p.support, monomial (n + 1) (p.coeff n / (n + 1))

@[simp] lemma derivative_integ (p : ℚ[X]) : derivative (integ p) = p := by
  unfold integ
  rw [map_sum]
  conv_rhs => rw [p.as_sum_support]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_monomial]
  congr 1
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

@[simp] lemma integ_coeff_zero (p : ℚ[X]) : (integ p).coeff 0 = 0 := by
  unfold integ
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero fun n _ => by simp [coeff_monomial]

end Kahn
