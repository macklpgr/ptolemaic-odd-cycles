import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact nonnegative arithmetic for the finite certificates

We leave fractions unreduced. This keeps kernel evaluation down to natural
addition, multiplication, subtraction and comparison. The interpretation in
the reals is total. Subtraction takes the positive part, and division by zero
has value zero. The proofs using the bounds justify every order-sensitive
division separately.
-/

namespace Ptolemy

structure Fr where
  num : ℕ
  den : ℕ
  pos : 0 < den

namespace Fr

instance (n : ℕ) : OfNat Fr n := ⟨⟨n, 1, by decide⟩⟩

instance : Add Fr := ⟨fun a b =>
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.pos b.pos⟩⟩

instance : Sub Fr := ⟨fun a b =>
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.pos b.pos⟩⟩

instance : Mul Fr := ⟨fun a b =>
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩⟩

instance : Div Fr := ⟨fun a b =>
  if h : 0 < b.num then ⟨a.num * b.den, a.den * b.num, Nat.mul_pos a.pos h⟩ else 0⟩

def below (a b : Fr) : Bool := (a.num * b.den).blt (b.num * a.den)

def smaller (a b : Fr) : Fr := if a.below b then a else b

noncomputable def val (a : Fr) : ℝ := a.num / (a.den : ℝ)

lemma nonneg (a : Fr) : 0 ≤ a.val := by unfold val; positivity

lemma den_pos (a : Fr) : 0 < (a.den : ℝ) := Nat.cast_pos.mpr a.pos

@[simp] lemma val_nat (n : ℕ) : (ofNat(n) : Fr).val = (n : ℝ) := by
  change (n : ℝ) / ((1 : ℕ) : ℝ) = _
  simp

@[simp] lemma val_add (a b : Fr) : (a + b).val = a.val + b.val := by
  change (↑(a.num * b.den + b.num * a.den) : ℝ) / ↑(a.den * b.den) = _ + _
  have := a.den_pos
  have := b.den_pos
  unfold val
  push_cast
  field_simp

@[simp] lemma val_mul (a b : Fr) : (a * b).val = a.val * b.val := by
  change (↑(a.num * b.num) : ℝ) / ↑(a.den * b.den) = _ * _
  unfold val
  push_cast
  rw [div_mul_div_comm]

@[simp] lemma val_sub (a b : Fr) : (a - b).val = max (a.val - b.val) 0 := by
  change (↑(a.num * b.den - b.num * a.den) : ℝ) / ↑(a.den * b.den) = _
  have ha := a.den_pos
  have hb := b.den_pos
  have sub : a.val - b.val =
      (↑(a.num * b.den) - ↑(b.num * a.den) : ℝ) / ↑(a.den * b.den) := by
    unfold val
    push_cast
    field_simp
  rw [sub]
  rcases le_total (b.num * a.den) (a.num * b.den) with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (by positivity)
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h)) (by positivity)

@[simp] lemma val_div (a b : Fr) : (a / b).val = a.val / b.val := by
  change (if h : 0 < b.num then
    Fr.mk (a.num * b.den) (a.den * b.num) (Nat.mul_pos a.pos h) else 0).val = _
  split
  · unfold val
    push_cast
    rw [div_eq_mul_inv (_ / _), inv_div, div_mul_div_comm]
  · have h : b.num = 0 := by omega
    rw [val_nat]
    simp [val, h]

@[simp] lemma below_iff (a b : Fr) : a.below b = true ↔ a.val < b.val := by
  rw [below, Nat.blt_eq, val, val, div_lt_div_iff₀ a.den_pos b.den_pos]
  exact_mod_cast Iff.rfl

@[simp] lemma val_smaller (a b : Fr) : (a.smaller b).val = min a.val b.val := by
  unfold smaller
  simp only [below_iff]
  split
  · rename_i h
    exact (min_eq_left h.le).symm
  · rename_i h
    exact (min_eq_right (le_of_not_gt h)).symm

end Fr
end Ptolemy
