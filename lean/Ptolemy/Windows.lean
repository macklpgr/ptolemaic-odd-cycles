import Ptolemy.Fraction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Periodic distance tables and consecutive windows

A label is a natural number. Periodicity identifies labels one circuit
apart. A window records a first label and a length, so a window may
cross the end of a circuit without special cases.
-/

noncomputable section
namespace Ptolemy
open Finset

structure Table (n : ℕ) where
  d : ℕ → ℕ → ℝ
  diag : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i
  nonneg : ∀ i j, 0 ≤ d i j
  tri : ∀ i j k, d i k ≤ d i j + d j k
  pt : ∀ i j a b, d i j * d a b ≤ d i a * d j b + d j a * d i b
  period : ∀ i j, d (i+n) j = d i j

structure Window where
  start : ℕ
  len : ℕ

namespace Window
def sum (A : Window) (f : ℕ → ℝ) := ∑ k ∈ range A.len, f (A.start+k)
def size (A : Window) : ℝ := A.len

variable (A : Window)

lemma const (c : ℝ) : A.sum (fun _ => c) = A.size*c := by simp [sum, size]
lemma add (f g : ℕ → ℝ) : A.sum (fun k => f k + g k) = A.sum f + A.sum g :=
  Finset.sum_add_distrib
lemma sub (f g : ℕ → ℝ) : A.sum (fun k => f k - g k) = A.sum f - A.sum g :=
  Finset.sum_sub_distrib _ _
lemma mul (c : ℝ) (f : ℕ → ℝ) : A.sum (fun k => c * f k) = c * A.sum f :=
  (Finset.mul_sum _ _ _).symm
lemma mul' (c : ℝ) (f : ℕ → ℝ) : A.sum (fun k => f k * c) = A.sum f * c :=
  (Finset.sum_mul _ _ _).symm
lemma mono {f g : ℕ → ℝ} (h : ∀ k < A.len, f (A.start+k) ≤ g (A.start+k)) :
    A.sum f ≤ A.sum g := Finset.sum_le_sum fun k hk => h k (mem_range.mp hk)
lemma nn {f : ℕ → ℝ} (h : ∀ k, 0 ≤ f k) : 0 ≤ A.sum f :=
  sum_nonneg fun _ _ => h _
lemma comm (B : Window) (f : ℕ → ℕ → ℝ) :
    A.sum (fun i => B.sum (f i)) = B.sum (fun j => A.sum (fun i => f i j)) := by
  unfold sum
  rw [Finset.sum_comm]

end Window

namespace Table
variable {n : ℕ} (t : Table n)

def row (i : ℕ) (A : Window) := A.sum (t.d i)
def total (A B : Window) := A.sum (fun i => t.row i B)
def W (A : Window) := t.total A A / 2
def edge (i : ℕ) := t.d i (i+1)
def walk (i k : ℕ) := (Window.mk i k).sum t.edge

lemma period' (i j : ℕ) : t.d i (j+n) = t.d i j := by
  rw [t.symm, t.period, t.symm]

lemma row_nn (i : ℕ) (A : Window) : 0 ≤ t.row i A := A.nn (t.nonneg i)
lemma total_nn (A B : Window) : 0 ≤ t.total A B := A.nn fun i => t.row_nn i B
lemma W_nn (A : Window) : 0 ≤ t.W A := div_nonneg (t.total_nn A A) (by norm_num)

lemma total_symm (A B : Window) : t.total A B = t.total B A := by
  unfold total row
  rw [Window.comm]
  congr 1
  funext j
  rw [show (fun i => t.d i j) = t.d j by funext i; exact t.symm i j]

lemma row_symm (i : ℕ) (A : Window) : A.sum (fun j => t.d j i) = t.row i A := by
  rw [show (fun j => t.d j i) = t.d i by funext j; exact t.symm j i]
  rfl

lemma row_period (i : ℕ) (A : Window) : t.row (i+n) A = t.row i A := by
  unfold row
  rw [show t.d (i+n) = t.d i by funext j; exact t.period i j]

lemma W_succ (i k : ℕ) :
    t.W ⟨i,k+1⟩ = t.W ⟨i,k⟩ + t.row (i+k) ⟨i,k⟩ := by
  have e : ∀ j, t.row j ⟨i,k+1⟩ = t.row j ⟨i,k⟩ + t.d j (i+k) :=
    fun j => sum_range_succ _ k
  have e' : t.total ⟨i,k+1⟩ ⟨i,k+1⟩ =
      (Window.mk i k).sum (fun j => t.row j ⟨i,k+1⟩) + t.row (i+k) ⟨i,k+1⟩ :=
    sum_range_succ _ k
  rw [W, W, e']
  simp only [e, t.diag, Window.add, t.row_symm, total]
  ring

lemma W_cons (i k : ℕ) :
    t.W ⟨i,k+1⟩ = t.W ⟨i+1,k⟩ + t.row i ⟨i+1,k⟩ := by
  have e : ∀ j, t.row j ⟨i,k+1⟩ = t.row j ⟨i+1,k⟩ + t.d j i := by
    intro j
    simp only [row, Window.sum, sum_range_succ' (fun x => t.d j (i+x)) k,
      Nat.add_zero, Nat.add_right_comm i 1, Nat.add_assoc]
  have e' : t.total ⟨i,k+1⟩ ⟨i,k+1⟩ =
      (Window.mk (i+1) k).sum (fun j => t.row j ⟨i,k+1⟩) + t.row i ⟨i,k+1⟩ := by
    unfold total Window.sum
    rw [sum_range_succ']
    simp [Nat.add_assoc, Nat.add_comm 1]
  rw [W, W, e']
  simp only [e, t.diag, Window.add, t.row_symm, total]
  ring

lemma full_W (i : ℕ) : t.W ⟨i,n⟩ = t.W ⟨0,n⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hr : t.row (i+n) ⟨i,n⟩ = t.row i ⟨i+1,n⟩ := by
      rw [t.row_period]
      have a := sum_range_succ (fun k => t.d i (i+k)) n
      rw [sum_range_succ'] at a
      simp [t.period', t.diag] at a
      simpa [row, Window.sum, Nat.add_assoc, Nat.add_comm 1] using a.symm
    linarith only [t.W_cons i n, t.W_succ i n, hr, ih]

lemma walk_add (i k l : ℕ) : t.walk i (k+l) = t.walk i k + t.walk (i+k) l := by
  simp only [walk, Window.sum, sum_range_add, Nat.add_assoc]

lemma chord (i k : ℕ) : t.d i (i+k) ≤ t.walk i k := by
  induction k with
  | zero => simp [walk, Window.sum, t.diag]
  | succ k ih =>
    rw [walk_add, ← Nat.add_assoc]
    have e : t.walk (i+k) 1 = t.d (i+k) (i+k+1) := by simp [walk, Window.sum, edge]
    rw [e]
    exact (t.tri _ (i+k) _).trans (add_le_add ih le_rfl)

lemma walk_all (i : ℕ) : t.walk i n = t.walk 0 n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : t.walk (i+n) 1 = t.walk i 1 := by
      simp [walk, Window.sum, edge, t.period, Nat.add_right_comm i n 1, t.period']
    have h := t.walk_add i n 1
    rw [Nat.add_comm n 1, t.walk_add] at h
    linarith only [h, ih, e]

lemma across_starts (per : t.walk 0 n = 2) (i k : ℕ) :
    (∑ j ∈ range n, t.walk (i+j) k) = 2*k := by
  induction k with
  | zero => simp [walk, Window.sum]
  | succ k ih =>
    have hw : ∀ j, t.walk (i+j) (k+1) = t.walk (i+j) k + t.edge (i+k+j) := by
      intro j
      rw [walk_add, Nat.add_right_comm i j k]
      simp [walk, Window.sum]
    simp only [hw, sum_add_distrib, ih]
    change 2*(k:ℝ) + t.walk (i+k) n = _
    rw [walk_all, per]
    push_cast
    ring

lemma row_average (per : t.walk 0 n = 2) (k : ℕ) :
    (∑ j ∈ range n, t.row (j+k) ⟨j,k⟩) ≤ (k:ℝ)*(k+1) := by
  simp only [row, Window.sum]
  rw [sum_comm]
  have step : ∀ i ∈ range k, (∑ j ∈ range n, t.d (j+k) (j+i)) ≤ 2*((k:ℝ)-i) := by
    intro i hi
    have hik := (mem_range.mp hi).le
    rw [← Nat.cast_sub hik, ← t.across_starts per i (k-i)]
    apply sum_le_sum
    intro j _
    rw [t.symm, Nat.add_comm i j]
    simpa [Nat.add_assoc, Nat.add_sub_of_le hik] using t.chord (j+i) (k-i)
  apply (sum_le_sum step).trans
  suffices (∑ i ∈ range k, 2*((k:ℝ)-i)) = (k:ℝ)*(k+1) by exact this.le
  clear step
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    have e : ∀ i : ℕ, 2*((k:ℝ)+1-i) = 2*((k:ℝ)-i) + 2 := by intro i; ring
    simp only [e, sum_add_distrib, ih, sum_const, card_range, nsmul_eq_mul]
    ring

theorem routed_average (per : t.walk 0 n = 2) (k : ℕ) :
    3*(∑ j ∈ range n, t.W ⟨j,k⟩) ≤ (k:ℝ)*(k^2-1 : ℝ) := by
  induction k with
  | zero => simp [W, total, Window.sum]
  | succ k ih =>
    simp only [W_succ, sum_add_distrib]
    push_cast
    linarith only [ih, t.row_average per k]

lemma W_period (i k : ℕ) : t.W ⟨i+n,k⟩ = t.W ⟨i,k⟩ := by
  simp only [W, total, row, Window.sum, Nat.add_right_comm i n, t.period, t.period']

theorem least (hn : 0 < n) (k : ℕ) :
    ∃ i, ∀ j, t.W ⟨i+1,k⟩ ≤ t.W ⟨j,k⟩ := by
  obtain ⟨l, _, hl⟩ := (range n).exists_min_image (fun j => t.W ⟨j,k⟩)
    (nonempty_range_iff.mpr hn.ne')
  refine ⟨l+n-1, ?_⟩
  intro j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l+n), t.W_period]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < n
    · exact hl j (mem_range.mpr hj)
    · have he := t.W_period (j-n) k
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt hj)] at he
      rw [he]
      exact ih (j-n) (by omega)

lemma minimum_bound (per : t.walk 0 n = 2) {A : Window}
    (leastA : ∀ j, t.W A ≤ t.W ⟨j,A.len⟩) :
    3*n*t.W A ≤ A.size*(A.size^2-1) := by
  have he := sum_le_sum (s := range n) (fun j _ => leastA j)
  rw [sum_const, card_range, nsmul_eq_mul] at he
  unfold Window.size
  linarith only [he, t.routed_average per A.len]

end Table
end Ptolemy
