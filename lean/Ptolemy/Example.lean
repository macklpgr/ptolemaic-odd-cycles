import Ptolemy.Maximum

/-!
# Cyclic lists and sharpness

The constructor accepts a finite list indexed by Fin n. Distinct labels
are free to coincide, and the ambient distance need only be a pseudometric.
The witness has one singleton followed by two constant runs of length m.
-/

noncomputable section
namespace Ptolemy

def Table.ofCycle {α : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → α) (d : α → α → ℝ)
    (diag : ∀ a, d a a = 0) (symm : ∀ a b, d a b = d b a)
    (nn : ∀ a b, 0 ≤ d a b) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (pt : ∀ a b c e, d a b*d c e ≤ d a c*d b e + d b c*d a e) : Table n where
  d i j := d (v ⟨i%n, Nat.mod_lt i hn⟩) (v ⟨j%n, Nat.mod_lt j hn⟩)
  diag _ := diag _
  symm _ _ := symm _ _
  nonneg _ _ := nn _ _
  tri _ _ _ := tri _ _ _
  pt _ _ _ _ := pt _ _ _ _
  period i j := by simp [Nat.add_mod_right]

namespace Example
inductive Site where
  | single | first | second

open Site

def dist (m : ℕ) : Site → Site → ℝ
  | single, single | first, first | second, second => 0
  | first, second | second, first => 2*(m:ℝ)+1
  | _, _ => (m:ℝ)+1

def label (m k : ℕ) := if k = 0 then single else if k ≤ m then first else second

lemma triangle (m : ℕ) (a b c : Site) : dist m a c ≤ dist m a b + dist m b c := by
  cases a <;> cases b <;> cases c <;> simp [dist] <;> linarith [Nat.cast_nonneg (α := ℝ) m]

lemma ptolemy (m : ℕ) (a b c e : Site) :
    dist m a b*dist m c e ≤ dist m a c*dist m b e + dist m b c*dist m a e := by
  cases a <;> cases b <;> cases c <;> cases e <;> simp [dist, mul_comm] <;> positivity

def table (m : ℕ) : Table (2*m+1) :=
  Table.ofCycle (by omega) (fun k => label m k.val) (dist m)
    (by intro a; cases a <;> rfl)
    (by intro a b; cases a <;> cases b <;> rfl)
    (by intro a b; cases a <;> cases b <;> simp [dist] <;> positivity)
    (triangle m) (ptolemy m)

lemma entry {m i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1) :
    (table m).d i j = dist m (label m i) (label m j) := by
  change dist m (label m (i%(2*m+1))) (label m (j%(2*m+1))) = _
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

def display (m : ℕ) (hm : 2 ≤ m) : Display (table m) where
  m := m
  i := 0
  D := (m:ℝ)+1
  X := 2*(m:ℝ)+1
  size := hm
  len := rfl
  pos := by positivity
  ratio := mul_comm _ _
  runs := by
    have a {k : ℕ} (hk : (Window.mk 1 m).In k) : k < 2*m+1 ∧ label m k = first := by
      obtain ⟨l, hl, rfl⟩ := hk
      change l < m at hl
      change 1+l < 2*m+1 ∧ label m (1+l) = first
      exact ⟨by omega, by rw [label, if_neg (by omega), if_pos (by omega)]⟩
    have b {k : ℕ} (hk : (Window.mk (m+1+1) (m-1)).In k) :
        k < 2*m+1 ∧ label m k = second := by
      obtain ⟨l, hl, rfl⟩ := hk
      change l < m-1 at hl
      change m+1+1+l < 2*m+1 ∧ label m (m+1+1+l) = second
      exact ⟨by omega, by rw [label, if_neg (by omega), if_neg (by omega)]⟩
    have h0 : 0 < 2*m+1 := by omega
    have hj : m+1 < 2*m+1 := by omega
    have e : label m (m+1) = second := by simp [label]
    simp only [Nat.zero_add]
    constructor
    · rw [entry h0 hj, e]; rfl
    · intro k hk l hl
      rw [entry (a hk).1 (a hl).1, (a hk).2, (a hl).2]; rfl
    · intro k hk l hl
      rw [entry (b hk).1 (b hl).1, (b hk).2, (b hl).2]; rfl
    · intro k hk l hl
      rw [entry (a hk).1 (b hl).1, (a hk).2, (b hl).2]; rfl
    · right
      constructor
      · intro k hk
        rw [entry h0 (a hk).1, entry hj (a hk).1, (a hk).2, e]
        exact ⟨rfl, rfl⟩
      · intro k hk
        rw [entry h0 (b hk).1, entry hj (b hk).1, (b hk).2, e]
        exact ⟨rfl, rfl⟩

end Example

/-- The coefficient cannot be decreased for any size in the stated range. -/
theorem sharp {m : ℕ} (hm : 2 ≤ m) :
    ∃ (t : Table (2*m+1)) (C : ℝ), t.Maximum C ∧ 0 < C ∧
      0 < t.walk 0 (2*m+1) ∧ t.complement = price m*C := by
  let c := Example.display m hm
  obtain ⟨C,h⟩ := (Example.table m).maximum_exists (by omega)
  have hD : 0 < c.D := c.pos
  have hX : 0 < c.X := by change 0 < 2*(m:ℝ)+1; positivity
  have hS : 0 < (Example.table m).walk 0 (2*m+1) := by rw [c.perimeter]; positivity
  have hp : (Example.table m).Pattern m := ⟨0, c.D, c.X, hD, c.ratio, c.runs⟩
  have he := ((Example.table m).equality_iff hm rfl hS h).mpr hp
  refine ⟨Example.table m, C, h, ?_, hS, he⟩
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m:ℝ)-1 := by linarith
  have hk : 0 < price m := by unfold price; positivity
  have hc : 0 < c.value := by unfold Display.value Display.radius; positivity
  have eq : price m*C = price m*c.value := he.symm.trans c.objective
  exact (mul_left_cancel₀ hk.ne' eq).symm ▸ hc

end Ptolemy
