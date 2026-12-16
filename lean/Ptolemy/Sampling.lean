import Ptolemy.Cut
import Ptolemy.Equality

/-!
# Sampling laws on individual labels

The energy is twice the ordered double sum. Diagonal terms vanish, so
this is four times the unordered sum. We first transport a probability
bound across a change of starting label, then expand laws with uniform
weights inside each of the two blocks.
-/

noncomputable section
namespace Ptolemy
open Finset

namespace Window

def applyWeight (A : Window) (w f : ℕ → ℝ) := A.sum (fun a => w a * f a)

lemma split (i k l : ℕ) (f : ℕ → ℝ) :
    (Window.mk i (k+l)).sum f = (Window.mk i k).sum f + (Window.mk (i+k) l).sum f := by
  simp only [sum, sum_range_add, Nat.add_assoc]

lemma head (i k : ℕ) (f : ℕ → ℝ) :
    (Window.mk i (k+1)).sum f = f i + (Window.mk (i+1) k).sum f := by
  rw [Nat.add_comm k 1, split]
  simp [sum]

lemma replace_first (i n : ℕ) (hn : 0 < n) (f g : ℕ → ℝ)
    (e : g i = f (i+n)) (r : ∀ k > i, k < i+n → g k = f k) :
    (Window.mk i n).sum g = (Window.mk (i+1) n).sum f := by
  have eq : (Window.mk (i+1) (n-1)).sum g = (Window.mk (i+1) (n-1)).sum f := by
    apply sum_congr rfl
    intro k hk
    have hk : k < n-1 := mem_range.mp hk
    exact r _ (by simp; omega) (by simp; omega)
  have hl : (Window.mk i n).sum g = g i + (Window.mk (i+1) (n-1)).sum g := by
    simpa [Nat.sub_add_cancel hn] using head i (n-1) g
  have hr : (Window.mk (i+1) n).sum f = (Window.mk (i+1) (n-1)).sum f + f (i+n) := by
    have h := sum_range_succ (fun k => f (i+1+k)) (n-1)
    rw [Nat.sub_add_cancel hn, show i+1+(n-1) = i+n by omega] at h
    exact h
  rw [hl, hr, eq, e, add_comm]

end Window

namespace Table
variable {n : ℕ} (t : Table n)

def energy (s : ℕ) (w : ℕ → ℝ) :=
  let A := Window.mk s n
  2 * A.applyWeight w (fun a => A.applyWeight w (t.d a))

def Caps (s : ℕ) (C : ℝ) : Prop :=
  ∀ w : ℕ → ℝ, (∀ k, 0 ≤ w k) → (Window.mk s n).sum w = 1 → t.energy s w ≤ C

lemma slide (hn : 0 < n) {s : ℕ} {u w : ℕ → ℝ} (eu : u s = w (s+n))
    (ru : ∀ k > s, k < s+n → u k = w k) : t.energy s u = t.energy (s+1) w := by
  have roweq : ∀ a, (Window.mk s n).applyWeight u (t.d a) =
      (Window.mk (s+1) n).applyWeight w (t.d a) := by
    intro a
    unfold Window.applyWeight
    apply Window.replace_first s n hn
    · rw [eu, t.period']
    · intro k hk hkn; rw [ru k hk hkn]
  simp only [energy, roweq]
  congr 1
  unfold Window.applyWeight
  apply Window.replace_first s n hn
  · simp only [eu, t.period]
  · intro k hk hkn; rw [ru k hk hkn]

lemma rotate {C : ℝ} (hn : 0 < n) (h : t.Caps 0 C) (s : ℕ) : t.Caps s C := by
  induction s with
  | zero => exact h
  | succ s ih =>
    intro w hw hs
    let u := fun a => if a = s then w (s+n) else w a
    have hu : ∀ a, 0 ≤ u a := by intro a; unfold u; split <;> exact hw _
    have eu : u s = w (s+n) := if_pos rfl
    have ru : ∀ k > s, k < s+n → u k = w k := fun k hk _ => if_neg (ne_of_gt hk)
    have eq : (Window.mk s n).sum u = 1 := (Window.replace_first s n hn w u eu ru).trans hs
    exact t.slide hn eu ru ▸ ih u hu eq

lemma rotateBack {s : ℕ} {C : ℝ} (hn : 0 < n) (h : t.Caps s C) : t.Caps 0 C := by
  induction s with
  | zero => exact h
  | succ s ih =>
    apply ih
    intro u hu hs
    let w := fun a => if a = s+n then u s else u a
    have hw : ∀ a, 0 ≤ w a := by intro a; unfold w; split <;> exact hu _
    have eu : u s = w (s+n) := (if_pos rfl).symm
    have ru : ∀ k > s, k < s+n → u k = w k := fun k _ hk => (if_neg (ne_of_lt hk)).symm
    have eq := (Window.replace_first s n hn w u eu ru).symm.trans hs
    rw [t.slide hn eu ru]
    exact h w hw eq

lemma normalize {s : ℕ} {C : ℝ} (h : t.Caps s C) (w : ℕ → ℝ) (hw : ∀ a, 0 ≤ w a)
    {z : ℝ} (mass : (Window.mk s n).sum w = z) (hz : 0 < z) : t.energy s w / z^2 ≤ C := by
  let u := fun a => z⁻¹ * w a
  have hu : ∀ a, 0 ≤ u a := fun a => mul_nonneg (inv_nonneg.mpr hz.le) (hw a)
  have hm : (Window.mk s n).sum u = 1 := by
    unfold u
    rw [Window.mul, mass, inv_mul_cancel₀ hz.ne']
  refine le_trans (le_of_eq ?_) (h u hu hm)
  have hh (a : ℕ) : (Window.mk s n).applyWeight u (t.d a) =
      z⁻¹ * (Window.mk s n).applyWeight w (t.d a) := by
    simp only [Window.applyWeight, u, mul_assoc, Window.mul]
  simp only [energy, hh]
  have step (a : ℕ) : u a * (z⁻¹ * (Window.mk s n).applyWeight w (t.d a)) =
      z⁻¹ * z⁻¹ * (w a * (Window.mk s n).applyWeight w (t.d a)) := by unfold u; ring
  unfold Window.applyWeight at step ⊢
  simp only [step, Window.mul]
  ring

end Table

namespace Cut
variable {n : ℕ} {t : Table n} (c : Cut t)

def full : Window := ⟨c.i,n⟩

lemma split (f : ℕ → ℝ) :
    c.full.sum f = f c.i + c.A.sum f + (f c.j + c.B.sum f) := by
  have e : c.m+1+c.m = n := by have := c.length; omega
  have he : (Window.mk c.j c.m).sum f = f c.j + c.B.sum f := by
    have h := Window.head c.j (c.m-1) f
    rw [Nat.sub_add_cancel (show 1 ≤ c.m by have := c.size; omega)] at h
    exact h
  have h := Window.split c.i (c.m+1) c.m f
  rw [e, Window.head c.i c.m, ← j, he] at h
  exact h

def weights (a b u v : ℝ) (k : ℕ) :=
  if k = c.i then u else if k < c.j then a else if k = c.j then v else b

lemma weighted (a b u v : ℝ) (f : ℕ → ℝ) :
    c.full.applyWeight (c.weights a b u v) f =
      u*f c.i + a*c.A.sum f + (v*f c.j + b*c.B.sum f) := by
  have hi : c.i < c.j := by unfold j; omega
  have ha : c.A.sum (fun k => c.weights a b u v k * f k) = a*c.A.sum f := by
    rw [← Window.mul]
    apply sum_congr rfl
    intro k hk
    have hk' : k < c.m := mem_range.mp hk
    change c.weights a b u v (c.i+1+k) * _ = _
    rw [weights, if_neg (by omega), if_pos (by unfold j; omega)]
  have hb : c.B.sum (fun k => c.weights a b u v k * f k) = b*c.B.sum f := by
    rw [← Window.mul]
    apply sum_congr rfl
    intro k _
    change c.weights a b u v (c.j+1+k) * _ = _
    rw [weights, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  unfold Window.applyWeight
  rw [c.split, ha, hb]
  simp [weights, hi.ne']

lemma mass (a b u v : ℝ) :
    c.full.sum (c.weights a b u v) = c.M*a + (c.M-1)*b + u + v := by
  have h := c.weighted a b u v (fun _ => 1)
  simp only [Window.applyWeight, mul_one, Window.const, c.sizeB,
    show c.A.size = c.M by rfl] at h
  linarith only [h]

lemma expand (a b u v : ℝ) (w : ℕ → ℝ)
    (hw : ∀ f, c.full.applyWeight w f = u*f c.i + a*c.A.sum f + (v*f c.j + b*c.B.sum f)) :
    t.energy c.i w = 4*c.v.pairs (c.M*a) ((c.M-1)*b) u v := by
  change 2*c.full.applyWeight w (fun k => c.full.applyWeight w (t.d k)) = _
  rw [hw]
  have he (k : ℕ) : c.full.applyWeight w (t.d k) =
      u*t.d k c.i + a*t.row k c.A + (v*t.d k c.j + b*t.row k c.B) := hw _
  simp only [he, t.diag, Window.add, Window.mul, t.row_symm, t.symm c.j c.i]
  have haa : c.A.sum (fun k => t.row k c.A) = 2*t.W c.A := by
    change t.total c.A c.A = _
    rw [Table.W]; ring
  have hbb : c.B.sum (fun k => t.row k c.B) = 2*t.W c.B := by
    change t.total c.B c.B = _
    rw [Table.W]; ring
  have hab : c.A.sum (fun k => t.row k c.B) = t.total c.A c.B := rfl
  have hba : c.B.sum (fun k => t.row k c.A) = t.total c.A c.B := t.total_symm _ _
  rw [haa, hbb, hab, hba, ← c.insideA, ← c.insideB, ← c.between,
    ← c.leftA, ← c.rightA, ← c.leftB, ← c.rightB, Block.pairs, c.dist]
  ring

lemma count : c.v.D = t.W ⟨0,n⟩ := by
  have h := c.expand 1 1 1 1 (fun _ => 1) (by
    intro f
    simp only [Window.applyWeight, one_mul, c.split])
  have he : t.energy c.i (fun _ => 1) = 4*t.W ⟨0,n⟩ := by
    rw [← t.full_W c.i]
    simp only [Table.energy, Window.applyWeight, one_mul, Table.W, Table.total, Table.row]
    ring
  rw [he, mul_one, mul_one] at h
  exact (mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) h).symm

theorem upper {C : ℝ} (hc : 0 ≤ C) (h : t.Caps 0 C) : c.v.Upper C := by
  intro A B u v ha hb hu hv
  let a := A/c.M
  let b := B/(c.M-1)
  have eA : c.M*a = A := mul_div_cancel₀ _ c.M0.ne'
  have eB : (c.M-1)*b = B := mul_div_cancel₀ _ c.M1.ne'
  have hw : ∀ k, 0 ≤ c.weights a b u v k := by
    intro k
    unfold weights
    split_ifs
    · exact hu
    · exact div_nonneg ha c.M0.le
    · exact hv
    · exact div_nonneg hb c.M1.le
  have hm := c.mass a b u v
  rw [eA, eB] at hm
  by_cases hz : 0 < A+B+u+v
  · have hn : 0 < n := by have := c.length; omega
    have he := t.normalize (t.rotate hn h c.i) _ hw hm hz
    rw [c.expand a b u v _ (c.weighted a b u v), eA, eB] at he
    exact he
  · have hz' : A+B+u+v = 0 := by linarith
    simpa [Block.Q, hz'] using hc

end Cut
end Ptolemy
