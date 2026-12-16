import Ptolemy.Geometry
import Ptolemy.Blocks

/-!
# Cutting a normalized odd cycle at a minimum window

Starting at i, read the cycle as i, A, j, B. The two adjacent competitors
to A used here are j followed by B, and B followed by the next copy of i.
-/

noncomputable section
namespace Ptolemy

structure Cut {n : ℕ} (t : Table n) where
  m : ℕ
  i : ℕ
  size : 2 ≤ m
  length : 2*m+1 = n
  per : t.walk 0 n = 2
  least : ∀ k, t.W ⟨i+1,m⟩ ≤ t.W ⟨k,m⟩

namespace Cut
variable {n : ℕ} {t : Table n} (c : Cut t)

def M : ℝ := c.m
def j := c.i+(c.m+1)
def A : Window := ⟨c.i+1, c.m⟩
def B : Window := ⟨c.j+1, c.m-1⟩
def P := t.walk c.i (c.m+1)
def T := t.walk c.j c.m

def v : Block :=
  ⟨c.M, t.W c.A / c.M^2, t.W c.B / (c.M-1)^2, t.total c.A c.B / (c.M*(c.M-1)),
   c.P-t.d c.i c.j, c.T-t.d c.i c.j,
   t.row c.i c.A / c.M, t.row c.j c.A / c.M,
   t.row c.i c.B / (c.M-1), t.row c.j c.B / (c.M-1)⟩

lemma M2 : 2 ≤ c.M := by unfold M; exact_mod_cast c.size
lemma M0 : 0 < c.M := by linarith only [c.M2]
lemma M1 : 0 < c.M-1 := by linarith only [c.M2]
lemma sizeB : c.B.size = c.M-1 := by
  change ((c.m-1 : ℕ) : ℝ) = (c.m:ℝ)-1
  rw [Nat.cast_sub (by have := c.size; omega), Nat.cast_one]

lemma finish : c.j+c.m = c.i+n := by unfold j; have := c.length; omega

lemma sum : c.P + c.T = 2 := by
  have hn : c.m+1+c.m = n := by have := c.length; omega
  unfold P T j
  rw [← t.walk_add, hn, t.walk_all, c.per]

lemma first : t.d c.i c.j ≤ c.P := t.chord c.i (c.m+1)
lemma second : t.d c.i c.j ≤ c.T := by
  have h := t.chord c.j c.m
  rwa [c.finish, t.period', t.symm] at h

lemma dist : c.v.d = t.d c.i c.j := by
  change 1 - (c.P-t.d c.i c.j + (c.T-t.d c.i c.j))/2 = _
  linarith only [c.sum]

lemma viaA : c.v.P = c.P := by rw [Block.P, c.dist]; exact add_sub_cancel _ _
lemma viaB : c.v.T = c.T := by rw [Block.T, c.dist]; exact add_sub_cancel _ _

lemma meansA : t.row c.i c.A + t.row c.j c.A ≤ c.M*c.P := t.row_walk c.i c.m

lemma meansB : t.row c.i c.B + t.row c.j c.B ≤ (c.M-1)*c.T := by
  have e : c.m-1+1 = c.m := by have := c.size; omega
  have h := t.row_walk c.j (c.m-1)
  rw [e, c.finish, t.row_period, add_comm] at h
  rw [← c.sizeB]
  exact h

lemma path : (c.P-t.d c.i c.j)*t.W c.A ≤
    (c.M-1)*(c.M*c.P - t.row c.i c.A - t.row c.j c.A) :=
  t.path c.i c.m (by change c.P + t.d c.i c.j ≤ 2; linarith only [c.sum, c.second])

lemma average : 3*(2*c.M+1)*t.W c.A ≤ c.M*(c.M^2-1) := by
  have h := t.minimum_bound c.per (A := c.A) c.least
  have e : (n:ℝ) = 2*c.M+1 := by
    unfold M
    exact_mod_cast c.length.symm
  rw [e] at h
  exact h

lemma testZ : t.W c.A ≤ t.W c.B + t.row c.i c.B := by
  have hl := c.least (c.j+1)
  have h := t.W_succ (c.j+1) (c.m-1)
  have e : c.m-1+1 = c.m := by have := c.size; omega
  have f : c.j+1+(c.m-1) = c.i+n := by have := c.finish; have := c.size; omega
  rw [e, f, t.row_period] at h
  exact hl.trans_eq h

lemma testZ' : t.W c.A ≤ t.W c.B + t.row c.j c.B := by
  have h := t.W_cons c.j (c.m-1)
  rw [show c.m-1+1 = c.m by have := c.size; omega] at h
  exact (c.least c.j).trans_eq h

lemma insideA : c.M^2*c.v.a = t.W c.A := mul_div_cancel₀ _ (pow_ne_zero 2 c.M0.ne')
lemma insideB : (c.M-1)^2*c.v.y = t.W c.B := mul_div_cancel₀ _ (pow_ne_zero 2 c.M1.ne')
lemma between : c.M*(c.M-1)*c.v.X = t.total c.A c.B :=
  mul_div_cancel₀ _ (mul_pos c.M0 c.M1).ne'
lemma leftA : c.M*c.v.L = t.row c.i c.A := mul_div_cancel₀ _ c.M0.ne'
lemma rightA : c.M*c.v.R = t.row c.j c.A := mul_div_cancel₀ _ c.M0.ne'
lemma leftB : (c.M-1)*c.v.z = t.row c.i c.B := mul_div_cancel₀ _ c.M1.ne'
lemma rightB : (c.M-1)*c.v.Z = t.row c.j c.B := mul_div_cancel₀ _ c.M1.ne'

theorem valid : c.v.Valid := by
  have hm := c.M0
  have hm' := c.M1
  refine ⟨c.M2, ?_, ?_, ?_, ?_, div_nonneg (t.W_nn _) (sq_nonneg _), div_nonneg (t.W_nn _) (sq_nonneg _),
    div_nonneg (t.total_nn _ _) (mul_pos hm hm').le, sub_nonneg.mpr c.first,
    sub_nonneg.mpr c.second, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c.M = 2 ∨ c.M = 3 ∨ c.M = 4 ∨ c.M = 5 ∨ c.M = 6 ∨ c.M = 7 ∨ 8 ≤ c.M
    unfold M
    have h : c.m = 2 ∨ c.m = 3 ∨ c.m = 4 ∨ c.m = 5 ∨ c.m = 6 ∨ c.m = 7 ∨ 8 ≤ c.m := by
      have := c.size; omega
    exact_mod_cast h
  · change c.M^2*c.v.a ≤ (c.M-1)*c.M*((c.v.P+c.v.d)/2-c.v.L)
    rw [c.insideA, c.viaA, c.dist, mul_assoc, mul_sub c.M, c.leftA]
    exact t.end_means c.i c.m c.i (.inl rfl)
  · change c.M^2*c.v.a ≤ (c.M-1)*c.M*((c.v.P+c.v.d)/2-c.v.R)
    rw [c.insideA, c.viaA, c.dist, mul_assoc, mul_sub c.M, c.rightA]
    exact t.end_means c.i c.m c.j (.inr rfl)
  · intro h
    change c.M = 2 at h
    have hm : c.m = 2 := by unfold M at h; exact_mod_cast h
    have hB := c.insideB
    rw [h, B, hm, show 2-1 = (1:ℕ) by decide, t.one_label] at hB
    have ht := t.two_ends c.i (by rw [← hm]; exact c.least)
    have hL := c.leftA
    have hR := c.rightA
    have hA := c.insideA
    rw [h, A, hm] at hL hA
    rw [h, A, j, hm] at hR
    rw [c.viaA, P, hm]
    exact ⟨by linarith only [hB], by linarith only [hL,hA,ht.1], by linarith only [hR,hA,ht.2]⟩
  · rw [c.viaA]
    apply le_of_mul_le_mul_left _ hm
    rw [mul_add, c.leftA, c.rightA]
    exact c.meansA
  · rw [c.viaB]
    apply le_of_mul_le_mul_left _ hm'
    rw [mul_add, c.leftB, c.rightB]
    exact c.meansB
  · rw [c.dist]
    apply le_of_mul_le_mul_left _ hm'
    rw [mul_add, c.leftB, c.rightB, ← c.sizeB]
    exact t.row_triangle _ _ _
  · rw [c.dist]
    apply le_of_mul_le_mul_left _ hm
    rw [mul_sub, c.leftA, c.rightA]
    exact t.row_diff _ _ _
  · rw [c.dist, t.symm]
    apply le_of_mul_le_mul_left _ hm
    rw [mul_sub, c.rightA, c.leftA]
    exact t.row_diff _ _ _
  · change c.M*c.v.a ≤ (c.M-1)*c.v.L
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc, ← pow_two, c.insideA, mul_left_comm c.M, c.leftA]
    exact t.route _ _
  · change c.M*c.v.a ≤ (c.M-1)*c.v.R
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc, ← pow_two, c.insideA, mul_left_comm c.M, c.rightA]
    exact t.route _ _
  · rw [Block.G, c.viaA]
    change (c.P-t.d c.i c.j)*(c.M^2*c.v.a) ≤ (c.M-1)*(c.M*(c.P-c.v.L-c.v.R))
    rw [c.insideA, mul_sub c.M, mul_sub c.M, c.leftA, c.rightA]
    exact c.path
  · rw [c.dist]
    apply le_of_mul_le_mul_left _ (mul_pos hm hm')
    have h := t.pt_sum c.A c.B c.i c.j
    rw [← c.between, ← c.leftA, ← c.rightB, ← c.rightA, ← c.leftB] at h
    linarith only [h]
  · change 3*c.M*(2*c.M+1)*c.v.a ≤ c.M^2-1
    apply le_of_mul_le_mul_left _ hm
    have h := c.average
    rw [← c.insideA] at h
    linarith only [h]
  · change c.M^2*c.v.a ≤ (c.M-1)^2*c.v.y + (c.M-1)*c.v.z
    rw [c.insideA, c.insideB, c.leftB]
    exact c.testZ
  · change c.M^2*c.v.a ≤ (c.M-1)^2*c.v.y + (c.M-1)*c.v.Z
    rw [c.insideA, c.insideB, c.rightB]
    exact c.testZ'

end Cut
end Ptolemy
