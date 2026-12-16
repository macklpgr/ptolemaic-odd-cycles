import Ptolemy.Exclusion
import Ptolemy.Laws

/-!
# From the three comparisons to zero spread

The divisions defining r and s are used only under a > 0. In the
complementary case the base law alone forces all the remaining slacks
to vanish.
-/

namespace Ptolemy.Block

structure Positive (v : Block) : Prop extends v.NoGain where
  apos : 0 < v.a

namespace Positive
variable {v : Block} (h : v.Positive)
include h

lemma npos : 0 < v.N := mul_pos (by linarith only [h.size]) h.apos

lemma upos : 0 < v.u := by
  have hm := h.m0
  have hx := h.x0
  have ha := h.apos
  have hg := h.g0
  have hl : 0 < v.lam := by unfold lam; positivity
  by_contra! hu
  have hi : 0 < v.X + 2*v.y - 2*v.u - v.lam*(v.X-v.a-v.y) := by
    linarith only [hu, mul_nonneg (sub_nonneg.mpr h.lam1.le) h.X0, h.y0,
      mul_pos hl ha, mul_nonneg hl.le h.y0]
  linarith only [h.transfer, mul_pos (div_pos h.npos hg) hi, hu, h.b0]

lemma r0 : 0 ≤ v.r := by
  rw [r, sub_nonneg, div_le_iff₀ h.upos, one_mul]
  exact h.bu

lemma r1 : v.r ≤ 1 := by
  unfold r
  exact sub_le_self _ (div_nonneg (by linarith only [h.b0]) h.upos.le)

lemma s0 : 0 ≤ v.s := div_nonneg (sub_nonneg.mpr h.bu) h.npos.le

lemma s1 : v.s ≤ 1 := by
  rw [s, div_le_iff₀ h.npos, u]
  linarith only [h.b0, mul_nonneg h.m1.le h.y0]

lemma ps : v.p ≤ v.g*v.s := by
  rw [s, ← mul_div_assoc, le_div_iff₀ h.npos]
  have he : (v.N/v.g)*v.g = v.N := div_mul_cancel₀ _ h.g0.ne'
  linarith only [mul_le_mul_of_nonneg_right h.budget h.g0.le, mul_nonneg h.H0 h.g0.le,
    congrArg (fun z => v.p*z) he]

lemma dpos : 0 < v.d := by
  have hg : v.g ≤ 1 := sub_le_self _ h.x0.le
  have hp := h.ps.trans (mul_le_of_le_one_left h.s0 hg)
  unfold d
  linarith only [h.bu, h.u4, hp, h.s1]

lemma numerator : v.x*v.u + v.g*v.y = v.x*v.N := by
  have hm := h.m0
  rw [u, h.g_eq, x]
  field_simp
  ring

lemma ratio : v.s*(v.x*v.u + v.g*v.y) = v.r*(v.x*v.u) := by
  have hn := h.npos
  have hu := h.upos
  rw [h.numerator, s, r]
  field_simp

lemma move :
    1-v.eta+2*v.y ≤ 2*v.u + v.g*v.s + v.lam*(1-v.eta-v.a-v.y) := by
  have ht := (le_div_iff₀ (div_pos h.npos h.g0)).mpr
    (show (v.X+2*v.y-2*v.u-v.lam*(v.X-v.a-v.y))*(v.N/v.g) ≤ v.u-2*v.b by
      rw [mul_comm]; exact h.transfer)
  rw [div_div_eq_mul_div, mul_comm (v.u-2*v.b), mul_div_assoc, ← s] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left h.low (sub_nonneg.mpr h.lam1.le)]

lemma point_a : v.point.a = v.a := by
  change (v.x*v.u + v.g*v.y)/(1+v.x) = v.a
  have hm := h.m0
  rw [h.numerator, N, x]
  field_simp

lemma point_b : v.point.b = v.b := by
  change (1-v.r)*v.u/2 = v.b
  have hu := h.upos
  rw [r]
  field_simp
  ring

theorem feasible (hm8 : 8 ≤ v.m) : Feasible v.point := by
  have heta : v.point.eta = v.eta := by rw [Point.eta, h.point_a]; rfl
  have hlam : v.point.lam = v.lam := by rw [Point.lam, h.point_a]; rfl
  have hd : v.point.d = v.d := by rw [Point.d, h.point_b]; rfl
  refine ⟨h.x0, one_div_le_one_div_of_le (by norm_num) hm8, h.upos, h.u4, h.y0, h.y4 hm8, h.r0, h.r1, h.s0, h.s1, h.p0, h.ps,
    h.ratio, ?_, ?_, ?_, ?_⟩
  · rw [h.point_a]
    exact h.a_cap
  · rw [heta, hlam, h.point_a]
    exact h.move
  · rw [hd, h.point_b]
    exact h.short
  · rw [heta, hd, h.point_b, h.point_a]
    exact h.cross h.dpos

end Positive
end Ptolemy.Block
