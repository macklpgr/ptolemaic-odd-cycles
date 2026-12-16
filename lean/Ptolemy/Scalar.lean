import Ptolemy.Fraction

/-!
# Real variables after the two cross-distance estimates

The intended substitution is x = 1/m, r = 1 - 2b/u, s = ru/N.
All the arguments below allow arbitrary real x in (0,1/8].
-/

noncomputable section
namespace Ptolemy

structure Point where
  x : ℝ
  u : ℝ
  y : ℝ
  r : ℝ
  s : ℝ
  p : ℝ

def cost (x : ℝ) := x * (1 + x) / (4 + 5*x)

namespace Point
variable (w : Point)
def g := 1 - w.x
def rho := 1 - w.x * w.x
def a := (w.x * w.u + w.g * w.y) / (1 + w.x)
def lam := w.a * (1 + w.x) / (w.g * w.g)
def eta := w.a / w.g + w.g * w.y + cost w.x
def t := w.u / w.rho
def b := (1 - w.r) * w.u / 2
def d := 1 - (w.p + w.b) / 2
end Point

/-- Scalar consequences required in the case of positive spread. -/
structure Feasible (w : Point) : Prop where
  x0 : 0 < w.x
  x8 : w.x ≤ 1/8
  u0 : 0 < w.u
  u4 : w.u ≤ 4/7
  y0 : 0 ≤ w.y
  y4 : w.y ≤ 1/4
  r0 : 0 ≤ w.r
  r1 : w.r ≤ 1
  s0 : 0 ≤ w.s
  s1 : w.s ≤ 1
  p0 : 0 ≤ w.p
  ps : w.p ≤ w.g * w.s
  ratio : w.s * (w.x * w.u + w.g * w.y) = w.r * (w.x * w.u)
  average : w.a ≤ w.rho / (3 * (2 + w.x))
  move : 1 - w.eta + 2*w.y ≤ 2*w.u + w.g*w.s + w.lam * (1 - w.eta - w.a - w.y)
  short : 2*w.t ≤ w.d + w.b
  cross : w.t - w.b/2 * (1 + w.p/w.d) +
    max (w.a/w.g - w.p/2) 0 * (1 - (2*w.t - w.b)/w.d) ≤ w.eta

lemma cost_mono {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) : cost x ≤ cost z := by
  have hz := hx.trans hxz
  unfold cost
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_nonneg (sub_nonneg.mpr hxz)
    (show 0 ≤ 4 + 4*x + 4*z + 5*x*z by positivity)
  linarith only [h]

namespace Feasible
variable {w : Point} (h : Feasible w)
include h

lemma g0 : 0 < w.g := by unfold Point.g; linarith only [h.x8]

lemma g1 : w.g ≤ 1 := by unfold Point.g; linarith only [h.x0]

lemma rho0 : 0 < w.rho := by
  unfold Point.rho
  nlinarith only [h.x0, h.x8]

lemma u_le_t : w.u ≤ w.t := by
  rw [Point.t, le_div_iff₀ h.rho0]
  unfold Point.rho
  nlinarith only [mul_nonneg h.u0.le (mul_self_nonneg w.x)]

lemma a0 : 0 ≤ w.a := by
  have := h.x0
  have := h.u0
  have := h.g0
  have := h.y0
  unfold Point.a
  positivity

lemma lam0 : 0 ≤ w.lam := by
  have := h.a0
  have := h.x0
  have := h.g0
  unfold Point.lam
  positivity

lemma eta0 : 0 ≤ w.eta := by
  have := h.a0
  have := h.x0
  have := h.g0
  have := h.y0
  unfold Point.eta cost
  positivity

lemma sr : w.s ≤ w.r := by
  apply le_of_mul_le_mul_right _ (mul_pos h.x0 h.u0)
  linarith only [h.ratio, mul_nonneg h.s0 (mul_nonneg h.g0.le h.y0)]

lemma b0 : 0 ≤ w.b := div_nonneg (mul_nonneg (sub_nonneg.mpr h.r1) h.u0.le) (by norm_num)

lemma bs : w.b ≤ (1 - w.s)*w.u/2 := by
  unfold Point.b
  have := h.u0
  gcongr
  exact h.sr

lemma bt : w.b ≤ 2*w.t := by
  unfold Point.b
  linarith only [h.u0, h.u_le_t, mul_nonneg h.r0 h.u0.le]

lemma ple : w.p ≤ w.s := h.ps.trans (mul_le_of_le_one_left h.s0 h.g1)

lemma d_bound : 1 - w.s/2 - (1-w.s)/7 ≤ w.d := by
  unfold Point.d
  linarith only [h.ple, h.bs, mul_le_mul_of_nonneg_left h.u4 (sub_nonneg.mpr h.s1)]

lemma d0 : 0 < w.d := by linarith only [h.d_bound, h.s1]

lemma factor0 : 0 ≤ 1 - (2*w.t - w.b)/w.d :=
  sub_nonneg.mpr ((div_le_iff₀ h.d0).mpr (by linarith only [h.short]))

lemma eta_expand : w.eta = w.x*w.t + (1/(1+w.x) + w.g)*w.y + cost w.x := by
  have hx := h.x0
  have hg := h.g0
  have hr := h.rho0
  have e : w.rho = (1+w.x)*w.g := by unfold Point.rho Point.g; ring
  rw [Point.eta, Point.a, Point.t, e]
  field_simp
  unfold Point.g
  ring

lemma move_rearranged :
    1 + (w.x + w.x/(1+w.x))*w.y ≤
    2*w.u + w.g*w.s + w.lam * (1 - (w.eta + w.a + w.y)) + w.x*w.t + cost w.x := by
  have hx := h.x0
  have e : w.x + w.x/(1+w.x) = 2 - (1/(1+w.x) + w.g) := by
    unfold Point.g
    field_simp
    ring
  rw [e]
  linarith only [h.move, h.eta_expand]

end Feasible
end Ptolemy
