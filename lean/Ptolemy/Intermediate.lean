import Ptolemy.Refined
import Ptolemy.Det

/-!
# The seven to fifteen label cases

As in the cross-distance comparison, retaining b in the transfer and using
the overlap saving give opposite affine bounds on u. Elimination forces a
nonpositive determinant, contradicting the explicit positive coefficients.
-/

namespace Ptolemy.Block.Positive
open Ptolemy.Det

variable {v : Block} (h : v.Positive)
include h

lemma affine : psi v.m v.σ - v.g*v.s + v.b ≤ phi v.m v.σ*v.u := by
  have hg := h.g0
  have hy : v.y = (1+v.x)*v.σ - v.x*v.u/v.g := by
    apply mul_left_cancel₀ hg.ne'
    rw [h.gy, mul_sub, mul_div_cancel₀ _ hg.ne', τ, g]
    ring
  have hl : v.lam = (1+v.x)/v.g*v.σ := by
    rw [lam, h.aeq]
    field_simp
  have t := h.shifted
  rw [eta, ← σ, hy, hl, h.aeq] at t
  have iden : (1 - (v.σ + v.g*((1+v.x)*v.σ - v.x*v.u/v.g) + cost v.x) +
      2*((1+v.x)*v.σ - v.x*v.u/v.g) - 2*v.u + v.b -
      (1+v.x)/v.g*v.σ*(1-(v.σ+v.g*((1+v.x)*v.σ - v.x*v.u/v.g)+cost v.x) -
        v.g*v.σ - ((1+v.x)*v.σ - v.x*v.u/v.g))) =
      psi v.m v.σ + v.b - phi v.m v.σ*v.u := by
    unfold psi phi
    simp only [show 1/v.m = v.x by rfl, show 1-v.x = v.g by rfl]
    field_simp
    unfold g
    ring
  linarith only [t, iden]

lemma exact_b : 2*v.b = v.u - (v.m+1)*v.σ*(v.g*v.s) := by
  have he := h.sb
  rw [N,h.aeq] at he
  linarith only [he]

lemma cap5 : v.σ ≤ 1/5 := by
  have := h.x0
  exact h.cap.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [h.x2]))

lemma affine2 (hx : v.x ≤ 1/3) : J v.m v.σ v.s*v.u ≤ Det.Z v.m v.σ v.s := by
  let w := (1/3-v.x)*v.s
  have hw : 0 ≤ w := mul_nonneg (sub_nonneg.mpr hx) h.s0
  have hw' : w ≤ 1 := by
    unfold w
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hx) h.s1).trans
      (by linarith only [h.x0])
  have hb : 2*v.b ≤ (1-w*v.s)*v.u-(1-w)*((v.m+1)*v.σ)*(v.g*v.s) := by
    linarith only [mul_le_mul_of_nonneg_left h.more hw,
      congrArg (fun a => (1-w)*a) h.exact_b]
  have hk := mul_nonneg h.g0.le h.s0
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1/4+v.g*v.s/2 by positivity)
  have hf := h.force
  rw [τ] at hf
  unfold J Det.Z
  simp only [show 1/v.m = v.x by rfl, show 1-v.x = v.g by rfl]
  unfold w at hh
  unfold g at hh hf ⊢
  linarith only [hh,hf]

lemma jpos (hx : v.x ≤ 1/3) (hx' : 1/7 ≤ v.x) : 0 < J v.m v.σ v.s := by
  have hk := mul_nonneg h.g0.le h.s0
  have hw := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) h.s0) h.s0
  have hkg : v.g*v.s ≤ 1-v.x := mul_le_of_le_one_right h.g0.le h.s1
  unfold J
  simp only [show 1/v.m = v.x by rfl, show 1-v.x = v.g by rfl]
  linarith only [mul_nonneg (show 0 ≤ 1/4+v.g*v.s/2 by positivity) hw, h.cap5, hkg, hx']

lemma phipos : 0 < phi v.m v.σ-1/2 := by
  have hx := h.x0
  have hg := h.g0
  have hh := h.spread
  unfold phi
  simp only [show 1/v.m = v.x by rfl, show 1-v.x = v.g by rfl]
  rw [add_sub_right_comm,add_sub_right_comm]
  positivity

lemma determinant (hm3 : 3 ≤ v.m) (hm7 : v.m ≤ 7) : F v.m v.σ v.s ≤ 0 := by
  have hx : v.x ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hm3
  have hx' : 1/7 ≤ v.x := one_div_le_one_div_of_le h.m0 hm7
  have aff : psi v.m v.σ - v.g*v.s - (v.m+1)*v.σ*(v.g*v.s)/2 ≤
      (phi v.m v.σ - 1/2)*v.u := by linarith only [h.exact_b,h.affine]
  unfold F
  simp only [show 1/v.m = v.x by rfl, show 1-v.x = v.g by rfl]
  linarith only [mul_le_mul_of_nonneg_left aff (h.jpos hx hx').le,
    mul_le_mul_of_nonneg_left (h.affine2 hx) h.phipos.le]

lemma intermediate (hm3 : 3 ≤ v.m) (hm7 : v.m ≤ 7) : False := by
  have hF := h.determinant hm3 hm7
  have hH := h.cap
  unfold x at hH
  rcases h.cases with hm|hm|hm|hm|hm|hm|hm
  · linarith only [hm,hm3]
  · rw [hm] at hF hH
    norm_num at hH
    exact (at3 _ _ h.spread.le hH h.s0 h.s1).not_ge hF
  · rw [hm] at hF hH
    norm_num at hH
    exact (at4 _ _ h.spread.le hH h.s0 h.s1).not_ge hF
  · rw [hm] at hF hH
    norm_num at hH
    exact (at5 _ _ h.spread.le hH h.s0 h.s1).not_ge hF
  · rw [hm] at hF hH
    norm_num at hH
    exact (at6 _ _ h.spread.le hH h.s0 h.s1).not_ge hF
  · rw [hm] at hF hH
    norm_num at hH
    exact (at7 _ _ h.spread.le hH h.s0 h.s1).not_ge hF
  · linarith only [hm,hm7]

end Ptolemy.Block.Positive
