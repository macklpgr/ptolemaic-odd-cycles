import Ptolemy.Transfer

/-!
# Retaining the endpoint savings

The small cycles need a sharper pair of constraints. Here σ is the
normalized internal sum h from the paper, τ is its exact endpoint threshold t,
and g*s is k. In particular τ need not equal the weaker bound Block.t.
-/

noncomputable section
namespace Ptolemy.Block

def σ (v : Block) := v.a/v.g
def τ (v : Block) := v.u + v.x*v.σ

namespace Positive
variable {v : Block} (h : v.Positive)
include h

lemma spread : 0 < v.σ := div_pos h.apos h.g0

lemma aeq : v.a = v.g*v.σ := (mul_div_cancel₀ _ h.g0.ne').symm

lemma cap : v.σ ≤ (1+v.x)/(3*(2+v.x)) := by
  have hx := h.x0
  have hg := h.g0
  rw [σ, div_le_iff₀ hg, div_mul_eq_mul_div, mul_comm (1+v.x), g,
    show (1-v.x)*(1+v.x) = v.rho by unfold rho; ring]
  exact h.a_cap

lemma turn : v.τ = (v.m^2*v.a - (v.m-1)^2*v.y)/(v.m-1) := by
  have hm := h.m0
  have hm' := h.m1
  rw [τ, σ, h.g_eq, u, N, x]
  field_simp
  ring

lemma gy : v.g*v.y = v.σ-v.x*v.τ := by
  have hm := h.m0
  have hm' := h.m1
  rw [h.turn, σ, h.g_eq, x]
  field_simp
  ring

lemma tau0 : 0 ≤ v.τ := add_nonneg h.u0 (mul_nonneg h.x0.le h.spread.le)

lemma tau_end {z : ℝ} (e : v.m^2*v.a ≤ (v.m-1)^2*v.y + (v.m-1)*z) : v.τ ≤ z := by
  rw [h.turn, div_le_iff₀ h.m1]
  linarith only [e]

lemma sb : v.N*v.s = v.u - 2*v.b := mul_div_cancel₀ _ h.npos.ne'

lemma more : 2*v.b ≤ (1-v.s)*v.u := by
  have hu : v.u ≤ v.N := sub_le_self _ (mul_nonneg h.m1.le h.y0)
  linarith only [h.sb, mul_le_mul_of_nonneg_right hu h.s0]

lemma half : 1/2 ≤ v.d := by
  have hg : v.g ≤ 1 := sub_le_self _ h.x0.le
  have hp := h.ps.trans (mul_le_of_le_one_left h.s0 hg)
  unfold d
  linarith only [hp,h.more, mul_le_mul_of_nonneg_left h.u4 (sub_nonneg.mpr h.s1), h.s1]

lemma ph : v.p*v.σ ≤ v.P-v.L-v.R := by
  apply le_of_mul_le_mul_left _ (show 0 < v.m+1 by linarith only [h.size])
  rw [σ]
  have hi : (v.m+1)*(v.p*(v.a/v.g)) = v.p*(v.N/v.g) := by unfold N; ring
  rw [hi]
  exact h.path_bound

lemma upper_end {L : ℝ} (he : v.m^2*v.a ≤ (v.m-1)*v.m*((v.P+v.d)/2-L)) :
    L ≤ 1-v.b/2-v.σ := by
  have hσ : v.σ ≤ (v.P+v.d)/2-L := by
    rw [σ, h.g_eq]
    have hm := h.m0
    have hm' := h.m1
    field_simp
    apply le_of_mul_le_mul_left _ hm
    linarith only [he]
  unfold P d at hσ
  linarith only [hσ]

lemma high {W : ℝ} (hl : v.L ≤ W) (hr : v.R ≤ W) :
    v.d*v.X ≤ W*(v.T-2*v.τ)+(v.P-v.p*v.σ)*v.τ := by
  have hL : 0 ≤ v.L := (div_nonneg h.a0 h.g0.le).trans (h.a_route h.routeL)
  linarith only [h.ptolemy,
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (h.tau_end h.testZ')),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (h.tau_end h.testZ)),
    mul_le_mul_of_nonneg_right h.ph h.tau0,
    mul_le_mul_of_nonneg_left h.endsB (hL.trans hl)]

lemma sharpen : v.d*((1+v.x-2*v.σ)*v.τ-cost v.x-v.σ-v.b/2) +
    v.b*v.σ*(1-v.τ) ≤ v.p*v.b/2 := by
  have low := h.low
  rw [eta,h.gy,← σ] at low
  have hc := (mul_le_mul_of_nonneg_left low h.dpos.le).trans
    (h.high (h.upper_end h.left) (h.upper_end h.right))
  unfold T P d at hc
  unfold d
  linarith only [hc]

lemma force : (1+v.x-2*v.σ)*v.τ ≤ cost v.x+v.σ+(1/2+v.g*v.s)*v.b := by
  have ht : v.τ ≤ 1 := by
    have hb := h.endsB
    unfold T d at hb
    linarith only [h.tau_end h.testZ, h.tau_end h.testZ', hb, h.bu, h.u4, h.p0]
  apply le_of_mul_le_mul_left _ h.dpos
  linarith only [h.sharpen, mul_nonneg (mul_nonneg h.b0 h.spread.le) (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right h.ps h.b0,
    mul_le_mul_of_nonneg_right h.half (mul_nonneg (mul_nonneg h.g0.le h.s0) h.b0)]

lemma shifted : 1-v.eta+2*v.y-2*v.u+v.b-v.lam*(1-v.eta-v.a-v.y) ≤ v.g*v.s := by
  have hh : (v.N/v.g)*(v.H/(v.m-1)) = v.lam*v.H := by
    have hm := h.m1
    rw [← h.transfer_scale]
    field_simp
  have ht := v.transfer_identity v.lam
  rw [h.transfer_scale, show v.z+v.Z-v.d = v.b-v.H/(v.m-1) by
    rw [H, mul_div_cancel_left₀ _ h.m1.ne', T]; ring] at ht
  have hN := div_pos h.npos h.g0
  apply le_of_mul_le_mul_left _ hN
  have he : (v.N/v.g)*(v.g*v.s) = v.u-2*v.b := by
    rw [← mul_assoc,div_mul_cancel₀ _ h.g0.ne', h.sb]
  rw [he]
  linarith only [ht, h.path_bound, h.moved, v.base_identity, hh,
    mul_nonneg (sub_nonneg.mpr h.lam1.le) h.H0,
    mul_nonneg hN.le (show 0 ≤ v.P-v.L-v.R by linarith only [h.endsA]),
    mul_le_mul_of_nonneg_left h.low (mul_nonneg hN.le (sub_nonneg.mpr h.lam1.le))]

end Positive
end Ptolemy.Block
