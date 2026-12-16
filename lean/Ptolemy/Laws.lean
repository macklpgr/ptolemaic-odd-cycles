import Ptolemy.Blocks

/-!
# Assuming none of three laws beats E

The uniform law bounds the total distance from below. The base and
transferred laws give two inequalities in which the path contribution
cancels. The final estimate here averages the endpoint bounds without
having to choose an order for L and R.
-/

namespace Ptolemy.Block

structure NoGain (v : Block) : Prop extends v.Valid where
  uniform : v.K*v.Q v.m (v.m-1) 1 1 ≤ v.E
  base : v.margin 0 ≤ 0
  moved : v.margin v.lam ≤ 0

namespace NoGain
variable {v : Block} (h : v.NoGain)
include h

lemma dense : (v.m+1)*(2*v.m+1)^2 ≤ (4*v.m+5)*v.D := by
  have hm := h.m0
  have hu := h.uniform
  rw [K, Q, ← D, E, show v.m + (v.m-1) + 1 + 1 = 2*v.m+1 by ring,
    div_mul_div_comm, div_le_iff₀ (by positivity)] at hu
  linarith only [hu]

lemma eta_identity :
    v.m*(v.m-1)*v.eta = v.m^2*v.a + (v.m-1)^2*v.y + (v.m^2-1)/(4*v.m+5) := by
  have hm := h.m0
  have hm' := h.m1
  rw [eta, cost, h.g_eq, x]
  field_simp
  ring

lemma low : 1 - v.eta ≤ v.X := by
  have hm := h.m0
  have hd : 0 < 4*v.m+5 := by positivity
  have hq := div_mul_cancel₀ (v.m^2-1) hd.ne'
  apply le_of_mul_le_mul_left _ (mul_pos h.m0 h.m1)
  rw [mul_sub, h.eta_identity]
  apply le_of_mul_le_mul_right _ hd
  have e := congrArg (fun z => z * (4*v.m+5)) v.count
  dsimp only at e
  linarith only [h.dense, e, hq, mul_nonneg (add_nonneg (add_nonneg h.b0 h.G0) h.H0) hd.le]

lemma budget : v.p*(v.N/v.g) + v.H + 2*v.b ≤ v.u := by
  linarith only [h.path_bound, h.base, v.base_identity]

lemma bu : 2*v.b ≤ v.u := by
  linarith only [h.budget, h.H0, mul_nonneg h.p0 (div_nonneg h.N0 h.g0.le)]

lemma u0 : 0 ≤ v.u := by linarith only [h.bu, h.b0]

lemma transfer :
    (v.N/v.g)*(v.X + 2*v.y - 2*v.u - v.lam*(v.X-v.a-v.y)) ≤ v.u - 2*v.b := by
  have ht := v.transfer_identity v.lam
  rw [h.transfer_scale] at ht
  have hterm : 0 ≤ (v.P-v.L-v.R) + (v.z+v.Z-v.d) := by
    linarith only [h.endsA, h.triangleB]
  linarith only [ht, h.path_bound, h.H0, h.moved, v.base_identity,
    mul_nonneg (div_nonneg h.N0 h.g0.le) hterm]

lemma u4 : v.u ≤ 4/7 := by
  have hut : v.u ≤ v.t := by
    rw [t, le_div_iff₀ h.rho0, rho]
    linarith only [mul_nonneg h.u0 (mul_self_nonneg v.x)]
  have hh := h.short
  unfold T d at hh
  linarith only [hut, hh, h.bu, h.p0]

lemma y4 (hm8 : 8 ≤ v.m) : v.y ≤ 1/4 := by
  have hx := h.x0
  have ha : v.a ≤ 1/6 := by
    refine h.a_cap.trans ?_
    rw [rho, div_le_iff₀ (by positivity)]
    nlinarith only [h.x0, sq_nonneg v.x]
  have hu := h.u0
  unfold u N at hu
  apply le_of_mul_le_mul_left _ h.m1
  linarith only [hu, mul_le_mul_of_nonneg_left ha (show 0 ≤ v.m+1 by linarith only [h.size]),
    hm8]

lemma end_upper {L R : ℝ} (e : L+R ≤ v.P) (hd : L-R ≤ v.d)
    (hr : v.m*v.a ≤ (v.m-1)*R) :
    L ≤ 1-v.b/2 - max (v.a/v.g - v.p/2) 0 := by
  rw [le_sub_comm]
  unfold P d at e
  unfold d at hd
  exact max_le (by linarith only [h.a_route hr, e]) (by linarith only [hd, e])

lemma upper :
    v.d*v.X ≤ (1-v.b/2 - max (v.a/v.g - v.p/2) 0)*(v.T - 2*v.t) + v.P*v.t := by
  have hl := h.end_upper h.endsA h.diffL h.routeR
  have hr := h.end_upper (L := v.R) (R := v.L) (by rw [add_comm]; exact h.endsA)
    h.diffR h.routeL
  have ht : 0 ≤ v.t := div_nonneg h.u0 h.rho0.le
  have hL : 0 ≤ v.L := (div_nonneg h.a0 h.g0.le).trans (h.a_route h.routeL)
  linarith only [h.ptolemy,
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (h.end_bound h.testZ')),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (h.end_bound h.testZ)),
    mul_le_mul_of_nonneg_right h.endsA ht,
    mul_le_mul_of_nonneg_left h.endsB (hL.trans hl)]

lemma cross (hd : 0 < v.d) :
    v.t - v.b/2*(1+v.p/v.d) +
      max (v.a/v.g-v.p/2) 0 * (1-(2*v.t-v.b)/v.d) ≤ v.eta := by
  have hc := (mul_le_mul_of_nonneg_left h.low hd.le).trans h.upper
  have e : 2*v.d + v.p + v.b = 2 := by unfold d; ring
  unfold T P at hc
  generalize max (v.a/v.g-v.p/2) 0 = z at hc ⊢
  field_simp
  linarith only [hc, congrArg (fun q => q*v.b) e, congrArg (fun q => q*v.t) e]

end NoGain
end Ptolemy.Block
