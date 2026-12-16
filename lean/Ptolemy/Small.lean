import Ptolemy.Bounds
import Ptolemy.Scalar

/-!
# Soundness of the small-s tests over the reals

All endpoint expressions are interpreted using `Fr.val`. A checked split
needs no side condition on its location. The two children cover the
parent even if one of the resulting intervals is empty.
-/

namespace Ptolemy

structure Box.Contains (B : Box) (w : Point) : Prop where
  xl : B.xl.val ≤ w.x
  xh : w.x ≤ B.xh.val
  ul : B.ul.val ≤ w.u
  uh : w.u ≤ B.uh.val
  yl : B.yl.val ≤ w.y
  yh : w.y ≤ B.yh.val
  rl : B.rl.val ≤ w.r
  rh : w.r ≤ B.rh.val

structure Inside (B : Box) (w : Point) : Prop extends B.Contains w where
  f : Feasible w
  small : w.s ≤ 2/5
  valid : B.xh.val < 1

namespace Inside
variable {B : Box} {w : Point} (c : Inside B w)
include c

lemma gl_eq : B.gl.val = 1 - B.xh.val := by
  simp [Box.gl, max_eq_left (sub_nonneg.mpr c.valid.le)]

lemma gh_eq : B.gh.val = 1 - B.xl.val := by
  have h := c.xl.trans (c.xh.trans c.valid.le)
  simp [Box.gh, max_eq_left (sub_nonneg.mpr h)]

lemma gl_pos : 0 < B.gl.val := by rw [c.gl_eq]; exact sub_pos.mpr c.valid

lemma gl_le : B.gl.val ≤ w.g := by
  rw [c.gl_eq, Point.g]
  exact sub_le_sub_left c.xh _

lemma gh_ge : w.g ≤ B.gh.val := by
  rw [c.gh_eq, Point.g]
  exact sub_le_sub_left c.xl _

lemma cap_ge : w.a ≤ B.cap.val := by
  apply c.f.average.trans
  simp only [Box.cap, Fr.val_div, Fr.val_mul, Fr.val_add, Fr.val_sub, Fr.val_nat,
    Nat.cast_one, Nat.cast_ofNat]
  have hx := B.xl.nonneg
  have h : w.rho ≤ 1 - B.xl.val * B.xl.val :=
    sub_le_sub_left (mul_le_mul c.xl c.xl hx c.f.x0.le) 1
  have hm := h.trans (le_max_left _ 0)
  exact div_le_div₀ (c.f.rho0.le.trans hm) hm (by positivity) (by linarith only [c.xl])

lemma al_le : B.al.val ≤ w.a := by
  simp only [Box.al, Point.a, Fr.val_div, Fr.val_mul, Fr.val_add, Fr.val_nat, Nat.cast_one]
  have := c.f.x0
  have := c.f.u0
  have := c.f.y0
  have := c.f.g0
  apply div_le_div₀ (by positivity) _ (by positivity) (add_le_add (le_refl _) c.xh)
  exact add_le_add (mul_le_mul c.xl c.ul B.ul.nonneg c.f.x0.le)
    (mul_le_mul c.gl_le c.yl B.yl.nonneg c.f.g0.le)

lemma ah_ge : w.a ≤ B.ah.val := by
  rw [Box.ah, Fr.val_smaller]
  refine le_min ?_ c.cap_ge
  simp only [Point.a, Fr.val_div, Fr.val_mul, Fr.val_add, Fr.val_nat, Nat.cast_one]
  have := B.xh.nonneg
  have := B.uh.nonneg
  have := B.yh.nonneg
  have := B.gh.nonneg
  have := B.xl.nonneg
  apply div_le_div₀ (by positivity) _ (by positivity) (add_le_add (le_refl _) c.xl)
  exact add_le_add (mul_le_mul c.xh c.uh c.f.u0.le B.xh.nonneg)
    (mul_le_mul c.gh_ge c.yh c.f.y0 B.gh.nonneg)

omit c in
lemma cost_val (z : Fr) : (Box.cost z).val = cost z.val := by simp [Box.cost, cost]

lemma etaL_le : B.etaL.val ≤ w.eta := by
  rw [Box.etaL, Fr.val_add, Fr.val_add, Fr.val_mul, Fr.val_div, cost_val, Point.eta]
  exact add_le_add (add_le_add (div_le_div₀ c.f.a0 c.al_le c.f.g0 c.gh_ge)
    (mul_le_mul c.gl_le c.yl B.yl.nonneg c.f.g0.le)) (cost_mono B.xl.nonneg c.xl)

lemma etaH_ge : w.eta ≤ B.etaH.val := by
  rw [Box.etaH, Fr.val_add, Fr.val_add, Fr.val_mul, Fr.val_div, cost_val, Point.eta]
  exact add_le_add (add_le_add (div_le_div₀ B.ah.nonneg c.ah_ge c.gl_pos c.gl_le)
    (mul_le_mul c.gh_ge c.yh c.f.y0 B.gh.nonneg)) (cost_mono c.f.x0.le c.xh)

lemma lamH_ge : w.lam ≤ B.lamH.val := by
  simp only [Box.lamH, Point.lam, Fr.val_div, Fr.val_mul, Fr.val_add, Fr.val_nat,
    Nat.cast_one]
  have := B.ah.nonneg
  have := B.xh.nonneg
  have := c.f.x0
  exact div_le_div₀ (by positivity)
    (mul_le_mul c.ah_ge (add_le_add (le_refl _) c.xh) (by positivity) B.ah.nonneg)
    (mul_pos c.gl_pos c.gl_pos) (mul_le_mul c.gl_le c.gl_le B.gl.nonneg c.f.g0.le)

lemma sH_ge : w.s ≤ B.sH.val := by
  simp only [Box.sH, Fr.val_smaller, Fr.val_div, Fr.val_mul, Fr.val_add, Fr.val_nat,
    Nat.cast_ofNat]
  refine le_min c.small ?_
  have hxu := mul_le_mul c.xh c.uh c.f.u0.le B.xh.nonneg
  have hgy := mul_le_mul c.gl_le c.yl B.yl.nonneg c.f.g0.le
  have den := add_pos_of_pos_of_nonneg ((mul_pos c.f.x0 c.f.u0).trans_le hxu)
    (mul_nonneg B.gl.nonneg B.yl.nonneg)
  apply (le_div_iff₀ den).mpr
  linarith only [c.f.ratio, mul_le_mul_of_nonneg_left hgy c.f.s0,
    mul_le_mul_of_nonneg_left hxu (sub_nonneg.mpr c.f.sr),
    mul_le_mul_of_nonneg_right c.rh (mul_nonneg B.xh.nonneg B.uh.nonneg)]

lemma gs_le : w.g*w.s ≤ B.ph.val := by
  rw [Box.ph, Fr.val_mul]
  exact mul_le_mul c.gh_ge c.sH_ge c.f.s0 B.gh.nonneg

lemma ph_ge : w.p ≤ B.ph.val := c.f.ps.trans c.gs_le

lemma bh_ge : w.b ≤ B.bh.val := by
  simp [Point.b, Box.bh]
  have h := (sub_le_sub_left c.rl 1).trans (le_max_left _ 0)
  exact div_le_div_of_nonneg_right
    (mul_le_mul h c.uh c.f.u0.le (le_max_right _ _)) (by norm_num)

lemma bl_le : B.bl.val ≤ w.b := by
  simp [Point.b, Box.bl]
  have h := max_le (sub_le_sub_left c.rh 1) (sub_nonneg.mpr c.f.r1)
  exact div_le_div_of_nonneg_right
    (mul_le_mul h c.ul B.ul.nonneg (sub_nonneg.mpr c.f.r1)) (by norm_num)

lemma tl_le : B.tl.val ≤ w.t := by
  simp [Box.tl, Point.t]
  exact div_le_div₀ c.f.u0.le c.ul c.f.rho0
    ((sub_le_sub_left (mul_le_mul c.xl c.xl B.xl.nonneg c.f.x0.le) 1).trans (le_max_left _ _))

lemma th_ge : w.t ≤ B.th.val := by
  have hd : 0 < 1 - B.xh.val * B.xh.val := by nlinarith [c.valid, B.xh.nonneg]
  simp [Box.th, Point.t, max_eq_left hd.le]
  exact div_le_div₀ B.uh.nonneg c.uh hd
    (sub_le_sub_left (mul_le_mul c.xh c.xh c.f.x0.le B.xh.nonneg) 1)

lemma dl_le : B.dl.val ≤ w.d := by
  simp [Box.dl]
  refine ⟨?_, c.f.d0.le⟩
  unfold Point.d
  linarith only [c.ph_ge, c.bh_ge]

lemma move_ok : B.moveL.val ≤ B.moveR.val := by
  simp [Box.moveL, Box.moveR, cost_val]
  refine le_trans ?_ (c.f.move_rearranged.trans ?_)
  · have hx := B.xl.nonneg
    have hw := c.f.x0
    have hq : B.xl.val / (1+B.xl.val) ≤ w.x / (1+w.x) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [c.xl]
    exact add_le_add (le_refl _) (mul_le_mul (add_le_add c.xl hq) c.yl B.yl.nonneg
      (by positivity))
  · have hδ := sub_le_sub_left (add_le_add (add_le_add c.etaL_le c.al_le) c.yl) 1
    have hlam := mul_le_mul_of_nonneg_left (hδ.trans (le_max_left _ 0)) c.f.lam0
    have hlam' := hlam.trans (mul_le_mul_of_nonneg_right c.lamH_ge (le_max_right _ _))
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left c.uh (by norm_num)) c.gs_le) hlam')
      (mul_le_mul c.xh c.th_ge (c.f.u0.le.trans c.f.u_le_t) B.xh.nonneg))
      (cost_mono c.f.x0.le c.xh)

lemma cross_ok (hd : 0 < B.dl.val) : B.crossL.val ≤ B.crossR.val := by
  simp [Box.crossL, Box.crossR]
  have hq := div_le_div₀ B.ph.nonneg c.ph_ge hd c.dl_le
  have hb := mul_le_mul (div_le_div_of_nonneg_right c.bh_ge (show (0:ℝ) ≤ 2 by norm_num))
    (add_le_add (le_refl (1:ℝ)) hq) (add_nonneg zero_le_one (div_nonneg c.f.p0 c.f.d0.le))
    (div_nonneg B.bh.nonneg (by norm_num))
  have ha := sub_le_sub (div_le_div₀ c.f.a0 c.al_le c.f.g0 c.gh_ge)
    (div_le_div_of_nonneg_right c.ph_ge (show (0:ℝ) ≤ 2 by norm_num))
  have hn := sub_le_sub (mul_le_mul_of_nonneg_left c.th_ge (show (0:ℝ) ≤ 2 by norm_num)) c.bl_le
  have hh := div_le_div₀ (le_max_right _ 0) (hn.trans (le_max_left _ 0)) hd c.dl_le
  have hf := max_le (sub_le_sub_left hh 1) c.f.factor0
  have hp := mul_le_mul (max_le_max ha (le_refl 0)) hf (le_max_right _ _) (le_max_right _ _)
  linarith only [c.tl_le, c.f.cross, hp, c.etaH_ge, hb]

lemma impossible {why : Test} (test : B.rejects why = true) : False := by
  cases why with
  | average =>
    rw [Box.rejects, Fr.below_iff] at test
    exact (not_lt_of_ge (c.al_le.trans c.cap_ge)) test
  | move =>
    rw [Box.rejects, Fr.below_iff] at test
    exact (not_lt_of_ge c.move_ok) test
  | cross =>
    simp [Box.rejects] at test
    exact (not_lt_of_ge (c.cross_ok test.1)) test.2

end Inside

theorem Tree.sound {w : Point} (h : Feasible w) (hs : w.s ≤ 2/5) (tree : Tree)
    {B : Box} (mem : B.Contains w) (ok : tree.check B = true) : False := by
  induction tree generalizing B with
  | leaf why =>
    simp [Tree.check] at ok
    exact Inside.impossible ⟨mem, h, hs, ok.1⟩ ok.2
  | cut i z lo hi ihl ihr =>
    rw [Tree.check, Bool.and_eq_true] at ok
    cases i with
    | x =>
      rcases le_total w.x z.val with hz | hz
      · exact ihl (B := B.left .x z) {mem with xh := hz} ok.1
      · exact ihr (B := B.right .x z) {mem with xl := hz} ok.2
    | u =>
      rcases le_total w.u z.val with hz | hz
      · exact ihl (B := B.left .u z) {mem with uh := hz} ok.1
      · exact ihr (B := B.right .u z) {mem with ul := hz} ok.2
    | y =>
      rcases le_total w.y z.val with hz | hz
      · exact ihl (B := B.left .y z) {mem with yh := hz} ok.1
      · exact ihr (B := B.right .y z) {mem with yl := hz} ok.2
    | r =>
      rcases le_total w.r z.val with hz | hz
      · exact ihl (B := B.left .r z) {mem with rh := hz} ok.1
      · exact ihr (B := B.right .r z) {mem with rl := hz} ok.2

lemma Feasible.initial {w : Point} (h : Feasible w) : Box.initial.Contains w := by
  constructor <;> simp [Box.initial, h.x0.le, h.u0.le, h.u4, h.y0, h.r0, h.r1]
  · simpa using h.x8
  · simpa using h.y4

end Ptolemy
