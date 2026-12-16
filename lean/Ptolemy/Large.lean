import Ptolemy.Scalar

/-!
# The twelve large-s intervals

For l ≤ s ≤ h the proof bounds each term as a multiple of u. In
particular the transfer inequality controls the otherwise singular c/u
term. Endpoints on either side of a split are included.
-/

namespace Ptolemy

namespace Large

noncomputable def upper (l h : ℝ) :=
  (2 + 8/63 + 8/(49*l)) / (3 + 28*(1-h)) + 8/63 + 2*(1-l)/(7*l) +
    (1-l)/4 * (1 + h/(1 - (h/2 + (1-l)/7)))

variable {w : Point} {l h : ℝ}

lemma xt_bound (f : Feasible w) : w.x*w.t ≤ 8/63*w.u := by
  have hx : w.x ≤ 8/63 * w.rho := by
    unfold Point.rho
    nlinarith only [f.x0, f.x8]
  rw [Point.t, ← mul_div_assoc, div_le_iff₀ f.rho0]
  linarith only [mul_le_mul_of_nonneg_right hx f.u0.le]

lemma ratio_bound (f : Feasible w) (hl : l ≤ w.s) :
    l*(w.x*w.u + w.g*w.y) ≤ w.x*w.u := by
  have hxu := mul_pos f.x0 f.u0
  calc
    _ ≤ w.s*(w.x*w.u + w.g*w.y) := mul_le_mul_of_nonneg_right hl
      (add_nonneg hxu.le (mul_nonneg f.g0.le f.y0))
    _ = w.r*(w.x*w.u) := f.ratio
    _ ≤ _ := mul_le_of_le_one_left hxu.le f.r1

lemma y_bound (f : Feasible w) (hl0 : 0 < l) (hl : l ≤ w.s) :
    2*w.y ≤ 2*(1-l)/(7*l)*w.u := by
  have h7 : 7*w.x ≤ w.g := by unfold Point.g; linarith only [f.x8]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 f.y0) hl0.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ f.x0
  linarith only [ratio_bound f hl, h]

lemma lam_bound (f : Feasible w) (hl0 : 0 < l) (hl : l ≤ w.s) :
    w.lam ≤ 8/(49*l)*w.u := by
  have hg := f.g0
  have h49 : 49*w.x ≤ 8*(w.g*w.g) := by
    unfold Point.g
    nlinarith only [f.x8, sq_nonneg (w.x - 1/8)]
  have hx := f.x0
  rw [Point.lam, Point.a, div_mul_cancel₀ _ (by positivity),
    div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ratio_bound f hl, mul_le_mul_of_nonneg_right h49 f.u0.le]

lemma cost_bound (f : Feasible w) (hl0 : 0 < l) (hl : l ≤ w.s)
    (hh : w.s ≤ h) (hh1 : h ≤ 1) :
    cost w.x ≤ (2 + 8/63 + 8/(49*l))/(3 + 28*(1-h))*w.u := by
  have hx := f.x0
  have hc : cost w.x ≤ w.x/4 := by
    unfold cost
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg w.x]
  have h7 : 7*w.x ≤ w.g := by unfold Point.g; linarith only [f.x8]
  have hm : 1 ≤ 2*w.u + w.g*w.s + w.lam + w.x*w.t + cost w.x := by
    have he := mul_nonneg f.lam0 (add_nonneg (add_nonneg f.eta0 f.a0) f.y0)
    have hy := mul_nonneg (add_nonneg hx.le (div_nonneg hx.le
      (show (0 : ℝ) ≤ 1+w.x by positivity))) f.y0
    linarith only [f.move_rearranged, he, hy]
  have hd : 0 < 3 + 28*(1-h) := by linarith only [hh1]
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  have eg : w.g = 1 - w.x := rfl
  linarith only [hm, hc, eg, lam_bound f hl0 hl, xt_bound f,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hh1),
    mul_le_mul_of_nonneg_right h7 (sub_nonneg.mpr hh1),
    mul_le_mul_of_nonneg_left hh f.g0.le]

lemma loss_bound (f : Feasible w) (hl0 : 0 < l) (hl : l ≤ w.s)
    (hh : w.s ≤ h) (hh1 : h ≤ 1) :
    w.b/2 * (1 + w.p/w.d) ≤ (1-l)/4 * (1 + h/(1 - (h/2 + (1-l)/7)))*w.u := by
  have hd : 0 < 1 - (h/2 + (1-l)/7) := by linarith only [hl0, hh1]
  have hp := f.ple.trans hh
  have hq := div_le_div₀ (f.p0.trans hp) hp hd
    (show 1 - (h/2 + (1-l)/7) ≤ w.d by linarith only [f.d_bound, hl, hh])
  have hb : w.b/2 ≤ (1-l)/4*w.u := by
    linarith only [f.bs, mul_le_mul_of_nonneg_right hl f.u0.le]
  rw [mul_right_comm ((1-l)/4)]
  exact mul_le_mul hb (add_le_add (le_refl _) hq) (add_nonneg zero_le_one
    (div_nonneg f.p0 f.d0.le)) ((div_nonneg f.b0 (by norm_num)).trans hb)

lemma necessary (f : Feasible w) (hl0 : 0 < l) (hl : l ≤ w.s)
    (hh : w.s ≤ h) (hh1 : h ≤ 1) : 1 ≤ upper l h := by
  have hx := f.x0
  have hq : (1 : ℝ)/(1+w.x) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hy := mul_le_mul_of_nonneg_right (add_le_add hq f.g1) f.y0
  have hc := mul_nonneg (le_max_right (w.a/w.g-w.p/2) 0) f.factor0
  apply le_of_mul_le_mul_right _ f.u0
  unfold upper
  linarith only [f.u_le_t, f.cross, f.eta_expand, hc, hy, xt_bound f,
    y_bound f hl0 hl, cost_bound f hl0 hl hh hh1, loss_bound f hl0 hl hh hh1]

def bound (l h : Fr) : Fr :=
  (2 + 8/63 + 8/(49*l)) / (3 + 28*(1-h)) + 8/63 + 2*(1-l)/(7*l) +
    (1-l)/4 * (1 + h/(1 - (h/2 + (1-l)/7)))

lemma bound_val (a b : Fr) (ha : a.val ≤ 1) (hb : b.val ≤ 1) :
    (bound a b).val = upper a.val b.val := by
  have hd : 0 ≤ 1 - (b.val/2 + (1-a.val)/7) := by linarith only [hb, a.nonneg]
  simp only [bound, upper, Fr.val_add, Fr.val_div, Fr.val_mul, Fr.val_sub, Fr.val_nat,
    Nat.cast_one, Nat.cast_ofNat, max_eq_left hd, max_eq_left (sub_nonneg.mpr ha),
    max_eq_left (sub_nonneg.mpr hb)]

def check (a : Fr) : List Fr → Bool
  | [] => false
  | b :: rest =>
    ((0 : Fr).below a && !((1 : Fr).below b) && (bound a b).below 1) && (!(b.below 1) || check b rest)

theorem sound (f : Feasible w) (a : Fr) (rest : List Fr)
    (ha : a.val ≤ w.s) (ok : check a rest = true) : False := by
  induction rest generalizing a with
  | nil => simp [check] at ok
  | cons b rest ih =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    rcases ok with ⟨⟨⟨h0, h1⟩, test⟩, tail⟩
    have hb : b.val ≤ 1 := by
      by_contra! h
      have ht : (1 : Fr).below b = true := by simpa using h
      simp [ht] at h1
    rcases le_or_gt w.s b.val with hs | hs
    · have h0' : 0 < a.val := by simpa using h0
      rw [Fr.below_iff, bound_val a b (ha.trans f.s1) hb, Fr.val_nat, Nat.cast_one] at test
      exact (not_lt_of_ge (necessary f h0' ha hs hb)) test
    · have hb' : b.below 1 = true := by simpa using hs.trans_le f.s1
      simp only [hb', Bool.not_true, Bool.false_or] at tail
      exact ih b hs.le tail

def ends : List Fr := [9/20, 10/20, 11/20, 12/20, 13/20, 14/20,
  15/20, 16/20, 17/20, 18/20, 19/20, 20/20]

theorem checked : check (2/5) ends = true := by decide +kernel

theorem excluded (f : Feasible w) (hs : 2/5 ≤ w.s) : False :=
  sound f (2/5) ends (by simpa using hs) checked

end Large
end Ptolemy
