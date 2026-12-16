import Ptolemy.Reduction

/-!
# Equality for the four group masses

An upper bound on Q is needed only for laws uniform within each interior.
The proof varies mass along three line segments. This proves stationarity
directly, including when the distance matrix has zero entries off the diagonal.
-/

namespace Ptolemy.Block

def Upper (v : Block) (C : ℝ) : Prop :=
  ∀ A B i j : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ i → 0 ≤ j → v.Q A B i j ≤ C

structure Shape (v : Block) : Prop where
  a : v.a = 0
  y : v.y = 0
  b : v.b = 0
  d : 0 < v.d
  scale : (v.m+1)*v.X = (2*v.m+1)*v.d
  merge : (v.z = 0 ∧ v.Z = v.d ∧ v.L = v.X ∧ v.R = v.d) ∨
          (v.Z = 0 ∧ v.z = v.d ∧ v.R = v.X ∧ v.L = v.d)

lemma Valid.Kpos {v : Block} (h : v.Valid) : 0 < v.K := by
  have hm := h.m0
  have hm' := h.m1
  unfold K
  positivity

lemma Valid.mass {v : Block} (h : v.Valid) : 0 ≤ v.m+1-v.lam ∧ 0 ≤ v.m+v.lam :=
  ⟨by linarith only [h.size, h.lam1], add_nonneg h.m0.le h.lam0⟩

theorem bound {v : Block} {C : ℝ} (h : v.Valid) (c : v.Upper C) : v.E ≤ v.K*C := by
  have hm := h.m0.le
  have hm' := h.m1.le
  rcases three_laws h with hu | hb | ht
  · exact hu.trans (mul_le_mul_of_nonneg_left (c _ _ _ _ hm hm' zero_le_one zero_le_one)
      h.Kpos.le)
  · exact hb.trans (mul_le_mul_of_nonneg_left (c _ _ _ _ (add_nonneg hm zero_le_one)
      hm zero_le_one zero_le_one) h.Kpos.le)
  · exact ht.trans (mul_le_mul_of_nonneg_left (c _ _ _ _ h.mass.1 h.mass.2
      zero_le_one zero_le_one) h.Kpos.le)

lemma stationary (a b : ℝ) (h : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → t*a - t^2*b ≤ 0) : a = 0 := by
  let d := 1 + |a| + |b|
  have hd : 0 < d := by unfold d; positivity
  have ha : |a| ≤ d := by unfold d; linarith only [abs_nonneg b]
  have hl : -1 ≤ a/d := (le_div_iff₀ hd).mpr (by linarith only [(abs_le.mp ha).1])
  have hu : a/d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [(abs_le.mp ha).2])
  have hn := h (a/d) hl hu
  field_simp at hn
  by_contra he
  have hb : 0 < d-b := by unfold d; linarith only [le_abs_self b, abs_nonneg a]
  linarith only [hn, mul_pos (sq_pos_of_ne_zero he) hb]

structure Tight (v : Block) (C : ℝ) : Prop extends v.Valid where
  upper : v.Upper C
  tight : v.K*C ≤ v.E

namespace Tight
variable {v : Block} {C : ℝ} (h : v.Tight C)
include h

lemma noGain : v.NoGain := by
  have hm := h.m0.le
  have hp := add_nonneg hm (zero_le_one : (0:ℝ) ≤ 1)
  have he := fun A B i j ha hb hi hj =>
    (mul_le_mul_of_nonneg_left (h.upper A B i j ha hb hi hj) h.Kpos.le).trans h.tight
  refine ⟨h.toValid, he _ _ _ _ hm h.m1.le zero_le_one zero_le_one, ?_, ?_⟩
  · rw [h.margin_eq, add_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hp
      (sub_nonpos.mpr (he _ _ _ _ hp hm zero_le_one zero_le_one))
  · rw [h.margin_eq]
    exact mul_nonpos_of_nonneg_of_nonpos hp
      (sub_nonpos.mpr (he _ _ _ _ h.mass.1 h.mass.2 zero_le_one zero_le_one))

lemma maximal (A B i j : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (sum : A+B+i+j = 2*v.m+3) : v.pairs A B i j ≤ v.pairs (v.m+1) v.m 1 1 := by
  have hm := h.m0
  have e := (mul_le_mul_of_nonneg_left (h.upper A B i j ha hb hi hj) h.Kpos.le).trans h.tight
  rw [← h.noGain.flat.exactBase] at e
  have eq := le_of_mul_le_mul_left e h.Kpos
  rw [Q, Q, sum, show v.m+1+v.m+1+1 = 2*v.m+3 by ring] at eq
  exact le_of_mul_le_mul_left ((div_le_div_iff_of_pos_right (by positivity)).mp eq)
    (by norm_num)

lemma compareAB : v.P - v.d = v.X := by
  have f := h.noGain.flat
  have he : v.L+v.R-v.z-v.Z-v.X = 0 := by
    apply stationary _ v.X
    intro t hl hu
    have hi := h.maximal (v.m+1+t) (v.m-t) 1 1 (by linarith only [h.size, hl])
      (by linarith only [h.size, hu]) zero_le_one zero_le_one (by ring)
    unfold pairs at hi
    rw [f.a, f.y] at hi
    linarith only [hi]
  linarith only [he, f.A, f.B]

lemma compareLeft : (v.m+1)*v.L = (v.m+1)*v.X - v.m*v.z := by
  have f := h.noGain.flat
  have he : (v.m+1)*v.L + v.m*v.z + v.d - (v.m+1)*v.X - v.z - v.Z = 0 := by
    apply stationary _ v.z
    intro t hl hu
    have hi := h.maximal (v.m+1) (v.m-t) (1+t) 1 (by linarith only [h.size])
      (by linarith only [h.size, hu]) (by linarith only [hl]) zero_le_one (by ring)
    unfold pairs at hi
    rw [f.y] at hi
    linarith only [hi]
  linarith only [he, f.B]

lemma compareRight : (v.m+1)*v.R = (v.m+1)*v.X - v.m*v.Z := by
  have f := h.noGain.flat
  have he : (v.m+1)*v.R + v.m*v.Z + v.d - (v.m+1)*v.X - v.z - v.Z = 0 := by
    apply stationary _ v.Z
    intro t hl hu
    have hi := h.maximal (v.m+1) (v.m-t) 1 (1+t) (by linarith only [h.size])
      (by linarith only [h.size, hu]) zero_le_one (by linarith only [hl]) (by ring)
    unfold pairs at hi
    rw [f.y] at hi
    linarith only [hi]
  linarith only [he, f.B]

lemma scale : (v.m+1)*v.X = (2*v.m+1)*v.d := by
  have f := h.noGain.flat
  linarith only [h.compareLeft, h.compareRight, congrArg (fun q => (v.m+1)*q) h.compareAB,
    congrArg (fun q => (v.m+1)*q) f.A, congrArg (fun q => v.m*q) f.B]

lemma merge : v.z = 0 ∨ v.Z = 0 := by
  have f := h.noGain.flat
  have ht : v.t = 0 := by simp [t, f.u]
  have hz := h.end_bound h.testZ
  have hZ := h.end_bound h.testZ'
  rw [ht] at hz hZ
  have eq : v.z*v.Z = 0 := by
    apply le_antisymm _ (mul_nonneg hz hZ)
    apply le_of_mul_le_mul_left _ h.m0
    linarith only [mul_le_mul_of_nonneg_left h.ptolemy
      (show 0 ≤ v.m+1 by linarith only [h.size]),
      congrArg (fun q => q*v.Z) h.compareLeft, congrArg (fun q => q*v.z) h.compareRight,
      congrArg (fun q => (v.m+1)*v.X*q) f.B]
  exact mul_eq_zero.mp eq

theorem shape : v.Shape := by
  have f := h.noGain.flat
  have hm : 0 < v.m+1 := by linarith only [h.size]
  have hd : 0 < v.d := by
    have ep := h.compareAB
    unfold P at ep
    have ed : v.d = 1-(v.p+v.b)/2 := rfl
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*v.m+3 by linarith only [h.size])
    linarith only [h.scale, congrArg (fun q => (v.m+1)*q) ep,
      congrArg (fun q => (v.m+1)*q) ed, congrArg (fun q => (v.m+1)*q) f.b, hm]
  refine ⟨f.a, f.y, f.b, hd, h.scale, ?_⟩
  rcases h.merge with hz | hz
  · have eL : v.L = v.X := mul_left_cancel₀ hm.ne' (by simpa [hz] using h.compareLeft)
    exact Or.inl ⟨hz, by linarith only [hz, f.B], eL, by linarith only [eL, f.A, h.compareAB]⟩
  · have eR : v.R = v.X := mul_left_cancel₀ hm.ne' (by simpa [hz] using h.compareRight)
    exact Or.inr ⟨hz, by linarith only [hz, f.B], eR, by linarith only [eR, f.A, h.compareAB]⟩

end Tight
end Ptolemy.Block
