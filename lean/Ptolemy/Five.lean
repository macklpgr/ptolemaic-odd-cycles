import Ptolemy.Intermediate

/-!
# The five-label case

Both sides of the two-label minimum window cost at least its one
internal edge. This gains a second upper bound on each endpoint mean.
-/

namespace Ptolemy.Block.Positive
open Ptolemy.Det
variable {v : Block} (h : v.Positive)
include h

lemma five_values (hm : v.m = 2) :
    v.a = v.τ/4 ∧ v.σ = v.τ/2 ∧ v.u = 3*v.τ/4 := by
  have ht := h.turn
  rw [hm, (h.five hm).1] at ht
  have ht' : v.a = v.τ/4 := by linarith only [ht]
  refine ⟨ht', ?_, ?_⟩
  · rw [σ,g,x,hm,ht']
    ring
  · rw [u,N,hm,(h.five hm).1,ht']
    ring

lemma five_low (hm : v.m = 2) :
    1-3/26-v.τ/2+(v.b+v.p*v.τ)/2 ≤ v.X := by
  have ha := (h.five_values hm).1
  have hy := (h.five hm).1
  have hD := h.dense
  have hc := v.count
  have hp := h.path
  rw [hm] at hD
  rw [hm,ha,hy] at hc
  rw [hm,ha] at hp
  linarith only [hc,hD,hp,h.H0]

lemma five_high (hm : v.m = 2) {q : ℝ}
    (hl : v.L ≤ 1-v.b/2-v.τ/2-q) (hr : v.R ≤ 1-v.b/2-v.τ/2-q) :
    v.d*(v.τ*(1-v.τ)+v.p*v.τ/2-3/26) + q*(v.T-2*v.τ) ≤ v.p*v.b/2 := by
  have e := (mul_le_mul_of_nonneg_left (h.five_low hm) h.dpos.le).trans (h.high hl hr)
  have hh := (h.five_values hm).2.1
  have ht : 0 ≤ 1-v.τ := by linarith only [hh,h.cap5]
  rw [hh] at e
  unfold P T d at e
  unfold T d
  linarith only [e, mul_nonneg (mul_nonneg h.b0 h.tau0) ht]

lemma five_short (hm : v.m = 2) :
    v.τ < 1/6 ∧ v.d*(v.τ*(1-v.τ)+v.p*v.τ/2-3/26) ≤ v.p*v.b/2 := by
  obtain ⟨_,hσ,hu⟩ := h.five_values hm
  have ht : v.τ ≤ 2/5 := by linarith only [hσ,h.cap5]
  have hb : v.b ≤ v.d*v.τ := by
    linarith only [h.bu,hu,h.tau0,mul_le_mul_of_nonneg_right h.half h.tau0]
  have e := h.five_high hm (q:=0)
    (by linarith only [h.upper_end h.left,hσ])
    (by linarith only [h.upper_end h.right,hσ])
  rw [zero_mul, add_zero] at e
  have hq : v.τ*(1-v.τ) ≤ 3/26 := by
    apply le_of_mul_le_mul_left _ h.dpos
    linarith only [e,mul_le_mul_of_nonneg_left hb h.p0]
  refine ⟨?_,e⟩
  by_contra! h'
  linarith only [hq,mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 1-1/6-v.τ by linarith only [ht])]

lemma five_limit (hm : v.m = 2) : v.τ ≤ 3/26+v.b := by
  obtain ⟨ht,ha⟩ := h.five_short hm
  obtain ⟨_,hl,hr⟩ := h.five hm
  have he := (h.five_values hm).1
  have hpd : v.p*v.b/2 ≤ v.d*v.b := by
    have hg : v.g ≤ 1 := sub_le_self _ h.x0.le
    have hp := (h.ps.trans (mul_le_of_le_one_left h.s0 hg)).trans h.s1
    linarith only [mul_le_mul_of_nonneg_right hp h.b0,mul_le_mul_of_nonneg_right h.half h.b0]
  apply le_of_mul_le_mul_left _ h.dpos
  rcases le_total v.τ (v.p/2) with e | e
  · linarith only [ha,hpd,mul_le_mul_of_nonneg_left e (mul_nonneg h.dpos.le h.tau0)]
  · unfold P d at hl hr
    have hq := h.five_high hm (q:=v.τ-v.p/2)
      (by linarith only [hl,he]) (by linarith only [hr,he])
    have H : v.d*v.τ ≤ v.T-2*v.τ := by
      unfold T
      linarith only [ht,h.b0,mul_le_mul_of_nonneg_right h.half
        (show 0 ≤ 1-v.τ by linarith only [ht])]
    linarith only [hq,hpd,mul_le_mul_of_nonneg_left H (sub_nonneg.mpr e)]

theorem no_five (hm : v.m = 2) : False := by
  obtain ⟨_,hσ,hu⟩ := h.five_values hm
  have hf := h.affine
  have he := h.exact_b
  rw [g,x,hm,hσ,hu] at hf he
  unfold phi psi cost at hf
  have hs : 8*v.b ≤ (1-v.s)/2 := by
    linarith only [he, mul_le_mul_of_nonneg_right (h.five_short hm).1.le (sub_nonneg.mpr h.s1)]
  linarith only [hf,hs,h.b0,h.five_limit hm,sq_nonneg v.τ]

end Ptolemy.Block.Positive
