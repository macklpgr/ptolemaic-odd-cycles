import Ptolemy.Five

namespace Ptolemy.Block

/-- Consequences of the three weak comparisons, including all zero slacks. -/
structure Flat (v : Block) : Prop where
  a : v.a = 0
  y : v.y = 0
  u : v.u = 0
  b : v.b = 0
  G : v.G = 0
  H : v.H = 0
  A : v.L + v.R = v.P
  B : v.z + v.Z = v.d
  exactBase : v.K*v.Q (v.m+1) v.m 1 1 = v.E

theorem NoGain.flat {v : Block} (h : v.NoGain) : v.Flat := by
  have ha : v.a = 0 := by
    apply le_antisymm _ h.a0
    by_contra! hp
    have H : v.Positive := ⟨h,hp⟩
    by_cases h8 : 8 ≤ v.m
    · exact exclude (H.feasible h8)
    rcases h.cases with hm|hm|hm|hm|hm|hm|hm
    · exact H.no_five hm
    all_goals exact H.intermediate (by linarith only [hm]) (by linarith only [hm,h8])
  have ht := h.u0
  rw [u, N, ha] at ht
  have hy : v.y = 0 := by
    apply le_antisymm _ h.y0
    apply le_of_mul_le_mul_left _ h.m1
    linarith only [ht]
  have hu : v.u = 0 := by simp [u, N, ha, hy]
  have hb : v.b = 0 := by linarith only [h.b0, h.bu, hu]
  have hH : v.H = 0 := by
    linarith only [h.H0, h.budget, hb, hu, mul_nonneg h.p0 (div_nonneg h.N0 h.g0.le)]
  have hm : 0 < v.m+1 := by linarith only [h.size]
  have hA : v.L+v.R = v.P := by
    apply le_antisymm h.endsA
    apply le_of_mul_le_mul_left _ hm
    linarith only [h.base, v.base_identity, hu, hb, hH]
  have hB : v.z+v.Z = v.d := by
    have hT := h.endsB
    rw [T, hb] at hT
    linarith only [hT, h.triangleB]
  have hG : v.G = 0 := by rw [G, ← hA]; ring
  refine ⟨ha, hy, hu, hb, hG, hH, hA, hB, ?_⟩
  have e := h.margin_eq 0
  rw [add_zero, sub_zero] at e
  have he : v.margin 0 = 0 := by rw [base_identity, hu, hb, hH, ← hA]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (e.symm.trans he)).resolve_left hm.ne')

/-- At least one of the three specified laws reaches E/K. -/
theorem three_laws {v : Block} (h : v.Valid) :
    v.E ≤ v.K*v.Q v.m (v.m-1) 1 1 ∨
    v.E ≤ v.K*v.Q (v.m+1) v.m 1 1 ∨
    v.E ≤ v.K*v.Q (v.m+1-v.lam) (v.m+v.lam) 1 1 := by
  by_contra! bad
  obtain ⟨hu, hb, ht⟩ := bad
  have hm : 0 ≤ v.m+1 := by linarith only [h.size]
  have hn : v.NoGain := by
    refine ⟨h, hu.le, ?_, ?_⟩
    · rw [h.margin_eq, sub_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr hb.le)
    · rw [h.margin_eq]
      exact mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr ht.le)
  exact hb.ne hn.flat.exactBase

end Ptolemy.Block
