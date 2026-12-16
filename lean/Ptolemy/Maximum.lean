import Ptolemy.Tripod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Attainment and the equality criterion

Weights are functions on the natural labels. Only the first n entries
are read. For compactness we can require every entry to belong to [0,1],
since the unused tail can always be replaced by zero.
-/

namespace Ptolemy.Table
open Finset
variable {n : ℕ} (t : Table n)

def Probability (n : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ (Window.mk 0 n).sum w = 1

def Maximum (C : ℝ) : Prop :=
  t.Caps 0 C ∧ ∃ w, Probability n w ∧ t.energy 0 w = C

lemma energy_continuous : Continuous (t.energy 0) := by
  unfold energy Window.applyWeight Window.sum
  apply Continuous.mul continuous_const
  apply continuous_finset_sum
  intro i _
  apply Continuous.mul (continuous_apply _)
  apply continuous_finset_sum
  intro j _
  exact (continuous_apply _).mul continuous_const

lemma mass_continuous (n : ℕ) : Continuous (Window.mk 0 n).sum := by
  unfold Window.sum
  apply continuous_finset_sum
  intro k _
  exact continuous_apply _

lemma energy_congr {v w : ℕ → ℝ} (h : ∀ k < n, v k = w k) : t.energy 0 v = t.energy 0 w := by
  simp only [energy, Window.applyWeight, Window.sum, Nat.zero_add]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [h j (mem_range.mp hj)]

theorem maximum_exists (hn : 0 < n) : ∃ C, t.Maximum C := by
  let K := Set.Icc (0 : ℕ → ℝ) 1 ∩ {w | (Window.mk 0 n).sum w = 1}
  have hc : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_eq (mass_continuous n) continuous_const)
  have hne : K.Nonempty := by
    let u := fun _ : ℕ => 1/(n:ℝ)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨u, ⟨fun k => ?_, fun k => ?_⟩, ?_⟩
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by simpa using hn')
    · change (Window.mk 0 n).sum u = 1
      unfold u
      rw [Window.const, Window.size]
      exact mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn hne t.energy_continuous.continuousOn
  refine ⟨t.energy 0 u, ?_, u, ⟨hu.1.1, hu.2⟩, rfl⟩
  intro w hw hs
  let v := fun k => if k < n then w k else 0
  have he : ∀ k < n, v k = w k := fun _ hk => if_pos hk
  have hv : v ∈ K := by
    refine ⟨⟨fun k => ?_, fun k => ?_⟩, ?_⟩
    · change 0 ≤ v k
      unfold v; split <;> [exact hw k; exact le_rfl]
    · change v k ≤ 1
      by_cases hk : k < n
      · rw [he k hk, ← hs]
        simp only [Window.sum, Nat.zero_add]
        exact single_le_sum (fun i _ => hw i) (mem_range.mpr hk)
      · simp [v, hk]
    · change (Window.mk 0 n).sum v = 1
      rw [← hs]
      simp only [Window.sum, Nat.zero_add]
      exact sum_congr rfl (fun k hk => he k (mem_range.mp hk))
  rw [← t.energy_congr he]
  exact hm hv

lemma equality_of_pattern {m : ℕ} (hm : 2 ≤ m) (len : 2*m+1 = n) {C : ℝ}
    (h : t.Maximum C) (p : t.Pattern m) : t.complement = price m*C := by
  obtain ⟨i,D,X,hD,hr,r⟩ := p
  let c : Display t := ⟨m,i,D,X,hm,len,hD,hr,r⟩
  apply le_antisymm (t.bound hm len h.1)
  obtain ⟨w, hw, he⟩ := h.2
  have hle : C ≤ c.value := he ▸ c.caps w hw.1 hw.2
  have hp : 0 ≤ price m := by
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    have : 0 ≤ (m:ℝ)-1 := by linarith
    unfold price
    positivity
  exact (mul_le_mul_of_nonneg_left hle hp).trans_eq c.objective.symm

theorem equality_iff {m : ℕ} (hm : 2 ≤ m) (len : 2*m+1 = n) (hs : 0 < t.walk 0 n)
    {C : ℝ} (h : t.Maximum C) : t.complement = price m*C ↔ t.Pattern m :=
  ⟨fun he => t.rigidity hm len hs h.1 he.ge, t.equality_of_pattern hm len h⟩

end Ptolemy.Table
