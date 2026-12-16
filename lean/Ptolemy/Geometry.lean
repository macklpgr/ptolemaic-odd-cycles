import Ptolemy.Windows

/-!
# From individual distances to block inequalities

The path estimate uses the chord between the two internal labels in
place of the intervening walk. The routed four-point bound is sufficient.
The summation removes the diagonal explicitly to retain the factor m-1.
-/

namespace Ptolemy.Table
open Finset
variable {n : ℕ} (t : Table n)

lemma pair_sum (A : Window) (p : ℝ) (g : ℕ → ℝ)
    (h : ∀ a < A.len, ∀ b < A.len,
      p*t.d (A.start+a) (A.start+b) ≤ g (A.start+a) + g (A.start+b)) :
    p*t.W A ≤ (A.size-1)*A.sum g := by
  have inner : ∀ a ∈ range A.len,
      p*t.row (A.start+a) A ≤ A.size*g (A.start+a) + A.sum g - 2*g (A.start+a) := by
    intro a ha
    have step : ∀ b ∈ range A.len, p*t.d (A.start+a) (A.start+b) ≤
        g (A.start+a) + g (A.start+b) - (if a = b then 2*g (A.start+a) else 0) := by
      intro b hb
      by_cases hab : a = b
      · subst b; rw [if_pos rfl, t.diag]; ring_nf; exact le_rfl
      · rw [if_neg hab, sub_zero]
        exact h a (mem_range.mp ha) b (mem_range.mp hb)
    have hb := sum_le_sum step
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_add_distrib, sum_const,
      sum_ite_eq, if_pos ha, card_range, nsmul_eq_mul] at hb
    exact hb
  have hs := sum_le_sum inner
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  change p*t.total A A ≤ A.size*A.sum g + A.size*A.sum g - 2*A.sum g at hs
  unfold W
  linarith only [hs]

lemma route (A : Window) (i : ℕ) : t.W A ≤ (A.size-1)*t.row i A := by
  have h := t.pair_sum A 1 (t.d i) (by
    intro a _ b _
    rw [one_mul, t.symm i (A.start+a)]
    exact t.tri _ i _)
  rwa [one_mul] at h

lemma row_triangle (A : Window) (i j : ℕ) :
    A.size*t.d i j ≤ t.row i A + t.row j A := by
  have h : A.sum (fun _ => t.d i j) ≤ A.sum (fun a => t.d i a + t.d j a) := by
    apply Window.mono
    intro a _
    rw [t.symm j]
    exact t.tri _ _ _
  rwa [Window.const, Window.add] at h

lemma row_diff (A : Window) (i j : ℕ) :
    t.row i A - t.row j A ≤ A.size*t.d i j := by
  have h : A.sum (fun a => t.d i a - t.d j a) ≤ A.sum (fun _ => t.d i j) := by
    apply Window.mono
    intro a _
    exact sub_le_iff_le_add.mpr (t.tri _ _ _)
  rwa [Window.const, Window.sub] at h

lemma pt_sum (A B : Window) (i j : ℕ) :
    t.d i j * t.total A B ≤ t.row i A * t.row j B + t.row j A * t.row i B := by
  have inner (a : ℕ) : t.d i j * t.row a B ≤
      t.d i a * t.row j B + t.d j a * t.row i B := by
    unfold row
    rw [← Window.mul, ← Window.mul, ← Window.mul, ← Window.add]
    exact B.mono fun _ _ => t.pt i j a _
  unfold total
  rw [← Window.mul]
  refine (A.mono (g := fun a => t.d i a * t.row j B + t.d j a * t.row i B)
    (fun a _ => inner _)).trans_eq ?_
  rw [Window.add, Window.mul', Window.mul']
  rfl

lemma split_walk (i a b : ℕ) (hab : a ≤ b) :
    t.walk i a + t.d (i+a) (i+b) ≤ t.walk i b := by
  have h := t.chord (i+a) (b-a)
  rw [Nat.add_assoc, Nat.add_sub_of_le hab] at h
  have he := t.walk_add i a (b-a)
  rw [Nat.add_sub_of_le hab] at he
  linarith only [h, he]

lemma through (i a k : ℕ) (ha : a ≤ k) :
    t.d i (i+a) + t.d (i+k) (i+a) ≤ t.walk i k := by
  rw [t.symm (i+k)]
  exact (add_le_add (t.chord i a) le_rfl).trans (t.split_walk i a k ha)

lemma row_walk (i k : ℕ) :
    t.row i ⟨i+1,k⟩ + t.row (i+(k+1)) ⟨i+1,k⟩ ≤ (k:ℝ)*t.walk i (k+1) := by
  let A := Window.mk (i+1) k
  change A.sum (t.d i) + A.sum (t.d (i+(k+1))) ≤ A.size*t.walk i (k+1)
  rw [← Window.add, ← Window.const]
  apply Window.mono
  intro a ha
  change a < k at ha
  simp only [A, Nat.add_assoc]
  exact t.through i (1+a) _ (by omega)

/-- The mixed products of the two savings cancel. -/
lemma ordered_pair {i j v w : ℕ} {P : ℝ}
    (hv : t.d i v + t.d j v ≤ P) (hw : t.d i w + t.d j w ≤ P)
    (hvw : t.d i v + t.d v w + t.d j w ≤ P) (hs : P + t.d i j ≤ 2) :
    (P-t.d i j)*t.d v w ≤ (P-t.d i v-t.d j v) + (P-t.d i w-t.d j w) := by
  let G := P-t.d i v-t.d j v
  let H := P-t.d i w-t.d j w
  have hg : 0 ≤ G := by unfold G; linarith only [hv]
  have hh : 0 ≤ H := by unfold H; linarith only [hw]
  have pt := t.pt i w j v
  rw [t.symm w v, t.symm w j] at pt
  have e1 : t.d v w - H ≤ t.d i w - t.d i v := by unfold H; linarith only [hvw]
  have e2 : t.d v w - G ≤ t.d j v - t.d j w := by unfold G; linarith only [hvw]
  have a : 2*t.d j v ≤ P+t.d i j-G := by
    have h := t.tri j i v
    rw [t.symm j i] at h
    unfold G
    linarith only [h]
  have b : 2*(t.d i v + t.d v w) ≤ P+t.d i j+H := by
    unfold H
    linarith only [hvw, t.tri i j w]
  have eg : G = P-t.d i v-t.d j v := rfl
  have hc : (P-t.d i j)*t.d v w ≤ t.d j v*H + (t.d i v + t.d v w)*G := by
    linarith only [pt, mul_le_mul_of_nonneg_right e1 (t.nonneg j v),
      mul_le_mul_of_nonneg_right e2 (t.nonneg i v), congrArg (fun q => t.d v w*q) eg]
  change _ ≤ G+H
  linarith only [hc, mul_le_mul_of_nonneg_right a hh, mul_le_mul_of_nonneg_right b hg,
    mul_le_mul_of_nonneg_right hs (add_nonneg hg hh)]

theorem path (i k : ℕ) (hs : t.walk i (k+1) + t.d i (i+(k+1)) ≤ 2) :
    (t.walk i (k+1)-t.d i (i+(k+1))) * t.W ⟨i+1,k⟩ ≤
    ((k:ℝ)-1) * ((k:ℝ)*t.walk i (k+1) - t.row i ⟨i+1,k⟩ - t.row (i+(k+1)) ⟨i+1,k⟩) := by
  let P := t.walk i (k+1)
  let j := i+(k+1)
  let g := fun v => P-t.d i v-t.d j v
  have ordered (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k+1) :
      (P-t.d i j)*t.d (i+a) (i+b) ≤ g (i+a) + g (i+b) := by
    apply t.ordered_pair (t.through i a _ (hab.trans hb)) (t.through i b _ hb) _ hs
    rw [t.symm (i+(k+1))]
    linarith only [t.chord i a, t.split_walk i a b hab, t.split_walk i b (k+1) hb]
  have hp := t.pair_sum ⟨i+1,k⟩ (P-t.d i j) g (by
    intro a ha b hb
    change a < k at ha
    change b < k at hb
    simp only [Nat.add_assoc]
    rcases le_total (1+a) (1+b) with h | h
    · exact ordered _ _ h (by omega)
    · rw [t.symm (i+(1+a)), add_comm (g _)]
      exact ordered _ _ h (by omega))
  unfold g at hp
  rw [Window.sub, Window.sub, Window.const] at hp
  exact hp


/-- The same arc argument bounds each mean from its corresponding end. -/
lemma end_means (i k : ℕ) (a : ℕ) (ha : a = i ∨ a = i+(k+1)) :
    t.W ⟨i+1,k⟩ ≤ ((k:ℝ)-1)*((k:ℝ)*((t.walk i (k+1)+t.d i (i+(k+1)))/2)
                          - t.row a ⟨i+1,k⟩) := by
  let j := i+(k+1)
  let P := t.walk i (k+1)
  let g := fun v => (P+t.d i j)/2-t.d a v
  have ordered (u v : ℕ) (huv : u ≤ v) (hv : v ≤ k+1) :
      1*t.d (i+u) (i+v) ≤ g (i+u) + g (i+v) := by
    have h : t.d i (i+u) + t.d (i+u) (i+v) + t.d j (i+v) ≤ P := by
      rw [t.symm j]
      unfold P j
      linarith only [t.chord i u, t.split_walk i u v huv, t.split_walk i v (k+1) hv]
    unfold g
    rcases ha with e | e
    · rw [e]
      linarith only [h, t.tri i j (i+v)]
    · change a = j at e
      rw [e]
      have b := t.tri j i (i+u)
      rw [t.symm j i] at b
      linarith only [h,b]
  have hp := t.pair_sum ⟨i+1,k⟩ 1 g (by
    intro u hu v hv
    change u < k at hu
    change v < k at hv
    simp only [Nat.add_assoc]
    rcases le_total (1+u) (1+v) with h | h
    · exact ordered _ _ h (by omega)
    · rw [t.symm (i+(1+u)), add_comm (g _)]
      exact ordered _ _ h (by omega))
  unfold g at hp
  rw [one_mul, Window.sub, Window.const] at hp
  exact hp

lemma one_label (i : ℕ) : t.W ⟨i,1⟩ = 0 := by
  simp [W, total, row, Window.sum, t.diag]

lemma two_labels (i : ℕ) : t.W ⟨i,2⟩ = t.edge i := by
  rw [t.W_succ i 1, t.one_label]
  simp [row, Window.sum, edge, t.symm i (i+1)]

lemma two_ends (i : ℕ) (h : ∀ k, t.W ⟨i+1,2⟩ ≤ t.W ⟨k,2⟩) :
    t.row i ⟨i+1,2⟩ ≤ 2*t.walk i 3-3*t.W ⟨i+1,2⟩ ∧
    t.row (i+3) ⟨i+1,2⟩ ≤ 2*t.walk i 3-3*t.W ⟨i+1,2⟩ := by
  simp only [two_labels] at *
  have w : t.walk i 3 = t.edge i + t.edge (i+1) + t.edge (i+2) := by
    simp [walk, Window.sum, Finset.sum_range_succ]
  have R (j : ℕ) : t.row j ⟨i+1,2⟩ = t.d j (i+1) + t.d j (i+2) := by
    simp [row, Window.sum, Finset.sum_range_succ]
  rw [R,R,w,t.symm (i+3) (i+1),t.symm (i+3) (i+2)]
  have h₁ := h i
  have h₂ := h (i+2)
  unfold edge at *
  constructor <;> linarith only [h₁,h₂,t.tri i (i+1) (i+2),t.tri (i+1) (i+2) (i+3)]

end Ptolemy.Table
