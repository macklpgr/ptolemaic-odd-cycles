import Ptolemy.Inequality

/-!
# Lifting equality to labels

The display starts at an endpoint i, then takes m labels in A, the
endpoint j, and m-1 labels in B. Exactly one endpoint joins B. The
other is the singleton. This describes the two possible choices of
endpoint without a preferred orientation of the cycle.
-/

noncomputable section
namespace Ptolemy

def Window.In (A : Window) (i : ℕ) := ∃ k < A.len, i = A.start+k

lemma Window.on_const {A : Window} {f : ℕ → ℝ} {z : ℝ}
    (h : ∀ i, A.In i → f i = z) : A.sum f = A.size*z := by
  rw [← A.const]
  exact Finset.sum_congr rfl fun k hk => h _ ⟨k, Finset.mem_range.mp hk, rfl⟩

namespace Table
variable {n : ℕ} (t : Table n)

lemma collapsed {A : Window} (h : t.W A = 0) {i j : ℕ} (hi : A.In i) (hj : A.In j) :
    t.d i j = 0 := by
  have ht : t.total A A = 0 := by unfold W at h; linarith only [h]
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, rfl⟩ := hj
  have hz : t.row (A.start+a) A = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.range A.len) (fun k _ => t.row_nn (A.start+k) A)).mp ht a
      (Finset.mem_range.mpr ha)
  exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.range A.len) (fun k _ => t.nonneg (A.start+a) (A.start+k))).mp
    hz b (Finset.mem_range.mpr hb)

lemma same {i j : ℕ} (h : t.d i j = 0) (k : ℕ) : t.d k i = t.d k j := by
  have hs := t.symm i j
  linarith only [t.tri k i j, t.tri k j i, h, hs]

lemma flat_row {A : Window} (h : t.W A = 0) (k : ℕ) {a : ℕ} (ha : A.In a) :
    t.row k A = A.size*t.d k a :=
  Window.on_const fun _ hi => t.same (t.collapsed h hi ha) k

lemma flat_total {A B : Window} (h : t.W A = 0) (g : t.W B = 0)
    {a b : ℕ} (ha : A.In a) (hb : B.In b) :
    t.total A B = A.size*(B.size*t.d a b) := by
  apply Window.on_const
  intro k hk
  rw [t.flat_row g k hb, t.symm k, t.symm a, t.same (t.collapsed h hk ha)]

/-- Values of the four endpoint-to-interior distances, in the order
i to A, j to A, i to B, j to B. -/
def Ends (i j : ℕ) (A B : Window) (L R z Z : ℝ) : Prop :=
  (∀ k, A.In k → t.d i k = L ∧ t.d j k = R) ∧
  (∀ k, B.In k → t.d i k = z ∧ t.d j k = Z)

structure Runs (i j : ℕ) (A B : Window) (D X : ℝ) : Prop where
  chord : t.d i j = D
  sameA : ∀ a, A.In a → ∀ a', A.In a' → t.d a a' = 0
  sameB : ∀ b, B.In b → ∀ b', B.In b' → t.d b b' = 0
  across : ∀ a, A.In a → ∀ b, B.In b → t.d a b = X
  ends : t.Ends i j A B X D 0 D ∨ t.Ends i j A B D X D 0

def Pattern (m : ℕ) : Prop :=
  ∃ (i : ℕ) (D X : ℝ), 0 < D ∧ ((m:ℝ)+1)*X = (2*(m:ℝ)+1)*D ∧
    t.Runs i (i+(m+1)) ⟨i+1,m⟩ ⟨i+(m+1)+1,m-1⟩ D X

lemma unscale_ends {a : ℝ} (ha : 0 < a) {i j : ℕ} {A B : Window} {L R z Z : ℝ}
    (h : (t.scaled a ha.le).Ends i j A B L R z Z) :
    t.Ends i j A B (L/a) (R/a) (z/a) (Z/a) := by
  constructor
  · intro k hk
    obtain ⟨h₁,h₂⟩ := h.1 k hk
    rw [← h₁, ← h₂]
    simp [scaled, ha.ne']
  · intro k hk
    obtain ⟨h₁,h₂⟩ := h.2 k hk
    rw [← h₁, ← h₂]
    simp [scaled, ha.ne']

lemma unscale_pattern {a : ℝ} (ha : 0 < a) {m : ℕ} (h : (t.scaled a ha.le).Pattern m) :
    t.Pattern m := by
  obtain ⟨i,D,X,hd,he,f⟩ := h
  refine ⟨i, D/a, X/a, div_pos hd ha, ?_, ?_⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, he]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← f.chord]; simp [scaled, ha.ne']
  · intro k hk l hl
    exact (mul_eq_zero.mp (f.sameA k hk l hl)).resolve_left ha.ne'
  · intro k hk l hl
    exact (mul_eq_zero.mp (f.sameB k hk l hl)).resolve_left ha.ne'
  · intro k hk l hl
    rw [← f.across k hk l hl]; simp [scaled, ha.ne']
  · rcases f.ends with e | e
    · exact Or.inl (by simpa only [zero_div] using t.unscale_ends ha e)
    · exact Or.inr (by simpa only [zero_div] using t.unscale_ends ha e)

end Table

namespace Cut
variable {n : ℕ} {t : Table n} (c : Cut t)

lemma pattern (h : c.v.Shape) : t.Pattern c.m := by
  have ha : t.W c.A = 0 := by rw [← c.insideA, h.a, mul_zero]
  have hb : t.W c.B = 0 := by rw [← c.insideB, h.y, mul_zero]
  have he : t.Ends c.i c.j c.A c.B c.v.L c.v.R c.v.z c.v.Z := by
    constructor
    · intro k hk
      exact ⟨mul_left_cancel₀ c.M0.ne' ((t.flat_row ha c.i hk).symm.trans c.leftA.symm),
        mul_left_cancel₀ c.M0.ne' ((t.flat_row ha c.j hk).symm.trans c.rightA.symm)⟩
    · intro k hk
      have hl := t.flat_row hb c.i hk
      have hr := t.flat_row hb c.j hk
      rw [c.sizeB] at hl hr
      exact ⟨mul_left_cancel₀ c.M1.ne' (hl.symm.trans c.leftB.symm),
        mul_left_cancel₀ c.M1.ne' (hr.symm.trans c.rightB.symm)⟩
  refine ⟨c.i, c.v.d, c.v.X, h.d, h.scale, c.dist.symm, fun _ hk _ hl => t.collapsed ha hk hl,
    fun _ hk _ hl => t.collapsed hb hk hl, ?_, ?_⟩
  · intro a h₁ b h₂
    have eq := t.flat_total ha hb h₁ h₂
    rw [c.sizeB, ← mul_assoc, ← c.between] at eq
    exact mul_left_cancel₀ (mul_pos c.M0 c.M1).ne' eq.symm
  · rcases h.merge with ⟨hz,hZ,hL,hR⟩ | ⟨hZ,hz,hR,hL⟩
    · rw [hz, hZ, hL, hR] at he
      exact Or.inl he
    · rw [hz, hZ, hL, hR] at he
      exact Or.inr he

end Cut

namespace Table
variable {n : ℕ} (t : Table n)

theorem normalized_rigidity {m : ℕ} (hm : 2 ≤ m) (len : 2*m+1 = n) (per : t.walk 0 n = 2)
    {C : ℝ} (h : t.Caps 0 C) (he : price m*C ≤ t.complement) : t.Pattern m := by
  have hn : 0 < n := by omega
  obtain ⟨i, hi⟩ := t.least hn m
  let c : Cut t := ⟨m, i, hm, len, per, hi⟩
  have ht : c.v.Tight C := by
    refine ⟨c.valid, c.upper (t.caps_nonneg hn h) h, ?_⟩
    rw [Block.E, c.count, ← per]
    exact he
  exact c.pattern ht.shape

theorem rigidity {m : ℕ} (hm : 2 ≤ m) (len : 2*m+1 = n) (hs : 0 < t.walk 0 n)
    {C : ℝ} (h : t.Caps 0 C) (he : price m*C ≤ t.complement) : t.Pattern m := by
  let a := 2/t.walk 0 n
  have ha : 0 < a := by unfold a; positivity
  have per : (t.scaled a ha.le).walk 0 n = 2 := by
    rw [t.scaled_walk]
    exact div_mul_cancel₀ _ hs.ne'
  apply t.unscale_pattern ha
  apply (t.scaled a ha.le).normalized_rigidity hm len per (t.scaled_caps h a ha.le)
  rw [t.scaled_complement, mul_left_comm]
  exact mul_le_mul_of_nonneg_left he ha.le

end Table
end Ptolemy
