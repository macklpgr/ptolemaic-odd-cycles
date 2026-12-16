import Ptolemy.Sampling

/-!
# The odd-cycle inequality

The hypothesis on C quantifies over probability weights on the first n
labels. Any common upper bound suffices. This formulation avoids a
separate compactness argument for existence of a maximizing law.
-/

noncomputable section
namespace Ptolemy

def price (m : ℕ) : ℝ := ((m:ℝ)-1)*(2*(m:ℝ)+3)^2 / (4*((m:ℝ)+1))

namespace Table
variable {n : ℕ} (t : Table n)

def complement := t.W ⟨0,n⟩ - t.walk 0 n

def scaled (a : ℝ) (ha : 0 ≤ a) : Table n where
  d i j := a*t.d i j
  diag i := by rw [t.diag, mul_zero]
  nonneg i j := mul_nonneg ha (t.nonneg i j)
  symm i j := by rw [t.symm i j]
  tri i j k := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (t.tri i j k) ha
  pt i j k l := by
    linarith only [mul_le_mul_of_nonneg_left (t.pt i j k l) (sq_nonneg a)]
  period i j := by rw [t.period]

lemma scaled_walk (a : ℝ) (ha : 0 ≤ a) (s k : ℕ) :
    (t.scaled a ha).walk s k = a*t.walk s k := by
  exact Window.mul _ a t.edge

lemma scaled_W (a : ℝ) (ha : 0 ≤ a) (A : Window) :
    (t.scaled a ha).W A = a*t.W A := by
  simp only [W, total, row, scaled, Window.mul]
  ring

lemma scaled_complement (a : ℝ) (ha : 0 ≤ a) :
    (t.scaled a ha).complement = a*t.complement := by
  rw [complement, t.scaled_W, t.scaled_walk, complement, mul_sub]

lemma scaled_caps {C : ℝ} (h : t.Caps 0 C) (a : ℝ) (ha : 0 ≤ a) :
    (t.scaled a ha).Caps 0 (a*C) := by
  intro w hw hs
  have eq : (t.scaled a ha).energy 0 w = a*t.energy 0 w := by
    have e (k : ℕ) : (Window.mk 0 n).applyWeight w ((t.scaled a ha).d k) =
        a*(Window.mk 0 n).applyWeight w (t.d k) := by
      simp only [Window.applyWeight, scaled, mul_left_comm (w _) a, Window.mul]
    simp only [energy, e]
    unfold Window.applyWeight
    rw [mul_left_comm a 2]
    congr 1
    rw [← Window.mul]
    unfold Window.sum
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left (h w hw hs) ha

lemma caps_nonneg {C : ℝ} (hn : 0 < n) (h : t.Caps 0 C) : 0 ≤ C := by
  have hu : 0 ≤ t.energy 0 (fun _ => 1) := by
    simp only [energy, Window.applyWeight, one_mul]
    exact mul_nonneg (by norm_num) (t.total_nn _ _)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := t.normalize h (fun _ => 1) (fun _ => zero_le_one)
    (by simp [Window.const, Window.size]) hp
  exact (div_nonneg hu (sq_nonneg _)).trans he

lemma zero_perimeter (h : t.walk 0 n = 0) : t.complement = 0 := by
  have he (i k : ℕ) (hk : k ≤ n) : t.d i (i+k) = 0 := by
    have hw := t.walk_add i k (n-k)
    rw [Nat.add_sub_of_le hk, t.walk_all, h] at hw
    have hn : 0 ≤ t.walk (i+k) (n-k) := Window.nn _ (fun j => t.nonneg j (j+1))
    linarith only [t.chord i k, hw, hn, t.nonneg i (i+k)]
  have hz (i j : ℕ) (hi : i < n) (hj : j < n) : t.d i j = 0 := by
    have ha := he 0 i hi.le
    have hb := he 0 j hj.le
    rw [Nat.zero_add, t.symm] at ha
    rw [Nat.zero_add] at hb
    linarith only [ha, hb, t.tri i 0 j, t.nonneg i j]
  have hw : t.total ⟨0,n⟩ ⟨0,n⟩ = 0 := by
    simp only [total, row, Window.sum, Nat.zero_add]
    apply Finset.sum_eq_zero
    intro i hi
    exact Finset.sum_eq_zero (fun j hj => hz i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
  rw [complement, W, hw, h, zero_div, sub_zero]

theorem normalized {m : ℕ} (hm : 2 ≤ m) (len : 2*m+1 = n) (per : t.walk 0 n = 2)
    {C : ℝ} (h : t.Caps 0 C) : t.complement ≤ price m*C := by
  have hn : 0 < n := by omega
  obtain ⟨i, hi⟩ := t.least hn m
  let c : Cut t := ⟨m, i, hm, len, per, hi⟩
  have he := Block.bound c.valid (c.upper (t.caps_nonneg hn h) h)
  rw [Block.E, c.count, ← per] at he
  exact he

/-- Any bound on all probability laws bounds the complement objective.
The perimeter may vanish. -/
theorem bound {m : ℕ} (hm : 2 ≤ m) (len : 2*m+1 = n) {C : ℝ}
    (h : t.Caps 0 C) : t.complement ≤ price m*C := by
  have hp : 0 ≤ t.walk 0 n := Window.nn _ (fun j => t.nonneg j (j+1))
  rcases hp.eq_or_lt with hz | hs
  · rw [t.zero_perimeter hz.symm]
    have hm' : 0 ≤ (m:ℝ)-1 := by
      have : (2:ℝ) ≤ m := by exact_mod_cast hm
      linarith
    apply mul_nonneg _ (t.caps_nonneg (by omega) h)
    unfold price
    positivity
  · let a := 2/t.walk 0 n
    have ha : 0 < a := by unfold a; positivity
    have per : (t.scaled a ha.le).walk 0 n = 2 := by
      rw [t.scaled_walk]
      exact div_mul_cancel₀ _ hs.ne'
    have e := (t.scaled a ha.le).normalized hm len per (t.scaled_caps h a ha.le)
    rw [t.scaled_complement, mul_left_comm (price m)] at e
    exact le_of_mul_le_mul_left e ha

end Table
end Ptolemy
