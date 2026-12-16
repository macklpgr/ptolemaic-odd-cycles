import Ptolemy.Rigidity

/-!
# Collapsing a law to three sites

All weights on either constant block can be collected at one label.
The resulting expression depends only on the two long-block masses
and the mass of the singleton. No stationarity assumption is used here.
-/

noncomputable section
namespace Ptolemy

def tripod (D X a b c : ℝ) := 4*(X*a*b + D*(a+b)*c)

lemma Window.weight_const {A : Window} {w f : ℕ → ℝ} {z : ℝ}
    (h : ∀ k, A.In k → f k = z) : A.applyWeight w f = A.sum w * z := by
  rw [← Window.mul']
  unfold applyWeight Window.sum
  apply Finset.sum_congr rfl
  intro k hk
  simp only [h _ ⟨k, Finset.mem_range.mp hk, rfl⟩]

namespace Table
variable {n : ℕ} {t : Table n} {i j : ℕ} {A B : Window} {D X : ℝ}

lemma Runs.weighted (r : t.Runs i j A B D X)
    (split : ∀ f, (Window.mk i n).sum f = f i + A.sum f + (f j + B.sum f))
    {L R z Z : ℝ} (e : t.Ends i j A B L R z Z) (w : ℕ → ℝ) :
    t.energy i w = 4*(X*A.sum w*B.sum w + D*w i*w j +
      A.sum w*(w i*L+w j*R) + B.sum w*(w i*z+w j*Z)) := by
  let F := Window.mk i n
  let f := fun k => F.applyWeight w (t.d k)
  have step (g : ℕ → ℝ) : F.applyWeight w g =
      w i*g i + A.applyWeight w g + (w j*g j + B.applyWeight w g) := split _
  have fi : f i = A.sum w*L + (w j*D + B.sum w*z) := by
    unfold f
    rw [step, t.diag, r.chord,
      Window.weight_const (z := L) (fun k hk => (e.1 k hk).1),
      Window.weight_const (z := z) (fun k hk => (e.2 k hk).1)]
    ring
  have fj : f j = w i*D + A.sum w*R + B.sum w*Z := by
    unfold f
    rw [step, t.diag, t.symm j i, r.chord,
      Window.weight_const (z := R) (fun k hk => (e.1 k hk).2),
      Window.weight_const (z := Z) (fun k hk => (e.2 k hk).2)]
    ring
  have fa : ∀ k, A.In k → f k = w i*L+w j*R+B.sum w*X := by
    intro k hk
    unfold f
    rw [step, t.symm k i, t.symm k j, (e.1 k hk).1, (e.1 k hk).2,
      Window.weight_const (r.sameA k hk), Window.weight_const (r.across k hk)]
    ring
  have fb : ∀ k, B.In k → f k = w i*z+w j*Z+A.sum w*X := by
    intro k hk
    have h : ∀ l, A.In l → t.d k l = X := fun l hl => (t.symm _ _).trans (r.across l hl k hk)
    unfold f
    rw [step, t.symm k i, t.symm k j, (e.2 k hk).1, (e.2 k hk).2,
      Window.weight_const h, Window.weight_const (r.sameB k hk)]
    ring
  change 2*F.applyWeight w f = _
  rw [step, fi, fj, Window.weight_const fa, Window.weight_const fb]
  ring

lemma Runs.collect (r : t.Runs i j A B D X)
    (split : ∀ f, (Window.mk i n).sum f = f i + A.sum f + (f j + B.sum f)) (w : ℕ → ℝ) :
    t.energy i w = tripod D X (A.sum w) (B.sum w + w i) (w j) ∨
    t.energy i w = tripod D X (A.sum w) (B.sum w + w j) (w i) := by
  rcases r.ends with e | e
  · left; rw [r.weighted split e, tripod]; ring
  · right; rw [r.weighted split e, tripod]; ring

lemma constant_walk (t : Table n) {k : ℕ} (hk : 0 < k) (i : ℕ) {L R : ℝ}
    (same : ∀ a, (Window.mk (i+1) k).In a → ∀ b, (Window.mk (i+1) k).In b → t.d a b = 0)
    (ends : ∀ a, (Window.mk (i+1) k).In a → t.d i a = L ∧ t.d (i+(k+1)) a = R) :
    t.walk i (k+1) = L+R := by
  have h₁ : (Window.mk (i+1) k).In (i+1) := ⟨0, hk, rfl⟩
  have h₂ : (Window.mk (i+1) k).In (i+k) := ⟨k-1, by simp; omega, by simp; omega⟩
  have a : t.walk i 1 = L := by simp [walk, Window.sum, edge, (ends _ h₁).1]
  have b : t.walk (i+k) 1 = R := by
    simp only [walk, Window.sum, Finset.sum_range_one, Nat.add_zero, edge]
    rw [t.symm, Nat.add_assoc, (ends _ h₂).2]
  have mid : t.walk (i+1) (k-1) = 0 := by
    unfold walk Window.sum
    apply Finset.sum_eq_zero
    intro l hl
    have hl' : l < k-1 := Finset.mem_range.mp hl
    exact same _ ⟨l, by simp; omega, rfl⟩ _
      ⟨l+1, by simp; omega, by simp [Nat.add_assoc]⟩
  have e := t.walk_add i 1 (k-1)
  rw [Nat.add_sub_of_le hk, a, mid, add_zero] at e
  rw [t.walk_add, e, b]

end Table

/-- A choice of first endpoint in a table with the equality pattern. -/
structure Display {n : ℕ} (t : Table n) where
  m : ℕ
  i : ℕ
  D : ℝ
  X : ℝ
  size : 2 ≤ m
  len : 2*m+1 = n
  pos : 0 < D
  ratio : ((m:ℝ)+1)*X = (2*(m:ℝ)+1)*D
  runs : t.Runs i (i+(m+1)) ⟨i+1,m⟩ ⟨i+(m+1)+1,m-1⟩ D X

namespace Display
variable {n : ℕ} {t : Table n} (c : Display t)

def j := c.i+(c.m+1)
def A : Window := ⟨c.i+1,c.m⟩
def B : Window := ⟨c.j+1,c.m-1⟩
def radius := c.D / ((c.m:ℝ)+1)
def value := 4*c.radius*((c.m:ℝ)+1)^2 / (2*(c.m:ℝ)+3)

lemma split (f : ℕ → ℝ) :
    (Window.mk c.i n).sum f = f c.i + c.A.sum f + (f c.j + c.B.sum f) := by
  have e : c.m+1+c.m = n := by have := c.len; omega
  have he : (Window.mk c.j c.m).sum f = f c.j + c.B.sum f := by
    have h := Window.head c.j (c.m-1) f
    rw [Nat.sub_add_cancel (show 1 ≤ c.m by have := c.size; omega)] at h
    exact h
  have h := Window.split c.i (c.m+1) c.m f
  rw [e, Window.head c.i c.m, ← j, he] at h
  exact h

lemma count : t.W ⟨0,n⟩ = (c.m:ℝ)^2*c.X + 2*(c.m:ℝ)*c.D := by
  have e : t.energy c.i (fun _ => 1) = 4*t.W ⟨0,n⟩ := by
    rw [← t.full_W c.i]
    simp only [Table.energy, Window.applyWeight, one_mul, Table.W, Table.total, Table.row]
    ring
  have h := c.runs.collect c.split (fun _ => 1)
  simp only [e, Window.const, mul_one, Window.size, Nat.cast_sub
    (show 1 ≤ c.m by have := c.size; omega), Nat.cast_one, tripod] at h
  rcases h with h | h <;> linarith only [h]

lemma perimeter_of_ends {L R z Z : ℝ} (e : t.Ends c.i c.j c.A c.B L R z Z) :
    t.walk 0 n = L+R+(Z+z) := by
  have hm := c.size
  have a := t.constant_walk (show 0 < c.m by omega) c.i c.runs.sameA e.1
  have he : c.j+(c.m-1+1) = c.i+n := by unfold j; have := c.len; omega
  have b := t.constant_walk (show 0 < c.m-1 by omega) c.j c.runs.sameB
    (L := Z) (R := z) (by
      intro k hk
      rw [he, t.period]
      exact (e.2 k hk).symm)
  rw [Nat.sub_add_cancel (show 1 ≤ c.m by omega)] at b
  have h := t.walk_add c.i (c.m+1) c.m
  rw [show c.m+1+c.m = n by have := c.len; omega, t.walk_all, a, ← j, b] at h
  exact h

lemma perimeter : t.walk 0 n = c.X+2*c.D := by
  rcases c.runs.ends with h | h <;> rw [c.perimeter_of_ends h] <;> ring

lemma short : c.D = ((c.m:ℝ)+1)*c.radius := by
  unfold radius
  rw [mul_div_cancel₀ _ (by positivity)]

lemma long : c.X = (2*(c.m:ℝ)+1)*c.radius := by
  apply mul_left_cancel₀ (show (c.m:ℝ)+1 ≠ 0 by positivity)
  rw [c.ratio, ← mul_assoc, mul_comm ((c.m:ℝ)+1), mul_assoc, ← c.short]

lemma objective : t.complement = price c.m*c.value := by
  rw [Table.complement, c.count, c.perimeter, c.short, c.long, value, price]
  field_simp
  ring

lemma tripod_gap (a b d : ℝ) (mass : a+b+d = 1) :
    let m : ℝ := c.m
    (2*m+3)^2 * (c.value - tripod c.D c.X a b d) =
      c.radius*(2*(2*m+1)*(((2*m+3)*a-(m+1))^2 + ((2*m+3)*b-(m+1))^2)
        + 2*((2*m+3)*d-1)^2) := by
  dsimp only
  rw [show d = 1-a-b by linarith only [mass], tripod, c.short, c.long, value]
  field_simp
  ring

lemma tripod_bound (a b d : ℝ) (mass : a+b+d = 1) :
    tripod c.D c.X a b d ≤ c.value := by
  have hr : 0 < c.radius := div_pos c.pos (by positivity)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (2*(c.m:ℝ)+3)^2 by positivity)
  rw [c.tripod_gap a b d mass]
  positivity

/-- Exactly one triple of site masses attains the upper bound.
Redistributing any site's mass among its labels leaves the energy unchanged. -/
theorem site_masses (a b d : ℝ) (mass : a+b+d = 1) :
    let m : ℝ := c.m
    tripod c.D c.X a b d = c.value ↔
      (2*m+3)*a = m+1 ∧ (2*m+3)*b = m+1 ∧ (2*m+3)*d = 1 := by
  let m : ℝ := c.m
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hr : 0 < c.radius := div_pos c.pos (by positivity)
  have e := c.tripod_gap a b d mass
  let x := (2*m+3)*a-(m+1)
  let y := (2*m+3)*b-(m+1)
  let z := (2*m+3)*d-1
  change (2*m+3)^2 * (c.value - tripod c.D c.X a b d) =
    c.radius * (2*(2*m+1)*(x^2+y^2) + 2*z^2) at e
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at e
    have q := (mul_eq_zero.mp e.symm).resolve_left hr.ne'
    suffices x = 0 ∧ y = 0 ∧ z = 0 from
      ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2.1, sub_eq_zero.mp this.2.2⟩
    by_contra! bad
    have hp : 0 < 2*(2*m+1) := by positivity
    have hn : 0 < 2*(2*m+1)*(x^2+y^2) + 2*z^2 := by
      by_cases hx : x = 0
      · by_cases hy : y = 0
        · have hz := sq_pos_of_ne_zero (bad hx hy)
          positivity
        · have := sq_pos_of_ne_zero hy
          positivity
      · have := sq_pos_of_ne_zero hx
        positivity
    exact hn.ne' q
  · rintro ⟨ha,hb,hd⟩
    rw [show x = 0 from sub_eq_zero.mpr ha, show y = 0 from sub_eq_zero.mpr hb,
      show z = 0 from sub_eq_zero.mpr hd] at e
    have h : 0 < (2*m+3)^2 := by positivity
    apply Eq.symm
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ h.ne'
    rw [e]
    ring

lemma caps : t.Caps 0 c.value := by
  apply t.rotateBack (s := c.i) (by have := c.len; omega)
  intro w _ hw
  rw [c.split] at hw
  unfold A B j at hw
  rcases c.runs.collect c.split w with e | e <;> rw [e] <;>
    apply c.tripod_bound <;> linarith only [hw]

end Display
end Ptolemy
