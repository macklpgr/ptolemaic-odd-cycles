import Ptolemy.Scalar

/-!
# Two blocks and two endpoints

The perimeter is two. The interiors have sizes m and m-1. The four means
L,R,z,Z run from the first and second endpoint to A, then to B, in that
order. A mass on an interior block is spread uniformly over its labels.
Thus a and y are the internal unordered sums divided by the squares of
the respective block sizes, and X is the mean distance across the blocks.
-/

noncomputable section
namespace Ptolemy

structure Block where
  m : ℝ
  a : ℝ
  y : ℝ
  X : ℝ
  p : ℝ
  b : ℝ
  L : ℝ
  R : ℝ
  z : ℝ
  Z : ℝ

namespace Block
variable (v : Block)
def d := 1 - (v.p + v.b)/2
def P := v.d + v.p
def T := v.d + v.b
def G := v.m * (v.P - v.L - v.R)
def H := (v.m-1) * (v.T - v.z - v.Z)
def x := 1/v.m
def g := 1-v.x
def rho := 1-v.x*v.x
def N := (v.m+1)*v.a
def u := v.N - (v.m-1)*v.y
def t := v.u/v.rho
def lam := v.a*(1+v.x)/(v.g*v.g)
def eta := v.a/v.g + v.g*v.y + cost v.x
def r := 1 - 2*v.b/v.u
def s := (v.u - 2*v.b)/v.N
def point : Point := ⟨v.x, v.u, v.y, v.r, v.s, v.p⟩

/-- Unordered distance sum at total masses A, B, i, j. -/
def pairs (A B i j : ℝ) :=
  A^2*v.a + B^2*v.y + A*B*v.X + A*(i*v.L+j*v.R) + B*(i*v.z+j*v.Z) + i*j*v.d

def D := v.pairs v.m (v.m-1) 1 1
def E := v.D - 2
def K := (v.m-1)*(2*v.m+3)^2 / (4*(v.m+1))
def Q (A B i j : ℝ) := 4*v.pairs A B i j / (A+B+i+j)^2

/-- Margin multiplied by m+1 for endpoint masses 1,1 and transfer k. -/
def margin (k : ℝ) :=
  (v.m-1)*v.pairs (v.m+1-k) (v.m+k) 1 1 - (v.m+1)*v.E

/-- Geometric and minimum-block inputs, prior to any comparison of laws. -/
structure Valid : Prop where
  size : 2 ≤ v.m
  cases : v.m = 2 ∨ v.m = 3 ∨ v.m = 4 ∨ v.m = 5 ∨ v.m = 6 ∨ v.m = 7 ∨ 8 ≤ v.m
  left : v.m^2*v.a ≤ (v.m-1)*v.m*((v.P+v.d)/2-v.L)
  right : v.m^2*v.a ≤ (v.m-1)*v.m*((v.P+v.d)/2-v.R)
  five : v.m = 2 → v.y = 0 ∧ v.L ≤ v.P-6*v.a ∧ v.R ≤ v.P-6*v.a
  a0 : 0 ≤ v.a
  y0 : 0 ≤ v.y
  X0 : 0 ≤ v.X
  p0 : 0 ≤ v.p
  b0 : 0 ≤ v.b
  endsA : v.L + v.R ≤ v.P
  endsB : v.z + v.Z ≤ v.T
  triangleB : v.d ≤ v.z + v.Z
  diffL : v.L - v.R ≤ v.d
  diffR : v.R - v.L ≤ v.d
  routeL : v.m*v.a ≤ (v.m-1)*v.L
  routeR : v.m*v.a ≤ (v.m-1)*v.R
  path : v.p*(v.m^2*v.a) ≤ (v.m-1)*v.G
  ptolemy : v.d*v.X ≤ v.L*v.Z + v.R*v.z
  average : 3*v.m*(2*v.m+1)*v.a ≤ v.m^2-1
  testZ : v.m^2*v.a ≤ (v.m-1)^2*v.y + (v.m-1)*v.z
  testZ' : v.m^2*v.a ≤ (v.m-1)^2*v.y + (v.m-1)*v.Z

lemma count : v.D = v.m*(v.m-1)*v.X + v.m^2*v.a + (v.m-1)^2*v.y +
    2*v.m - v.b - v.G - v.H := by
  unfold D pairs G H T P d
  ring

lemma base_identity : v.margin 0 =
    (v.m+1)*(v.P-v.L-v.R) + v.H + 2*v.b - v.u := by
  unfold margin E D pairs H T P d u N
  ring

lemma transfer_identity (k : ℝ) :
    v.margin k = v.margin 0 + (v.m-1)*k *
      (v.X + 2*v.y - 2*v.u - v.p + (v.P-v.L-v.R) +
       (v.z+v.Z-v.d) - k*(v.X-v.a-v.y)) := by
  unfold margin pairs P u N
  ring

namespace Valid
variable {v : Block} (h : v.Valid)
include h

lemma m0 : 0 < v.m := by linarith only [h.size]
lemma m1 : 0 < v.m-1 := by linarith only [h.size]
lemma x0 : 0 < v.x := one_div_pos.mpr h.m0
lemma x2 : v.x ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h.size
lemma g0 : 0 < v.g := by unfold g; linarith only [h.x2]
lemma rho0 : 0 < v.rho := by unfold rho; nlinarith only [h.x0, h.x2]

lemma g_eq : v.g = (v.m-1)/v.m := by
  have := h.m0
  unfold g x
  field_simp

lemma rho_eq : v.rho = (v.m^2-1)/v.m^2 := by
  have := h.m0
  unfold rho x
  field_simp

lemma G0 : 0 ≤ v.G := mul_nonneg h.m0.le (by linarith only [h.endsA])
lemma H0 : 0 ≤ v.H := mul_nonneg h.m1.le (by linarith only [h.endsB])
lemma N0 : 0 ≤ v.N := mul_nonneg (by linarith only [h.size]) h.a0

lemma a_cap : v.a ≤ v.rho / (3*(2+v.x)) := by
  have hm := h.m0
  rw [h.rho_eq, x, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  field_simp
  linarith only [h.average]

lemma lam0 : 0 ≤ v.lam := by
  have := h.a0
  have := h.x0
  have := h.g0
  unfold lam
  positivity

lemma lam1 : v.lam < 1 := by
  have hx := h.x0
  have hg := h.g0
  have ha : v.a < 1/6 := by
    refine lt_of_le_of_lt h.a_cap ?_
    rw [rho, div_lt_iff₀ (by positivity)]
    nlinarith only [h.x0, sq_nonneg v.x]
  rw [lam, div_lt_iff₀ (by positivity)]
  have hg' : 1/2 ≤ v.g := by unfold g; linarith only [h.x2]
  nlinarith only [mul_lt_mul_of_pos_right ha (show 0 < 1+v.x by positivity), h.x2,
    mul_le_mul hg' hg' (by norm_num) hg.le]

lemma transfer_scale : (v.m-1)*v.lam = v.N/v.g := by
  have hm := h.m0
  have hm' := h.m1
  rw [lam, h.g_eq, N, x]
  field_simp

lemma path_bound : v.p*(v.N/v.g) ≤ (v.m+1)*(v.P-v.L-v.R) := by
  have hm := h.m0
  have hm' := h.m1
  have hp := h.path
  unfold G at hp
  have hp' : v.p*(v.m*v.a) ≤ (v.m-1)*(v.P-v.L-v.R) := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hp]
  rw [N, h.g_eq]
  field_simp
  linarith only [hp']

lemma end_bound {z : ℝ} (e : v.m^2*v.a ≤ (v.m-1)^2*v.y + (v.m-1)*z) : v.t ≤ z := by
  have hm := h.m0
  rw [t, div_le_iff₀ h.rho0, h.rho_eq, ← mul_div_assoc, le_div_iff₀ (by positivity), u, N]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ v.m+1 by positivity),
    mul_nonneg h.m1.le h.y0]

lemma short : 2*v.t ≤ v.T := by
  linarith only [h.end_bound h.testZ, h.end_bound h.testZ', h.endsB]

lemma a_route {L : ℝ} (e : v.m*v.a ≤ (v.m-1)*L) : v.a/v.g ≤ L := by
  rw [div_le_iff₀ h.g0, h.g_eq, ← mul_div_assoc, le_div_iff₀ h.m0]
  linarith only [e]

lemma margin_eq (k : ℝ) :
    v.margin k = (v.m+1)*(v.K*v.Q (v.m+1-k) (v.m+k) 1 1 - v.E) := by
  have := h.m0
  rw [Q, K, margin, show v.m+1-k + (v.m+k) + 1 + 1 = 2*v.m+3 by ring]
  field_simp

end Valid
end Block
end Ptolemy
