import Ptolemy.Fraction

/-!
# The three strict tests for the small-s region

Endpoints are closed. Each leaf specifies one strict test. For the transfer
test, move the two subtracted terms of the lower bound to the other side
and use 1+x-1/(1+x) = x+x/(1+x). For the cross test move the b term
to the other side as well. These rearrangements keep both sides nonnegative.
-/

namespace Ptolemy

structure Box where
  xl : Fr
  xh : Fr
  ul : Fr
  uh : Fr
  yl : Fr
  yh : Fr
  rl : Fr
  rh : Fr

inductive Test where
  | average | move | cross

inductive Axis where
  | x | u | y | r

namespace Box

def initial : Box := ⟨0, 1/8, 0, 4/7, 0, 1/4, 0, 1⟩

def left (B : Box) (i : Axis) (z : Fr) : Box :=
  match i with
  | .x => {B with xh := z}
  | .u => {B with uh := z}
  | .y => {B with yh := z}
  | .r => {B with rh := z}

def right (B : Box) (i : Axis) (z : Fr) : Box :=
  match i with
  | .x => {B with xl := z}
  | .u => {B with ul := z}
  | .y => {B with yl := z}
  | .r => {B with rl := z}

variable (B : Box)

def gl := 1 - B.xh
def gh := 1 - B.xl
def cap := (1 - B.xl * B.xl) / (3 * (2 + B.xl))
def al := (B.xl * B.ul + B.gl * B.yl) / (1 + B.xh)
def ah := ((B.xh * B.uh + B.gh * B.yh) / (1 + B.xl)).smaller B.cap
def cost (z : Fr) := z * (1 + z) / (4 + 5 * z)
def etaL := B.al / B.gh + B.gl * B.yl + cost B.xl
def etaH := B.ah / B.gl + B.gh * B.yh + cost B.xh
def lamH := B.ah * (1 + B.xh) / (B.gl * B.gl)
def sH := (2/5 : Fr).smaller (B.rh * B.xh * B.uh / (B.xh * B.uh + B.gl * B.yl))
def ph := B.gh * B.sH
def bh := (1 - B.rl) * B.uh / 2
def bl := (1 - B.rh) * B.ul / 2
def tl := B.ul / (1 - B.xl * B.xl)
def th := B.uh / (1 - B.xh * B.xh)
def dl := 1 - (B.ph + B.bh) / 2

def moveL := 1 + (B.xl + B.xl / (1 + B.xl)) * B.yl
def moveR :=
  2 * B.uh + B.ph + B.lamH * (1 - (B.etaL + B.al + B.yl)) +
    B.xh * B.th + cost B.xh

def crossL :=
  B.tl + (B.al / B.gh - B.ph / 2) * (1 - (2 * B.th - B.bl) / B.dl)
def crossR := B.etaH + B.bh / 2 * (1 + B.ph / B.dl)

def rejects : Test → Bool
  | .average => B.cap.below B.al
  | .move => B.moveR.below B.moveL
  | .cross => (0 : Fr).below B.dl && B.crossR.below B.crossL

end Box

/-- A split lists the coordinate and an exact rational separator. -/
inductive Tree where
  | leaf (why : Test)
  | cut (i : Axis) (z : Fr) (left right : Tree)

def Tree.check : Tree → Box → Bool
  | .leaf why, B => B.xh.below 1 && B.rejects why
  | .cut i z lo hi, B => lo.check (B.left i z) && hi.check (B.right i z)

end Ptolemy
