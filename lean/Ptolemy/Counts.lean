import Ptolemy.Partition
import Ptolemy.Large

/-!
# Descriptive checks on the two certificates

The proofs excluding feasible points do not use these counts or the
maximum value. They use the strict tests on each interval and leaf.
-/

namespace Ptolemy

/-- Counts in the order average, move, cross, followed by maximum depth. -/
def Tree.stats : Tree → ℕ × ℕ × ℕ × ℕ
  | .leaf .average => (1, 0, 0, 0)
  | .leaf .move => (0, 1, 0, 0)
  | .leaf .cross => (0, 0, 1, 0)
  | .cut _ _ l r =>
    let (a, m, p, d) := l.stats
    let (a', m', p', d') := r.stats
    (a+a', m+m', p+p', max d d'+1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem leaf_counts : Partition.certificate.stats = (215, 485, 846, 22) := by decide +kernel

def Large.peak (a : Fr) : List Fr → Fr
  | [] => 0
  | b :: rest =>
    let u := Large.bound a b
    let v := Large.peak b rest
    if u.below v then v else u

theorem large_peak :
    (Large.peak (2/5) Large.ends).num * 46252080 =
      43762091 * (Large.peak (2/5) Large.ends).den := by decide +kernel

end Ptolemy
