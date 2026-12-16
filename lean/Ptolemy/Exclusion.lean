import Ptolemy.Large
import Ptolemy.Small
import Ptolemy.Partition

namespace Ptolemy

/-- No real tuple satisfies the positive-spread constraints. -/
theorem exclude {w : Point} (h : Feasible w) : False := by
  rcases le_total w.s (2/5) with hs | hs
  · exact Tree.sound h hs Partition.certificate h.initial Partition.checked
  · exact Large.excluded h hs

end Ptolemy
