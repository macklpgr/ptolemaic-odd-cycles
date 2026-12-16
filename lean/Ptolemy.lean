import Ptolemy.Example
import Ptolemy.Counts

/-!
# Odd cycle complements for periodic Ptolemaic distance tables

The maximum is attained. Positive perimeter is required only for
the equality criterion. See `Table.Pattern` for the two orientations.
-/

namespace Ptolemy

theorem odd_cycle {m : ℕ} (hm : 2 ≤ m) (t : Table (2*m+1)) :
    ∃ C : ℝ, t.Maximum C ∧ t.complement ≤ price m*C ∧
      (0 < t.walk 0 (2*m+1) → (t.complement = price m*C ↔ t.Pattern m)) := by
  obtain ⟨C, h⟩ := t.maximum_exists (by omega)
  exact ⟨C, h, t.bound hm rfl h.1, fun hs => t.equality_iff hm rfl hs h⟩

end Ptolemy
