import Chvatal.LocalHall.PivotScale

/-!
# Numerical conditions for strand preparation

This separates the growth of the moving positions, the depth of the
private trees and the volume estimate after adding all strand edges.
-/

namespace Chvatal.Strands

open LocalHall Cells

structure Limits (t u M s d j w : ℕ) : Prop where
  scale : PivotScale t
  order : 2 ≤ u
  logarithm : 1000 ≤ ell t u
  cutoff : u ≤ M
  depth : w+1 ≤ 2 * rotationDepth t u
  size : ((t : ℝ) ^ (1.002 : ℝ)) ^ (2*j+2) ≤ (s^120 : ℕ)
  small : (d+1) * s^120 ≤ M
  room : (t : ℝ) ^ (0.001 : ℝ) * (d+1 : ℝ) < t
  many : 16 ≤ d
  growth : 4^j * s^8 ≤ d^j
  leaves : (s : ℝ) ^ (0.09 : ℝ) ≤ ((pivotCount t)^w : ℕ)

end Chvatal.Strands
