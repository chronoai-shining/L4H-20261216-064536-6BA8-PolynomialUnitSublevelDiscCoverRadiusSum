import Mathlib

open scoped BigOperators

/-- Hayman and Lingham, Research Problems in Function Theory,
arXiv:1809.07200v2, Problem 4.7 (printed p. 74). -/
def wishpool_target_prop : Prop :=
  ∀ (p : Polynomial ℂ), p.Monic → p.natDegree ≠ 0 →
    ∃ (k : ℕ) (center : Fin k → ℂ) (radius : Fin k → ℝ),
      (∀ i, 0 < radius i) ∧
      ({z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ ⋃ i, Metric.closedBall (center i) (radius i)) ∧
      (∑ i, radius i) ≤ 2
