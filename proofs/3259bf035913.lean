/-
  OpenGoat P vs NP hub - task 3259bf035913
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 08:41 (UTC+2)
-/
import Mathlib

theorem OG.S2b4e5d5f2d433b731da6080344dc6373 : ∀ (n s : ℕ), 2 * (∑ i ∈ Finset.range (s+1), (3*(n+i)^2+(n+i))) = (s+1)*(6*n^2+6*n*s+2*n+2*s^2+2*s) := by
  intro n s
  induction s with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring
