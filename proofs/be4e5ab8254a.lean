/-
  OpenGoat P vs NP hub - task be4e5ab8254a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:35 (UTC+2)
-/
import Mathlib

theorem OG.S51803c27f5bacd611720ccd3812b64af : ∀ x : ℚ, x≠ -1/2 → x≠ -2 → (-1 : ℚ)≠2*x ∧ x≠2*(-1) := by
  intro x h1 h2
  constructor
  · intro h; apply h1; linarith
  · intro h; apply h2; linarith
