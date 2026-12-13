/-
  OpenGoat P vs NP hub - task fa1489e5e393
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 17:30 (UTC+2)
-/
import Mathlib

theorem OG.S5036d42ad4289098b6f9317ea5019baa : ∀ (x z a b : ℚ), (((1 - x) * (1 - b) * (1 - z)) + (x * b * z)) - (((1 - x) * (1 - a) * (1 - z)) + (x * a * z)) = (b - a) * ((((1 - x) * (1 - 1) * (1 - z)) + (x * 1 * z)) - (((1 - x) * (1 - 0) * (1 - z)) + (x * 0 * z))) := by
  intros
  ring
