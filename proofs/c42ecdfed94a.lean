/-
  OpenGoat P vs NP hub - task c42ecdfed94a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 05:41 (UTC+2)
-/
import Mathlib

theorem OG.S3491df8ce52cae7f11b680d263f77a2b : ∀ b : Bool, (∑ a : Bool, if a = b then (3:ℕ) else 1) = 4 := by
  intro b
  cases b <;> simp
