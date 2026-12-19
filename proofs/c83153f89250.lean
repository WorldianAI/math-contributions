/-
  OpenGoat P vs NP hub - task c83153f89250
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 18:06 (UTC+2)
-/
import Mathlib

theorem OG.Sf4851e10066d1f494953b327d551c411 : ∀ (p : ℕ) [Fact p.Prime] (a b c d x y : ZMod p), c ≠ d → (c - d) * (x + ((a - b) / (c - d) + 1) * y) = (c * x - d * x) + (c * y - d * y) + (a * y - b * y) := by
  intro p _ a b c d x y h
  have h' : c - d ≠ 0 := sub_ne_zero.2 h
  field_simp
  ring
