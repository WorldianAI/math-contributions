/-
  OpenGoat P vs NP hub - task 69e0ac0246e1
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 10:14 (UTC+2)
-/
import Mathlib

theorem OG.S2ac2997b0437e98b76b24aa52d9d0b36 : ∀ a b r s : Int, (b + s * a) - (a + r * b) = (s - 1) * a - (r - 1) * b := by
  intro a b r s
  ring
