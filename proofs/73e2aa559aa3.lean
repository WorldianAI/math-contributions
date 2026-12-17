/-
  OpenGoat P vs NP hub - task 73e2aa559aa3
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 17:58 (UTC+2)
-/
import Mathlib

theorem OG.Sab622723f7e42fd0917ec4e325ac9dd7 : ∀ t d : ℚ, t ≤ 10*(1/35+d) → 1-t ≤ 25*(1/35+d) → 2/7-25*d ≤ t ∧ t ≤ 2/7+10*d := by
  intro t d h1 h2
  constructor <;> linarith
