/-
  OpenGoat P vs NP hub - task 9771afd62fbf
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:18 (UTC+2)
-/
import Mathlib

theorem OG.Saef0f5c820131a3678c1ab8263e6ae93 : ∀ (c : Fin 3 → Fin 3), (∀ k, c k = c 0) ∨ (∀ a b, c a = c b → a = b) ∨ ∃ t, (∀ a b, c a = c b ↔ (a = t ↔ b = t)) := by
  decide
