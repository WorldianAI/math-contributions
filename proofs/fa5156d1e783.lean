/-
  OpenGoat P vs NP hub - task fa5156d1e783
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 12:38 (UTC+2)
-/
import Mathlib

theorem OG.Sf13ae7a26a0bf7911984dbc75143a5ee : ∀ r c : ℕ, r + 5*c ≤ 25 → r*c = 30 → (r = 15 ∧ c = 2) ∨ (r = 10 ∧ c = 3) := by
  intro r c h1 h2
  have hc : c ≤ 5 := by omega
  interval_cases c <;> omega
