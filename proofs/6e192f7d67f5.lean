/-
  OpenGoat P vs NP hub - task 6e192f7d67f5
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 13:42 (UTC+2)
-/
import Mathlib

theorem OG.Sd530b9aaf1992d98ab3488c1e69780d5 : ∀ (a b c : Bool), (∃ w : Bool, (if a then (1 : ℕ) else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if w then 1 else 0) = 2) ↔ ¬(a = b ∧ b = c) := by
  decide
