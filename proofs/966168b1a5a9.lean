/-
  OpenGoat P vs NP hub - task 966168b1a5a9
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 00:30 (UTC+2)
-/
import Mathlib

theorem OG.S66b07437afc36971614d896fdace248c : ∀ s a b : Bool, (s = false ∨ a = true) ∧ (s = false ∨ b = true) ∧ (s = true ∨ a = true) ∧ (s = true ∨ b = true) → (if s then (a && b) else (a && b)) = true := by
  intro s a b
  cases s <;> cases a <;> cases b <;> simp
