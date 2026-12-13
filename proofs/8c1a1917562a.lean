/-
  OpenGoat P vs NP hub - task 8c1a1917562a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 05:25 (UTC+2)
-/
import Mathlib

theorem OG.Sa5b25eb9e6a80ae833f1b52a8da49674 : ∀ a b z : Bool, z = (a && b) → (a = false ∨ b = true ∨ z = false) := by
  intro a b z
  cases a <;> cases b <;> cases z <;> simp
