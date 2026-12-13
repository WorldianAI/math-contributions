/-
  OpenGoat P vs NP hub - task 06c2636c4945
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 10:03 (UTC+2)
-/
import Mathlib

theorem OG.S87a59d56b4f344d1cbbcfd48945e02b8 : ∀ t p : ℤ, p=0 ∨ p=1 → let q := t+p; let u := 2*p; ∀ z : ℤ, (1-p)*z+(t+u)*z=(q+1)*z := by
  intro t p _ q u z
  simp only [q, u]
  ring
