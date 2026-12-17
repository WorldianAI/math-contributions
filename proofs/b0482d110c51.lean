/-
  OpenGoat P vs NP hub - task b0482d110c51
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:12 (UTC+2)
-/
import Mathlib

theorem OG.S3c7e1b8e050584615341c3da962c3c78 : ∀ x y : ℚ, (x= -1/8 ∨ x= -1/4 ∨ x= -1/2 ∨ x= -1) → (y= -1/8 ∨ y= -1/4 ∨ y= -1/2 ∨ y= -1) → (y=2*x ↔ (x= -1/8 ∧ y= -1/4) ∨ (x= -1/4 ∧ y= -1/2) ∨ (x= -1/2 ∧ y= -1)) := by
  intro x y hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> norm_num
