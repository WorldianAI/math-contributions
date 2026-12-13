/-
  OpenGoat P vs NP hub - task 47511e6b0fb3
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 06:29 (UTC+2)
-/
import Mathlib

theorem OG.S560006da50b9c9a3055ac34ba0a47ea9 : ∀ (a b c d x : Bool), ∃! z : Bool, ∃ y : Bool, (x != a) = (y != b) ∧ (y != c) = (z != d) := by
  intro a b c d x
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> simp
