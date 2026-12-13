/-
  OpenGoat P vs NP hub - task e2bdab6b16cc
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 07:09 (UTC+2)
-/
import Mathlib

theorem OG.Sabab64f5cf8322fdca1e417e9f3c1157 : ∀ a b : ℤ, (∀ x y : ℤ, -(x+y)*a+(x-y) = x-y ∧ x+y+(-(x+y))*b = 0) ↔ a = 0 ∧ b = 1 := by
  intro a b
  constructor
  · intro h
    have h1 := h 1 0
    constructor <;> linarith [h1.1, h1.2]
  · rintro ⟨rfl, rfl⟩ x y
    constructor <;> ring
