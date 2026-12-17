/-
  OpenGoat P vs NP hub - task 9214bb01045c
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:38 (UTC+2)
-/
import Mathlib

theorem OG.Sa68e1191127f1fed52de147da5e4644e : ∀ (J x y : ℤ), (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → let B := if J < 0 then -J else J; let E := fun z : ℤ => -(B * x * z) - J * z * y; (∀ z : ℤ, z = 1 ∨ z = -1 → -B - J * x * y ≤ E z) ∧ (∃ z : ℤ, (z = 1 ∨ z = -1) ∧ E z = -B - J * x * y) := by
  intro J x y hx hy
  dsimp only
  split_ifs with hJ <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    refine ⟨fun z hz => by rcases hz with rfl | rfl <;> omega, ?_⟩ <;>
    first | exact ⟨1, Or.inl rfl, by omega⟩ | exact ⟨-1, Or.inr rfl, by omega⟩
