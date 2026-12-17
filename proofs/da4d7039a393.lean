/-
  OpenGoat P vs NP hub - task da4d7039a393
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:08 (UTC+2)
-/
import Mathlib

theorem OG.S02dd1b4297c4d398d26555a63c8ec958 : ∀ u v h g : ℚ, 1 + u*(1+h) = 0 → 1 + v*(1+g) = 0 → (u = -1/2 ∨ u = -3 ∨ u = -3/2) → (v = -1/2 ∨ v = -3 ∨ v = -3/2) → (let x := 1 + h + h/2; 1 + u*x + v*(1 + g + g/2 - x/2) ≠ 0) := by
  intro u v h g h1 h2 hu hv
  dsimp only
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> (intro hc; norm_num at h1 h2 hc; linarith)
