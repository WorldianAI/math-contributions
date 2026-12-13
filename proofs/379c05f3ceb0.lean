/-
  OpenGoat P vs NP hub - task 379c05f3ceb0
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 03:30 (UTC+2)
-/
import Mathlib

theorem OG.Sb32ef0bfc07c5c2a5b6c34ddb1755074 : let col := fun (s j : Fin 3) => if j = s then (1 : Fin 3) else 0; ∀ c : Fin 3 → Fin 3, (∃ i j, c i ≠ c j) → ∃ p : Fin 3 → Fin 3, (∀ i j, p i = p j → i = j) ∧ ((∀ i, p (c i) = i) ∨ ∃ s, ∀ i, p (c i) = col s i) := by
  dsimp only
  decide
