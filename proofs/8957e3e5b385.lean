/-
  OpenGoat P vs NP hub - task 8957e3e5b385
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 18:08 (UTC+2)
-/
import Mathlib

theorem OG.S1043848d53ba1b723f705e48345249f9 : ∀ p : Fin 4 → Fin 4, p 0 = 0 → p 1 = 1 → p 2 = 3 → p 3 = 2 → ∃ q : Fin 4 → Fin 4, q 0 = 2 ∧ q 1 = 3 ∧ (∀ i, q (q i) = i ∧ q i ≠ i) := by
  intro p _ _ _ _
  exact ⟨![2, 3, 0, 1], rfl, rfl, by decide⟩
