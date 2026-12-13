/-
  OpenGoat P vs NP hub - task 79de27e994af
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:09 (UTC+2)
-/
import Mathlib

theorem OG.S36fe0df6e402e923868c10a86a0c2deb : ∀ c : Fin 3 → ℤ, ∀ s : ℤ, (∀ i, c i = 0 ∨ c i = 1) → (1-c 0)*(1-c 1)*(1-c 2)*s = if c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 then s else 0 := by
  intro c s h
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;> simp [h0, h1, h2]
