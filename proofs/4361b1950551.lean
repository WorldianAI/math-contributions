/-
  OpenGoat P vs NP hub - task 4361b1950551
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 09:07 (UTC+2)
-/
import Mathlib

theorem OG.Sb1be8d19b91211e2ba80ba297a1cf6f2 : ∀ (U : Finset (Fin 9 → Fin 2)) (e L : (Fin 7 → Fin 2) → (Fin 9 → Fin 2)), (∀ x k, e (x+k) = e x + L k) → ∀ f : (Fin 7 → Fin 2) → ℤ, (∀ x, f x = 1 ∨ f x = -1) → (∀ x, e x ∈ U ↔ f x = -1) → ∀ k, (∀ y, y ∈ U ↔ y+L k ∈ U) → ∀ x, f x = f (x+k) := by
  intro U e L he f hf hU k hk x
  have key : f x = -1 ↔ f (x+k) = -1 := by
    rw [← hU, ← hU, he, ← hk]
  rcases hf x with h1 | h1 <;> rcases hf (x+k) with h2 | h2
  · rw [h1, h2]
  · rw [h2] at key; have := key.2 rfl; rw [h1] at this; norm_num at this
  · rw [h1] at key; have := key.1 rfl; rw [h2] at this; norm_num at this
  · rw [h1, h2]
