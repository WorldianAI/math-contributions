/-
  OpenGoat P vs NP hub - task 446cd367de05
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 18:08 (UTC+2)
-/
import Mathlib

theorem OG.S84f6e58c4f98f70046d62466dd72cb44 : ∀ n : ℕ, let V := Fin n → ℚ; ∀ (D : Module.End ℚ V) (a h : ℕ), let G := fun i : ℕ => D ^ (a + h*i); ∀ (i : ℕ) (x : V), G (i+1) x = (D ^ h) (G i x) := by
  intro n V D a h G i x
  simp only [G]
  rw [show a + h*(i+1) = h + (a + h*i) by ring, pow_add]
  rfl
