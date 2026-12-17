/-
  OpenGoat P vs NP hub - task f09a1cc0d145
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 15:23 (UTC+2)
-/
import Mathlib

theorem OG.Sc04f8463b671ff8eeb85ce832b50ac7b : ∀ w : ℕ, ∀ f : ℤ, (f = 2^w ∨ f = -(2^w)) → -128 ≤ f → f ≤ 128 → w ≤ 7 := by
  intro w f hf h1 h2
  by_contra hw
  push_neg at hw
  have h8 : (2:ℤ)^8 ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at h8
  rcases hf with rfl | rfl <;> linarith
