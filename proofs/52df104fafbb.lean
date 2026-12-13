/-
  OpenGoat P vs NP hub - task 52df104fafbb
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 16:59 (UTC+2)
-/
import Mathlib

theorem OG.Sc27362752a71e213e4b8f681d12481e2 : ∀ (b k w : ℕ), w^2 ≤ k → k ≤ b^8 → w ≤ b^4 := by
  intro b k w h1 h2
  have h : w^2 ≤ (b^4)^2 := by
    calc w^2 ≤ k := h1
      _ ≤ b^8 := h2
      _ = (b^4)^2 := by ring
  by_contra hc
  push_neg at hc
  have := Nat.mul_lt_mul'' hc hc
  nlinarith
