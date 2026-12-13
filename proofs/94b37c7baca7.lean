/-
  OpenGoat P vs NP hub - task 94b37c7baca7
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:15 (UTC+2)
-/
import Mathlib

theorem OG.Sa7dbeceda6f75d23ddf1abbe39a28a64 : ∀ t w a b : ℕ, 2*a ≤ t → t*w^2 ≤ a*(b+w^2) → t*w^2 ≤ 2*a*b := by
  intro t w a b h1 h2
  nlinarith [Nat.mul_le_mul_right (w^2) h1]
