/-
  OpenGoat P vs NP hub - task 01a28eae23bd
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 11:18 (UTC+2)
-/
import Mathlib

theorem OG.Sb85812f62f73edc50ccf414bc4b826ba : ∀ p q : ℤ, 2 ≤ q → q < p → 0 < (p+q+2)*(p-q)*((p^2+q^2)*(p+q)+2*p*q) := by
  intro p q hq hp
  have h1 : 0 < p+q+2 := by linarith
  have h2 : 0 < p-q := by linarith
  have h3 : 0 < (p^2+q^2)*(p+q)+2*p*q :=
    add_pos (mul_pos (by positivity) (by linarith)) (by nlinarith)
  exact mul_pos (mul_pos h1 h2) h3
