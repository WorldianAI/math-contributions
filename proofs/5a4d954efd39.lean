/-
  OpenGoat P vs NP hub - task 5a4d954efd39
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:30 (UTC+2)
-/
import Mathlib

theorem OG.S3101112e2bca8170336523d8e83b87e4 : ∀ (p q : ℤ) (x y : ℕ → ℤ), (∀ i, x (i+1) = 1 + p*x i) → (∀ i, y (i+1) = 1 + q*y i) → ∀ (a b c d : ℤ) (i : ℕ), a+b*x (i+1)+c*y (i+1)+d*x (i+1)*y (i+1) = (a+b+c+d)+p*(b+d)*x i+q*(c+d)*y i+p*q*d*x i*y i := by
  intro p q x y hx hy a b c d i
  rw [hx i, hy i]; ring
