/-
  OpenGoat P vs NP hub - task 0cff29328376
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 03:42 (UTC+2)
-/
import Mathlib

theorem OG.Sb558081f9807c4f77cd3aa53ec9e1816 : ∀ n d t : ℕ, 8 ≤ d → n*d^2 ≤ 4*t + 4*d*n → n*d^2 ≤ 8*t := by
  intro n d t hd h
  have h8 : 8*(d*n) ≤ n*d^2 := by
    calc 8*(d*n) ≤ d*(d*n) := Nat.mul_le_mul_right _ hd
      _ = n*d^2 := by ring
  nlinarith
