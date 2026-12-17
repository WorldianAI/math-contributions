/-
  OpenGoat P vs NP hub - task b7af9e32139e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:11 (UTC+2)
-/
import Mathlib

theorem OG.S49570ec15b729b25c11f3750abfe22d8 : ∀ (p b : ℤ) (x s : ℕ → ℤ), s 0 = 0 → (∀ i, s (i+1) = 1+p*s i) → (∀ i, x (i+1) = b+p*x i) → ∀ i, x i = x 0 + (b+(p-1)*x 0)*s i := by
  intro p b x s hs0 hs hx i
  induction i with
  | zero => simp [hs0]
  | succ i ih => rw [hx, hs, ih]; ring
