/-
  OpenGoat P vs NP hub - task 6903677843bf
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 23:13 (UTC+2)
-/
import Mathlib

theorem OG.S82af722d32eeecc7bc4c78d3accda784 : ∀ (S : List Bool → ℕ → ℤ) (U : List Bool → ℤ) (C : ℕ → ℤ) (d h : ℕ) (a b : ℤ), (∀ w j, S (false :: w) j = S w (j+1)) → (∀ w j, S (true :: w) j = S w (j+1) - U w * C j) → (∀ j, a*C (j+h) = b*C j) → (∀ j, d ≤ j → a*S [] (j+h) = b*S [] j) → ∀ w : List Bool, ∀ j, d ≤ w.length+j → a*S w (j+h) = b*S w j := by
  intro S U C d h a b hF hT hC hN w
  induction w with
  | nil => intro j hj; exact hN j (by simpa using hj)
  | cons x w ih =>
    intro j hj
    have ih' := ih (j+1) (by simp at hj; omega)
    rw [show j + 1 + h = j + h + 1 by ring] at ih'
    cases x
    · rw [hF, hF]; exact ih'
    · rw [hT, hT]; linear_combination ih' - U w * hC j
