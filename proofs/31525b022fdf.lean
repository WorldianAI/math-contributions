/-
  OpenGoat P vs NP hub - task 31525b022fdf
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:05 (UTC+2)
-/
import Mathlib

theorem OG.Scb956eac7b78beb062935446231d565b : ∀ (n k : ℕ) (u v : Fin k → Fin n) (x y : Fin n → Bool), (∃ t : Fin k → Fin 3, ∀ e, t e ≠ 0 ∧ t e ≠ (if x (u e) then 1 else 0) ∧ t e ≠ (if y (v e) then 2 else 0)) ↔ ∀ e, x (u e) = true → y (v e) = false := by
  intro n k u v x y
  constructor
  · rintro ⟨t, ht⟩ e hx
    by_contra hy
    simp only [Bool.not_eq_false] at hy
    have := ht e
    rw [hx, hy] at this
    simp at this
    obtain ⟨h0, h1, h2⟩ := this
    revert h0 h1 h2
    generalize t e = z
    fin_cases z <;> decide
  · intro h
    refine ⟨fun e => if x (u e) then 2 else 1, fun e => ?_⟩
    by_cases hx : x (u e) = true
    · have hy := h e hx
      simp [hx, hy]
    · simp only [Bool.not_eq_true] at hx
      cases hy : y (v e) <;> simp [hx, hy]
