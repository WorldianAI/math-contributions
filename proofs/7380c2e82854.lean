/-
  OpenGoat P vs NP hub - task 7380c2e82854
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 08:11 (UTC+2)
-/
import Mathlib

theorem OG.S40f2478d733a7c0cca7016d4b9ff9baa : ∀ (i j : Fin 3) (a b d : ℤ), a ≠ 0 → d ≠ 0 →
  ¬ ∃ (v : Fin 3 → ℤ) (s t : ℤ), s * v i = -a ∧ s * v j = b ∧ t * v i = 0 ∧ t * v j = d := by
  rintro i j a b d ha hd ⟨v, s, t, h1, h2, h3, h4⟩
  have hvi : v i ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact ha (by linarith)
  have ht : t = 0 := (mul_eq_zero.mp h3).resolve_right hvi
  rw [ht, zero_mul] at h4
  exact hd h4.symm
