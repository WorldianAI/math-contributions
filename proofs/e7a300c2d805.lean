/-
  OpenGoat P vs NP hub - task e7a300c2d805
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 12:17 (UTC+2)
-/
import Mathlib

theorem OG.S64c7553fa2c8093cf1ff5dd0d9a3b75a : ∀ p q : ℚ, (p = 0 ∨ p = 1) → (q = 0 ∨ q = 1) → let b := (1-p)/2; let d := (1-q)/2-b/2; ((∀ u v : ℚ, (1-q)*(1/2-b-d) = 0 ∧ (-q)*((u-1)*b+(v-1)*d) = 0) ↔ p = 1) := by
  intro p q hp hq b d
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · constructor
    · intro h
      have := (h 0 0).1
      norm_num [b, d] at this
    · intro h; norm_num at h
  · constructor
    · intro h
      have := (h 0 1).2
      norm_num [b, d] at this
    · intro h; norm_num at h
  · constructor
    · intro _; rfl
    · intro _ u v
      simp only [b, d]
      constructor <;> ring
  · constructor
    · intro _; rfl
    · intro _ u v
      simp only [b, d]
      constructor <;> ring
