/-
  OpenGoat P vs NP hub - task 19834588778a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 08:22 (UTC+2)
-/
import Mathlib

theorem OG.S744c859f524580568d91c0b76da9d535 : ∀ t : ℚ, (t = 1 ∨ t = -1) → ∀ a b c d : ℚ, let w := a - b + t*c + d; (6*a = w ∧ 6*(a+b) = -w ∧ 6*c = t*w ∧ 6*(a+b+d) = w) ↔ (b = -2*a ∧ c = t*a ∧ d = 2*a) := by
  intro t ht a b c d w
  simp only [w]
  rcases ht with rfl | rfl
  · constructor
    · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; subst h1 h2 h3; refine ⟨by ring, by ring, by ring, by ring⟩
  · constructor
    · rintro ⟨h1, h2, h3, h4⟩; refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; subst h1 h2 h3; refine ⟨by ring, by ring, by ring, by ring⟩
