/-
  OpenGoat P vs NP hub - task 31c84bfe7803
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 14:22 (UTC+2)
-/
import Mathlib

theorem OG.S637189f232413c88c7a484105f9fef90 : ∀ (a b e f : ℚ), a < b → e < f → ((∃ c d : ℚ, c < d ∧ (a = c ∧ b < d) ∧ (f < c)) ↔ ((f < a))) := by
  intro a b e f hab hef
  constructor
  · rintro ⟨c, d, hcd, ⟨hac, hbd⟩, hfc⟩; linarith
  · intro h; exact ⟨a, b + 1, by linarith, ⟨rfl, by linarith⟩, h⟩
