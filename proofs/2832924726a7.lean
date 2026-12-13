/-
  OpenGoat P vs NP hub - task 2832924726a7
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 14:16 (UTC+2)
-/
import Mathlib

theorem OG.Sc9678ef37fe855741e3a27e159aa263b : ∀ (a b e f : ℚ), a < b → e < f → ((∃ c d : ℚ, c < d ∧ (a = c ∧ b < d) ∧ (f = c)) ↔ ((f = a))) := by
  intro a b e f hab hef
  constructor
  · rintro ⟨c, d, hcd, ⟨hac, hbd⟩, hfc⟩; rw [hfc, hac]
  · intro h; exact ⟨a, b + 1, by linarith, ⟨rfl, by linarith⟩, h⟩
