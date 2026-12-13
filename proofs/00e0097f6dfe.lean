/-
  OpenGoat P vs NP hub - task 00e0097f6dfe
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 14:12 (UTC+2)
-/
import Mathlib

theorem OG.S49cc290a37c828184a03cbc1b74318c7 : ∀ (a b e f : ℚ), a < b → e < f → ((∃ c d : ℚ, c < d ∧ (a = c ∧ b < d) ∧ (e < c ∧ c < f ∧ f < d)) ↔ ((e < a ∧ b < f) ∨ (e < a ∧ b = f) ∨ (e < a ∧ a < f ∧ f < b))) := by
  intro a b e f hab hef
  constructor
  · rintro ⟨c, d, hcd, ⟨hac, hbd⟩, hec, hcf, hfd⟩
    rcases lt_trichotomy b f with h | h | h
    · left; exact ⟨by linarith, h⟩
    · right; left; exact ⟨by linarith, h⟩
    · right; right; exact ⟨by linarith, by linarith, h⟩
  · intro h
    have m1 := le_max_left b f; have m2 := le_max_right b f
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨a, max b f + 1, by linarith, ⟨rfl, by linarith⟩, h1, by linarith, by linarith⟩
    · exact ⟨a, max b f + 1, by linarith, ⟨rfl, by linarith⟩, h1, by linarith, by linarith⟩
    · exact ⟨a, max b f + 1, by linarith, ⟨rfl, by linarith⟩, h1, h2, by linarith⟩
