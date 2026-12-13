/-
  OpenGoat P vs NP hub - task 02a3f8ab2482
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 14:19 (UTC+2)
-/
import Mathlib

theorem OG.S2029b40277656c96f3fb06add830da26 : ∀ (a b e f : ℚ), a < b → e < f → ((∃ c d : ℚ, c < d ∧ (a = c ∧ b < d) ∧ (e = c ∧ f < d)) ↔ ((a = e ∧ b < f) ∨ (a = e ∧ b = f) ∨ (e = a ∧ f < b))) := by
  intro a b e f hab hef
  constructor
  · rintro ⟨c, d, hcd, ⟨hac, hbd⟩, hec, hfd⟩
    rcases lt_trichotomy b f with h | h | h
    · left; exact ⟨by rw [hac, hec], h⟩
    · right; left; exact ⟨by rw [hac, hec], h⟩
    · right; right; exact ⟨by rw [hac, hec], h⟩
  · intro h
    have m1 := le_max_left b f; have m2 := le_max_right b f
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a, max b f + 1, by linarith, ⟨rfl, by linarith⟩, h1.symm, by linarith⟩
    · exact ⟨a, max b f + 1, by linarith, ⟨rfl, by linarith⟩, h1.symm, by linarith⟩
    · exact ⟨a, max b f + 1, by linarith, ⟨rfl, by linarith⟩, h1, by linarith⟩
