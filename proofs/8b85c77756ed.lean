/-
  OpenGoat P vs NP hub - task 8b85c77756ed
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 19:02 (UTC+2)
-/
import Mathlib

theorem OG.Sf2c396a8c61cd714267da86ec49321c3 : ∀ a b c : ℤ, (∃ d : ℤ, a < c ∧ c < d ∧ d < b) ↔ (a < c ∧ c + 1 < b) := by
  intro a b c
  constructor
  · rintro ⟨w, h⟩
    omega
  · intro h
    first | exact ⟨a + 1, by omega⟩ | exact ⟨c + 1, by omega⟩ | exact ⟨d + 1, by omega⟩ | exact ⟨b - 1, by omega⟩
