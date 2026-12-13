/-
  OpenGoat P vs NP hub - task f53353fe6f51
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 18:51 (UTC+2)
-/
import Mathlib

theorem OG.S9f942e589c95a0c8354ef4d7aed21aa1 : ∀ a c d : ℤ, (∃ b : ℤ, a < c ∧ c < d ∧ d < b) ↔ (a < c ∧ c < d) := by
  intro a c d
  constructor
  · rintro ⟨w, h⟩
    omega
  · intro h
    first | exact ⟨a + 1, by omega⟩ | exact ⟨c + 1, by omega⟩ | exact ⟨d + 1, by omega⟩ | exact ⟨b - 1, by omega⟩
