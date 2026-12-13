/-
  OpenGoat P vs NP hub - task 813b8853e39f
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 18:56 (UTC+2)
-/
import Mathlib

theorem OG.S3419ec4ac8d64c2df48a09ebf268e0bf : ∀ a b c : ℤ, (∃ d : ℤ, a = c ∧ a < d ∧ d < b) ↔ (a = c ∧ a + 1 < b) := by
  intro a b c
  constructor
  · rintro ⟨w, h⟩
    omega
  · intro h
    first | exact ⟨a + 1, by omega⟩ | exact ⟨c + 1, by omega⟩ | exact ⟨d + 1, by omega⟩ | exact ⟨b - 1, by omega⟩
