/-
  OpenGoat P vs NP hub - task 52fad0e2e91e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 19:35 (UTC+2)
-/
import Mathlib

theorem OG.S216ed80a60ddf4146d618ab5e3091bfe : ∀ (a b c d k : ℤ), a < b → c < d → 0 < k → ((∃ x : ℤ, a = x ∧ b = (x + k) ∧ c = x ∧ d < (x + k)) ↔ (max (max (max a (b - k)) c) ((d - k) + 1)) ≤ (min (min a (b - k)) c)) := by
  intro a b c d k hab hcd hk
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨x, h⟩
    omega
  · intro h
    first | exact ⟨a - k, by omega⟩ | exact ⟨a, by omega⟩ | exact ⟨c, by omega⟩ | exact ⟨d, by omega⟩ | exact ⟨b - k, by omega⟩
