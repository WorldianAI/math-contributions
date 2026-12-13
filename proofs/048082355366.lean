/-
  OpenGoat P vs NP hub - task 048082355366
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 19:29 (UTC+2)
-/
import Mathlib

theorem OG.Sf37c5e159fce3bfcdd37c25171fd1a26 : ∀ (a b c d k : ℤ), a < b → c < d → 0 < k → ((∃ x : ℤ, (x + k) = a ∧ d = x) ↔ (max (a - k) d) ≤ (min (a - k) d)) := by
  intro a b c d k hab hcd hk
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨x, h⟩
    omega
  · intro h
    first | exact ⟨a - k, by omega⟩ | exact ⟨a, by omega⟩ | exact ⟨c, by omega⟩ | exact ⟨d, by omega⟩ | exact ⟨b - k, by omega⟩
