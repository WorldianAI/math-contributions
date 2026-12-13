/-
  OpenGoat P vs NP hub - task 81aa7aff385f
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 19:43 (UTC+2)
-/
import Mathlib

theorem OG.Seb935f5f5b4761197a8a3f7aa7fd86a5 : ∀ (a b c d k : ℤ), a < b → c < d → 0 < k → ((∃ x : ℤ, x < a ∧ b = (x + k) ∧ c = x ∧ d < (x + k)) ↔ (max (max (b - k) c) ((d - k) + 1)) ≤ (min (min (a - 1) (b - k)) c)) := by
  intro a b c d k hab hcd hk
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨x, h⟩
    omega
  · intro h
    first | exact ⟨a - k, by omega⟩ | exact ⟨a, by omega⟩ | exact ⟨c, by omega⟩ | exact ⟨d, by omega⟩ | exact ⟨b - k, by omega⟩
