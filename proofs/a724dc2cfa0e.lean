/-
  OpenGoat P vs NP hub - task a724dc2cfa0e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 17:56 (UTC+2)
-/
import Mathlib

theorem OG.S0a610e605a664d5fbd6ad4fa431bf1d1 : ∀ (a b c d m : ℤ), a < b → c < d → ((∃ r : ℤ, 0 < r ∧ (m - r = a) ∧ (m + r = b) ∧ (m - r = c) ∧ (d < m + r)) ↔ (max (max (max (max 1 (m - a)) (b - m)) (m - c)) (d - m + 1)) ≤ (min (min (m - a) (b - m)) (m - c))) := by
  intro a b c d m hab hcd
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨r, h⟩
    omega
  · intro h
    first
    | exact ⟨1, by omega⟩
    | exact ⟨m - a, by omega⟩
    | exact ⟨m - c, by omega⟩
    | exact ⟨m - d, by omega⟩
    | exact ⟨b - m, by omega⟩
    | exact ⟨max (max 1 (m - c + 1)) (d - m + 1), by omega⟩
    | (rcases le_total (m - c + 1) (d - m + 1) with hh | hh <;> rcases le_total 1 (m - c + 1) with h1 | h1 <;>
       rcases le_total 1 (d - m + 1) with h2 | h2 <;>
       first | exact ⟨1, by omega⟩ | exact ⟨m - c + 1, by omega⟩ | exact ⟨d - m + 1, by omega⟩)
