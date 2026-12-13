/-
  OpenGoat P vs NP hub - task d7eef6f4a1bb
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 23:19 (UTC+2)
-/
import Mathlib

theorem OG.S37dd22e91d35a33ae609d7f351930cf6 : ∀ (p : ℤ), p ≠ 0 → ∃ q r : ℤ, p+q ≠ 0 ∧ p+r ≠ 0 ∧ p+q+r = 0 ∧ q ≠ 0 ∧ r ≠ 0 := by
  intro p hp
  exact ⟨p, -2*p, by omega, by omega, by ring, hp, by omega⟩
