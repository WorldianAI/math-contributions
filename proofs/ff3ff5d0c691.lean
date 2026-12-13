/-
  OpenGoat P vs NP hub - task ff3ff5d0c691
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:40 (UTC+2)
-/
import Mathlib

theorem OG.S53ccb0aefd09a038ae120be2b7deca5d : ∀ (x a b r : ℤ), 0 ≤ r → ((∀ k : ℕ, |x + ([a,b].take k).sum| ≤ r) ∧ |a| = r ∧ |b| = 2*r ↔ x = 0 ∧ ((a = r ∧ b = -(2*r)) ∨ (a = -r ∧ b = 2*r))) := by
  intro x a b r hr
  constructor
  · rintro ⟨h, ha, hb⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp at h0 h1 h2
    rw [abs_le] at h0 h1 h2
    rcases abs_eq hr |>.mp ha with ha' | ha' <;>
    rcases abs_eq (by omega : (0:ℤ) ≤ 2*r) |>.mp hb with hb' | hb' <;>
    · constructor <;> omega
  · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · refine ⟨fun k => ?_, abs_of_nonneg hr, by rw [abs_neg, abs_of_nonneg (by omega)]⟩
      rcases k with _ | _ | k <;> simp [abs_le] <;> (try constructor) <;> omega
    · refine ⟨fun k => ?_, by rw [abs_neg, abs_of_nonneg hr], abs_of_nonneg (by omega)⟩
      rcases k with _ | _ | k <;> simp [abs_le] <;> (try constructor) <;> omega
