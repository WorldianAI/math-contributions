/-
  OpenGoat P vs NP hub - task a97706383a09
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 13:02 (UTC+2)
-/
import Mathlib

theorem OG.S5abccade2375169ef0caad30843e7c49 : ∀ (M h₁ h₂ l₁ l₂ z c_out : ℕ), 1 ≤ M → h₁ ≤ 1 → h₂ ≤ 1 → l₁ < M → l₂ < M → l₁ + l₂ < M → z < 2 * M → (M * h₁ + l₁) + (M * h₂ + l₂) = z + 2 * M * c_out → (c_out = 1 ↔ h₁ = 1 ∧ h₂ = 1) ∧ z / M = (h₁ + h₂) % 2 := by
  intro M h₁ h₂ l₁ l₂ z c_out hM h1 h2 hl1 hl2 hll hz he
  have hc : c_out < 2 := by
    by_contra hc
    push_neg at hc
    have : 2 * M * 2 ≤ 2 * M * c_out := Nat.mul_le_mul_left _ hc
    interval_cases h₁ <;> interval_cases h₂ <;> omega
  interval_cases h₁ <;> interval_cases h₂ <;> interval_cases c_out <;> simp at he ⊢ <;>
    first
    | omega
    | (constructor; omega; exact Nat.div_eq_of_lt (by omega))
    | exact Nat.div_eq_of_lt (by omega)
    | exact Nat.div_eq_of_lt_le (by omega) (by omega)
    | (refine ⟨by omega, Nat.div_eq_of_lt_le (by omega) (by omega)⟩)
