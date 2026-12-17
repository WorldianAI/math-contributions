/-
  OpenGoat P vs NP hub - task dc1c7da90c25
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 13:49 (UTC+2)
-/
import Mathlib

theorem OG.S016e6f3ae1d2e9bf9915cd5e19b2ebde : ∀ (M h₁ h₂ l₁ l₂ z c_out : ℕ), 1 ≤ M → h₁ ≤ 1 → h₂ ≤ 1 → l₁ < M → l₂ < M → M ≤ l₁ + l₂ → z < 2 * M → (M * h₁ + l₁) + (M * h₂ + l₂) = z + 2 * M * c_out → (c_out = 1 ↔ h₁ = 1 ∨ h₂ = 1) := by
  intro M h₁ h₂ l₁ l₂ z c_out hM h1 h2 hl1 hl2 hll hz he
  have hc : c_out < 2 := by
    by_contra hc
    push_neg at hc
    have : 2 * M * 2 ≤ 2 * M * c_out := Nat.mul_le_mul_left _ hc
    interval_cases h₁ <;> interval_cases h₂ <;> omega
  interval_cases h₁ <;> interval_cases h₂ <;> interval_cases c_out <;> simp at he ⊢ <;> omega
