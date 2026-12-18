/-
  OpenGoat P vs NP hub - task 32a43f96aa42
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 00:12 (UTC+2)
-/
import Mathlib

theorem OG.S619bd69ce456797c7c2f12ff07d3612c : ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 4 → (∀ u a b : F, u ^ 3 = 1 → a ^ 3 = 1 → b ^ 3 = 1 → (u ^ 2 + u * a + a ^ 2) * (u ^ 2 + u * b + b ^ 2) = (u ^ 2 + u * a + a ^ 2) * (a ^ 2 + a * b + b ^ 2)) ∧ ∀ (u a b C1 Q1 C2 Q2 : F), u ^ 3 = 1 → a ^ 3 = 1 → b ^ 3 = 1 → C1 + Q1 * (u ^ 2 + u * a + a ^ 2) = 1 → C2 + Q2 * (u ^ 2 + u * b + b ^ 2) = 1 → C1 + (Q1 * (u ^ 2 + u * a + a ^ 2)) * C2 + (Q1 * Q2 * (u ^ 2 + u * a + a ^ 2)) * (a ^ 2 + a * b + b ^ 2) = 1 ∧ ¬ (C1 = 0 ∧ C2 = 0 ∧ a ^ 2 + a * b + b ^ 2 = 0) := by
  intro F _ _ _
  have Z : ∀ x y : F, x ^ 3 = 1 → y ^ 3 = 1 → x ≠ y → x ^ 2 + x * y + y ^ 2 = 0 := by
    intro x y hx hy hxy
    have e : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by
      have : (x - y) * (x ^ 2 + x * y + y ^ 2) = x ^ 3 - y ^ 3 := by ring
      rw [this, hx, hy, sub_self]
    rcases mul_eq_zero.1 e with h | h
    · exact absurd (sub_eq_zero.1 h) hxy
    · exact h
  have P1 : ∀ u a b : F, u ^ 3 = 1 → a ^ 3 = 1 → b ^ 3 = 1 → (u ^ 2 + u * a + a ^ 2) * (u ^ 2 + u * b + b ^ 2) = (u ^ 2 + u * a + a ^ 2) * (a ^ 2 + a * b + b ^ 2) := by
    intro u a b hu ha hb
    by_cases h : u = a
    · subst h; rfl
    · rw [Z u a hu ha h, zero_mul, zero_mul]
  refine ⟨P1, ?_⟩
  intro u a b C1 Q1 C2 Q2 hu ha hb h1 h2
  have hp := P1 u a b hu ha hb
  have main : C1 + (Q1 * (u ^ 2 + u * a + a ^ 2)) * C2 + (Q1 * Q2 * (u ^ 2 + u * a + a ^ 2)) * (a ^ 2 + a * b + b ^ 2) = 1 := by
    linear_combination h1 + Q1 * (u ^ 2 + u * a + a ^ 2) * h2 - Q1 * Q2 * hp
  refine ⟨main, ?_⟩
  rintro ⟨hc1, hc2, hg⟩
  rw [hc1, hc2, hg] at main
  simp at main
