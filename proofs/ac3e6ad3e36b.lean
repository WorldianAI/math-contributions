/-
  OpenGoat P vs NP hub - task ac3e6ad3e36b
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:28 (UTC+2)
-/
import Mathlib

theorem OG.S221fb76d7875958a054f0ef65c99bc49 : ∀ (a b z m r : ℕ) (L : ℕ → ℕ) (G : ℕ → ℕ → Prop), a ≤ b → b ≤ z → z < m → (L z = L a ∨ L z = L b) → (∀ x y, a ≤ x → x ≤ y → y < m → L x = L y → ∀ i j, x+r ≤ i → i ≤ j → j ≤ y → G i j) → (∀ i j, b+r ≤ i → i ≤ j → j ≤ z → G i j) := by
  intro a b z m r L G hab hbz hzm hL h i j hi hij hj
  rcases hL with e | e
  · exact h a z le_rfl (by omega) hzm e.symm i j (by omega) hij hj
  · exact h b z hab hbz hzm e.symm i j hi hij hj
