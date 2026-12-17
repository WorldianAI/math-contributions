/-
  OpenGoat P vs NP hub - task 09e62dfb6295
  Points: 54
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:39 (UTC+2)
-/
import Mathlib

theorem OG.S4fdcb44acb6404504da32c9d3dba7bae : ∀ (b z r : ℕ) (G : ℕ → ℕ → Prop), b ≤ z → (∀ i, b ≤ i → i ≤ z → G i i) → (∀ i j, b+r ≤ i → i ≤ j → j ≤ z → G i j) → ∃ f : ℕ → ℕ, (∀ i, b ≤ i → i < (z+1) → f i < r+1) ∧ ∀ i j, b ≤ i → i ≤ j → j < (z+1) → f i ≤ f j ∧ (f i = f j → G i j) := by
  intro b z r G hbz hd hG
  refine ⟨fun i => min (i-b) r, fun i _ _ => by simp only; omega, fun i j hi hij hj => ⟨by simp only; omega, fun e => ?_⟩⟩
  simp only at e
  by_cases h : i - b < r
  · have : i = j := by omega
    subst this; exact hd i hi (by omega)
  · exact hG i j (by omega) hij (by omega)
