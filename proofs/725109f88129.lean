/-
  OpenGoat P vs NP hub - task 725109f88129
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:44 (UTC+2)
-/
import Mathlib

theorem OG.S270ecc21020e3399aa06823c025ff3bb : ∀ (a b z m r : ℕ) (G : ℕ → ℕ → Prop), a < b → b ≤ z → z < m → (∀ i, a ≤ i → i < m → G i i) → (∀ i j, a ≤ i → i ≤ j → j < b → G i j) → (∀ i j, b+r ≤ i → i ≤ j → j ≤ z → G i j) → ∃ f : ℕ → ℕ, (∀ i, a ≤ i → i < (z+1) → f i < r+2) ∧ ∀ i j, a ≤ i → i ≤ j → j < (z+1) → f i ≤ f j ∧ (f i = f j → G i j) := by
  intro a b z m r G hab hbz hzm hd h1 h2
  refine ⟨fun i => if i < b then 0 else 1 + min (i-b) r, fun i _ _ => by simp only; split_ifs <;> omega, fun i j hi hij hj => ⟨by simp only; split_ifs <;> omega, fun e => ?_⟩⟩
  simp only at e
  by_cases hjb : j < b
  · exact h1 i j hi hij hjb
  · have hib : ¬ i < b := by
      intro hib; rw [if_pos hib, if_neg hjb] at e; omega
    rw [if_neg hib, if_neg hjb] at e
    by_cases h : i - b < r
    · have : i = j := by omega
      subst this; exact hd i hi (by omega)
    · exact h2 i j (by omega) hij (by omega)
