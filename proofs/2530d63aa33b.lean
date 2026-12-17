/-
  OpenGoat P vs NP hub - task 2530d63aa33b
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:04 (UTC+2)
-/
import Mathlib

theorem OG.Sc2fa5a978247bce16ddafff7806dc228 : ∀ (a m : ℕ) (G : ℕ → ℕ → Prop), (∀ i j, a ≤ i → i ≤ j → j < m → G i j) → ∃ f : ℕ → ℕ, (∀ i, a ≤ i → i < m → f i < 1) ∧ ∀ i j, a ≤ i → i ≤ j → j < m → f i ≤ f j ∧ (f i = f j → G i j) := by
  intro a m G h
  exact ⟨fun _ => 0, fun _ _ _ => Nat.zero_lt_one, fun i j hi hij hj => ⟨le_refl _, fun _ => h i j hi hij hj⟩⟩
