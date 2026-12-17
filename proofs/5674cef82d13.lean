/-
  OpenGoat P vs NP hub - task 5674cef82d13
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:37 (UTC+2)
-/
import Mathlib

theorem OG.Sa5889df97dedee92137eb940ea8ef218 : ∀ (m a b e s : ℕ) (A : ℕ → Finset ℕ) (S : Finset ℕ), m-a-e ≤ S.card → (∀ k, a ≤ k → k < b → S ⊆ A k) → ∀ i j, a ≤ i → i ≤ j → j < b → (fun i j : ℕ => ∃ T : Finset ℕ, m - i - (e+s) ≤ T.card ∧ ∀ k, i ≤ k → k ≤ j → T ⊆ A k) i j := by
  intro m a b e s A S hS hA i j hi hij hj
  exact ⟨S, by omega, fun k hk1 hk2 => hA k (by omega) (by omega)⟩
