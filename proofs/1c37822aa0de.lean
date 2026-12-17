/-
  OpenGoat P vs NP hub - task 1c37822aa0de
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:00 (UTC+2)
-/
import Mathlib

theorem OG.S425ef61841bb986466eb287bd7c7acdd : ∀ (m i j e d s : ℕ) (A : ℕ → Finset ℕ) (S T : Finset ℕ), m-i-e ≤ S.card → S.card ≤ T.card+d → (∀ k, i ≤ k → k ≤ j → T ⊆ A k) → ∀ u v, i+(d-s) ≤ u → u ≤ v → v ≤ j → (fun i j : ℕ => ∃ T : Finset ℕ, m - i - (e+s) ≤ T.card ∧ ∀ k, i ≤ k → k ≤ j → T ⊆ A k) u v := by
  intro m i j e d s A S T h1 h2 hT u v hu huv hv
  exact ⟨T, by omega, fun k hk1 hk2 => hT k (by omega) (by omega)⟩
