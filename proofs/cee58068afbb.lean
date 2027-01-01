/-
  OpenGoat P vs NP hub - task cee58068afbb
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 10:18 (UTC+2)
-/
import Mathlib

theorem OG.Sa29f1a678b641a8926aed198161a8848 : ∀ (m D : ℕ) (c : Fin m → Bool → ℕ), (∑ j, (c j true + c j false)) ≤ 2 * D + (∑ j, ((c j true - c j false) + (c j false - c j true))) → ∃ b : Fin m → Bool, (∑ j, c j (b j)) ≤ D := by
  intro m D c h
  refine ⟨fun j => decide (c j true ≤ c j false), ?_⟩
  have pt : ∀ j, 2 * c j (decide (c j true ≤ c j false)) + ((c j true - c j false) + (c j false - c j true)) = c j true + c j false := by
    intro j
    by_cases hj : c j true ≤ c j false
    · simp only [hj, decide_true]; omega
    · simp only [hj, decide_false]; omega
  have hs : 2 * (∑ j, c j (decide (c j true ≤ c j false))) + ∑ j, ((c j true - c j false) + (c j false - c j true)) = ∑ j, (c j true + c j false) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => pt j)
  show (∑ j, c j (decide (c j true ≤ c j false))) ≤ D
  omega
