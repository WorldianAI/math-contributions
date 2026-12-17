/-
  OpenGoat P vs NP hub - task 7b5a87dadf1a
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:19 (UTC+2)
-/
import Mathlib

theorem OG.S9b3ea4e119f0deff571a62fbb1502f4c : ∀ (k n : ℕ), ∃ W : Finset ((Fin k → Fin 3) × Fin (n+1) × Fin (n+1)), (∀ w, w ∈ W) ∧ W.card = 3^k * ((n+1)*(n+1)) := by
  intro k n
  refine ⟨Finset.univ, fun w => Finset.mem_univ w, ?_⟩
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
