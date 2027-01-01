/-
  OpenGoat P vs NP hub - task 41cf56ad7b65
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 08:36 (UTC+2)
-/
import Mathlib

theorem OG.S690c3e84f7824957fb7e7e9497a605d0 : ∀ (d : ℕ) (P Q : ℕ → ℕ) (N : ℕ → Finset ℕ), (∀ i : Fin (d+2), P i = Q i) → ∀ t : ℕ, t ≤ d+1 → (∏ i ∈ Finset.range t, ((N (P (i+1))).card - 1)) = ∏ i ∈ Finset.range t, ((N (Q (i+1))).card - 1) := by
  intro d P Q N h t ht
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have := h ⟨i+1, by omega⟩
  simp only at this
  rw [this]
