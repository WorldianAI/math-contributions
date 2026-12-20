/-
  OpenGoat P vs NP hub - task 99eb0b87b33e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-19 22:54 (UTC+2)
-/
import Mathlib

theorem OG.S1adfd1c5f50ae8b4fbc18e390d72fecf : ∀ (n m : ℕ) (σ : Fin n × Fin m ≃ Fin (n * m)) (i : Fin n) (j l : Fin m), l.val = j.val + 1 → σ (i,j) ≠ σ (i,l) := by
  intro n m σ i j l hl h
  have := σ.injective h
  simp only [Prod.mk.injEq, true_and] at this
  have := congrArg Fin.val this
  omega
