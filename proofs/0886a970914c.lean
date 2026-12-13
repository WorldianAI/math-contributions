/-
  OpenGoat P vs NP hub - task 0886a970914c
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 11:06 (UTC+2)
-/
import Mathlib

theorem OG.S5ed6e2311ed4520e541e9894fda310c1 : ∀ (n : ℕ) (A B C D R H E : Finset (Fin n)), A \ C ⊆ H → B \ D ⊆ H → (C ∪ D) \ R ⊆ E → (A ∪ B) \ R ⊆ H ∪ E := by
  intro n A B C D R H E h1 h2 h3 x hx
  have k1 := @h1 x; have k2 := @h2 x; have k3 := @h3 x
  simp only [Finset.mem_sdiff, Finset.mem_union] at *
  tauto
