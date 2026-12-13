/-
  OpenGoat P vs NP hub - task 8bbe1a3942fb
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 11:08 (UTC+2)
-/
import Mathlib

theorem OG.See626dea356160ed295ea8a4ba14a318 : ∀ (n : ℕ) (A B C D R H E : Finset (Fin n)), C \ A ⊆ H → D \ B ⊆ H → R \ (C ∩ D) ⊆ E → R \ (A ∩ B) ⊆ H ∪ E := by
  intro n A B C D R H E h1 h2 h3 x hx
  have k1 := @h1 x; have k2 := @h2 x; have k3 := @h3 x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at *
  tauto
