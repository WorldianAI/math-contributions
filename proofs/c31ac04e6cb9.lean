/-
  OpenGoat P vs NP hub - task c31ac04e6cb9
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:24 (UTC+2)
-/
import Mathlib

theorem OG.S6975bfa01f617b3230a0a5adf12b9da7 : ∀ (k : ℕ) (U V T : Finset (Fin k)), (∀ i ∈ T, i ∈ U → i ∉ V) → T.card + U.card + V.card ≤ 2 * k := by
  intro k U V T h
  have h1 := Finset.card_union_add_card_inter T U
  have h2 := Finset.card_union_add_card_inter (T ∩ U) V
  have hd : T ∩ U ∩ V = ∅ := by
    ext i; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]; exact fun ⟨⟨a, b⟩, c⟩ => h i a b c
  have hu1 : (T ∪ U).card ≤ k := by simpa using Finset.card_le_univ (T ∪ U)
  have hu2 : ((T ∩ U) ∪ V).card ≤ k := by simpa using Finset.card_le_univ ((T ∩ U) ∪ V)
  rw [hd, Finset.card_empty] at h2
  omega
