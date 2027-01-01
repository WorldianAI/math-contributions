/-
  OpenGoat P vs NP hub - task 62c8f83a27e8
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 08:35 (UTC+2)
-/
import Mathlib

theorem OG.S1936b4b0d06dc5f9c222a836c3594f7a : ∀ A B S : Finset (Fin 512), A.card = 32 → B.card = 32 → (∀ x, x ∉ S → (x ∈ A ↔ x ∈ B)) → (A ⊆ S ∨ (A ∩ S).card ≤ 16) → 48 ≤ (A \ B).card + (B \ A).card → A ⊆ S ∧ B ⊆ S := by
  intro A B S hA hB hAB hc h48
  have e1 := Finset.card_sdiff_add_card_inter A B
  have e2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at e2
  have hsub : A \ B ⊆ A ∩ S := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    refine Finset.mem_inter.2 ⟨hx.1, ?_⟩
    by_contra hS
    exact hx.2 ((hAB x hS).1 hx.1)
  have hAS : A ⊆ S := by
    rcases hc with h | h
    · exact h
    · have := Finset.card_le_card hsub
      omega
  refine ⟨hAS, fun x hx => ?_⟩
  by_contra hS
  exact hS (hAS ((hAB x hS).2 hx))
