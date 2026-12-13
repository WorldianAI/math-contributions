/-
  OpenGoat P vs NP hub - task 808a0f54fe59
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:12 (UTC+2)
-/
import Mathlib

theorem OG.S631258cbc46bfc30e4b0ffe453cd5542 : ∀ S : Finset (Fin 30), 5 ≤ S.card → ∀ a b c d : Fin 30, ∃ e ∈ S, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
  intro S hS a b c d
  by_contra h
  push_neg at h
  have hsub : S ⊆ {a, b, c, d} := by
    intro e he
    by_cases ha : e = a; · simp [ha]
    by_cases hb : e = b; · simp [hb]
    by_cases hc : e = c; · simp [hc]
    simp [h e he ha hb hc]
  have := Finset.card_le_card hsub
  have h4 : ({a, b, c, d} : Finset (Fin 30)).card ≤ 4 := Finset.card_le_four
  omega
