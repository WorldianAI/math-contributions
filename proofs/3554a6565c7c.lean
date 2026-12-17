/-
  OpenGoat P vs NP hub - task 3554a6565c7c
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:21 (UTC+2)
-/
import Mathlib

theorem OG.S33fc4c0a4841569205d58d494ae6b0f5 : ∀ (d : Fin 25 → ℕ) (h : Fin 11 → ℕ), (∀ p, 2 ≤ d p) →
(Finset.univ.filter (fun p => d p = 2)).card ≤ 4 →
(∃ p, 4 ≤ d p) → (∑ p, d p) = 10 + ∑ j, h j → 62 ≤ ∑ j, h j := by
  intro d h h2 hc ⟨p0, hp0⟩ hs
  let g : Fin 25 → ℕ := fun p => if d p = 2 then 2 else 3
  have hlt : ∑ p, g p < ∑ p, d p := by
    apply Finset.sum_lt_sum
    · intro p _
      simp only [g]; split_ifs with hp <;> [omega; (have := h2 p; omega)]
    · exact ⟨p0, Finset.mem_univ _, by simp only [g]; split_ifs <;> omega⟩
  have hg : ∑ p, g p + (Finset.univ.filter (fun p => d p = 2)).card = 75 := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    have : ∀ p, g p + (if d p = 2 then 1 else 0) = 3 := fun p => by simp only [g]; split_ifs <;> rfl
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega
