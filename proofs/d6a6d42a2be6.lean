/-
  OpenGoat P vs NP hub - task d6a6d42a2be6
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:54 (UTC+2)
-/
import Mathlib

theorem OG.S151c3eea9cdf57a763255ced56d3c5b8 : ∀ m : Fin 3 → Fin 42 → ℤ, (∀ i, (∑ t, m i t) = 42) → (∀ i, (∑ t, m i t * m i t) = 62) → (∀ i j, i ≠ j → (∑ t, m i t * m j t) = 36) → (∀ i, (∑ t, (m i t - 1) * (m i t - 1)) = 20) ∧ (∀ i j, i ≠ j → (∑ t, (m i t - 1) * (m j t - 1)) = -6) := by
  intro m h1 h2 h3
  have ex : ∀ i j, (∑ t, (m i t - 1) * (m j t - 1)) = (∑ t, m i t * m j t) - (∑ t, m i t) - (∑ t, m j t) + 42 := by
    intro i j
    have : ∀ t, (m i t - 1) * (m j t - 1) = m i t * m j t - m i t - m j t + 1 := fun t => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  exact ⟨fun i => by rw [ex, h2, h1]; norm_num, fun i j hij => by rw [ex, h3 i j hij, h1, h1]; norm_num⟩
