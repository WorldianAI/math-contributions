/-
  OpenGoat P vs NP hub - task 0176c5a7adf2
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 12:43 (UTC+2)
-/
import Mathlib

theorem OG.S4a48d8bc2167d8e89a02aed795ac1c28 : ∀ (n : ℕ) (h : Fin n → ℤ), Function.Injective h → let h1 : Fin n → ℤ := fun i => - h i; Function.Injective h1 ∧ (∀ i j : Fin n, h1 j - h1 i = -(h j - h i)) ∧ (∀ a b c d : Fin n, (¬ (min (h a) (h b) < min (h c) (h d) ∧ min (h c) (h d) < max (h a) (h b) ∧ max (h a) (h b) < max (h c) (h d)) ∧ ¬ (min (h c) (h d) < min (h a) (h b) ∧ min (h a) (h b) < max (h c) (h d) ∧ max (h c) (h d) < max (h a) (h b))) ↔ (¬ (min (h1 a) (h1 b) < min (h1 c) (h1 d) ∧ min (h1 c) (h1 d) < max (h1 a) (h1 b) ∧ max (h1 a) (h1 b) < max (h1 c) (h1 d)) ∧ ¬ (min (h1 c) (h1 d) < min (h1 a) (h1 b) ∧ min (h1 a) (h1 b) < max (h1 c) (h1 d) ∧ max (h1 c) (h1 d) < max (h1 a) (h1 b)))) := by
  intro n h hinj h1
  refine ⟨fun a b hab => hinj (neg_inj.1 hab), fun i j => by simp only [h1]; ring, ?_⟩
  intro a b c d
  simp only [h1, min_neg_neg, max_neg_neg, neg_lt_neg_iff]
  tauto
