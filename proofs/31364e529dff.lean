/-
  OpenGoat P vs NP hub - task 31364e529dff
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 04:12 (UTC+2)
-/
import Mathlib

theorem OG.S746ceef3b754080e65a79bae2afaf3d9 : ∀ (V I : Type) (E : Finset I) (a b : I → V) (w : I → ℝ) (s c : V → Bool), (∑ i ∈ E, if s (a i) = false ∧ s (b i) = false ∧ c (a i) ≠ c (b i) then w i else 0) + (∑ i ∈ E, if s (a i) = true ∨ s (b i) = true then w i else 0) - ((∑ i ∈ E, if s (a i) = true ∧ s (b i) = true ∧ c (a i) = c (b i) then w i else 0) + (∑ i ∈ E, if s (a i) ≠ s (b i) then w i else 0) / 2) ≤ max (∑ i ∈ E, if c (a i) ≠ c (b i) then w i else 0) (∑ i ∈ E, if (Bool.xor (c (a i)) (s (a i))) ≠ (Bool.xor (c (b i)) (s (b i))) then w i else 0) := by
  intro V I E a b w s c
  have key : ∀ i ∈ E, (if s (a i) = false ∧ s (b i) = false ∧ c (a i) ≠ c (b i) then w i else 0) + (if s (a i) = true ∨ s (b i) = true then w i else 0) - ((if s (a i) = true ∧ s (b i) = true ∧ c (a i) = c (b i) then w i else 0) + (if s (a i) ≠ s (b i) then w i else 0) / 2) = ((if c (a i) ≠ c (b i) then w i else 0) + (if (Bool.xor (c (a i)) (s (a i))) ≠ (Bool.xor (c (b i)) (s (b i))) then w i else 0)) / 2 := by
    intro i _
    cases s (a i) <;> cases s (b i) <;> cases c (a i) <;> cases c (b i) <;> simp <;> ring
  have avg : ∀ x y : ℝ, (x + y) / 2 ≤ max x y := fun x y => by
    linarith [le_max_left x y, le_max_right x y]
  rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl key, ← Finset.sum_div, Finset.sum_add_distrib]
  exact avg _ _
