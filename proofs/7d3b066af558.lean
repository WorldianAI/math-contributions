/-
  OpenGoat P vs NP hub - task 7d3b066af558
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:26 (UTC+2)
-/
import Mathlib

theorem OG.S5ff542ad666c3afbee2ee7cc84e3d5e3 : ∀ (x y A B : ℕ → ℝ) (n : ℕ), let P := fun x y : ℝ => (max 0 (x - y))^2; let D := fun x y : ℝ => max 0 (x - y) / x; let G := fun x y z : ℝ => if y < x then y / x * (x - z)^2 - (max 0 (y - z))^2 else 0; let J := fun i : ℕ => G (x i) (y i) (x (i+1)) + (P (x (i+1)) (y (i+1)) - P (x (i+1)) (y i)); let H := fun i : ℕ => A i - D (x i) (y i) * (x i ^ 2 - x (i+1) ^ 2); (∀ i ≤ n, 0 ≤ x i ∧ 0 ≤ y i) → (∀ i < n, x (i+1) ≤ x i ∧ y (i+1) ≤ y i ∧ 0 ≤ H i) → P (x 0) (y 0) + (∑ i ∈ Finset.range n, (B i + J i + H i)) = P (x n) (y n) + (∑ i ∈ Finset.range n, (A i + B i)) := by
  intro x y A B n P D G J H hxy hmono
  have key : ∀ i ∈ Finset.range n, B i + J i + H i = (A i + B i) + (P (x (i+1)) (y (i+1)) - P (x i) (y i)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨hz, _, _⟩ := hmono i hi'
    obtain ⟨ha0, hb0⟩ := hxy i hi'.le
    simp only [J, H, G, P, D]
    generalize x i = a at *
    generalize y i = b at *
    generalize x (i+1) = z at *
    have e1 : max 0 (b - z) ^ 2 + max 0 (z - b) ^ 2 = (b - z)^2 := by
      rcases le_total b z with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    split_ifs with hlt
    · have ha : 0 < a := by linarith
      rw [max_eq_right (show (0:ℝ) ≤ a - b by linarith)]
      have e2 : b / a * (a - z)^2 - (a - b) / a * (a^2 - z^2) = -(a-b)^2 + (b-z)^2 := by
        field_simp; ring
      linarith
    · push_neg at hlt
      rw [max_eq_left (show a - b ≤ 0 by linarith), max_eq_left (show z - b ≤ 0 by linarith)]
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_range_sub (fun i => P (x i) (y i))]
  ring
