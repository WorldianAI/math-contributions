/-
  OpenGoat P vs NP hub - task 44f895190a0e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 05:06 (UTC+2)
-/
import Mathlib

theorem OG.S9d1360cccc9e5b8e8e07fa4aa889cfb0 : ∀ (d r : ℕ) (z : ℝ), (∏ i ∈ Finset.range d, (-z + 2 ^ i) ^ r - ∏ i ∈ Finset.range d, (-(-z) + 2 ^ i) ^ r) / (∏ i ∈ Finset.range d, (-z + 2 ^ i) ^ r + ∏ i ∈ Finset.range d, (-(-z) + 2 ^ i) ^ r) = -((∏ i ∈ Finset.range d, (z + 2 ^ i) ^ r - ∏ i ∈ Finset.range d, (-z + 2 ^ i) ^ r) / (∏ i ∈ Finset.range d, (z + 2 ^ i) ^ r + ∏ i ∈ Finset.range d, (-z + 2 ^ i) ^ r)) := by
  intro d r z
  simp only [neg_neg]
  rw [add_comm (∏ i ∈ Finset.range d, (z + 2 ^ i) ^ r), ← neg_div, neg_sub]
