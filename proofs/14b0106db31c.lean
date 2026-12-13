/-
  OpenGoat P vs NP hub - task 14b0106db31c
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 14:03 (UTC+2)
-/
import Mathlib

theorem OG.Se2b3d535366e2279fdcce243a6e53639 : ∀ (t : Fin 3 → Fin 3 → ℤ) (a b x y : Fin 3 → ℤ), (∀ i j, t i j = a i*x j+b i*y j) → (∀ i, t i i ≠ 0) → (∀ i j, i ≠ j → t i j*t j i = 0) → t 0 1*t 1 2*t 2 0 = 0 → t 0 2*t 2 1*t 1 0 = 0 → False := by
  intro t a b x y h hd hp hc1 hc2
  have key : t 0 0 * t 1 1 * t 2 2 + t 0 1 * t 1 2 * t 2 0 + t 0 2 * t 1 0 * t 2 1
      - t 0 2 * t 1 1 * t 2 0 - t 0 1 * t 1 0 * t 2 2 - t 0 0 * t 1 2 * t 2 1 = 0 := by
    simp only [h]; ring
  have p01 := hp 0 1 (by decide)
  have p02 := hp 0 2 (by decide)
  have p12 := hp 1 2 (by decide)
  have hz : t 0 0 * t 1 1 * t 2 2 = 0 := by
    linear_combination key - hc1 - hc2 + t 1 1 * p02 + t 2 2 * p01 + t 0 0 * p12
  exact mul_ne_zero (mul_ne_zero (hd 0) (hd 1)) (hd 2) hz
