/-
  OpenGoat P vs NP hub - task de25b7ac3c15
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 11:29 (UTC+2)
-/
import Mathlib

theorem OG.S41e5c85d5824b245c759a54c6e3a8a3f : let T := fun n : ℕ => n * (n - 1) / 2; ∀ v : ℕ, 3 ≤ v → v ≤ T v := by
  intro T v hv
  show v ≤ v * (v - 1) / 2
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  exact Nat.mul_le_mul_left v (by omega)
