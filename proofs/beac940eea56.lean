/-
  OpenGoat P vs NP hub - task beac940eea56
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 03:22 (UTC+2)
-/
import Mathlib

theorem OG.Sbe08de07a5b6dc55a1d897768bb1a8a0 : ∀ (k m p r h d : ℕ), p + r < m → h + d = r → 2 ≤ k → ((k * (k - 1) / 2) * h * (m - p - r) = (k * (k - 1) / 2) * r * (m - p - r) ↔ d = 0) := by
  intro k m p r h d hm hr hk
  have h2 : 2 ≤ k * (k - 1) := by
    calc 2 = 2 * 1 := by norm_num
      _ ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
  have hc : 0 < k * (k - 1) / 2 := Nat.div_pos h2 (by norm_num)
  have hX : 0 < m - p - r := by omega
  subst hr
  generalize k * (k - 1) / 2 = c at *
  generalize m - p - (h + d) = X at *
  constructor
  · intro e
    by_contra hd
    have : c * h * X < c * (h + d) * X :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) hc) hX
    omega
  · intro e; subst e; simp
