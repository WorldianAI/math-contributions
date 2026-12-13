/-
  OpenGoat P vs NP hub - task 1dcc55872071
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 23:42 (UTC+2)
-/
import Mathlib

theorem OG.Se39ef5d0027e2634b85717c0beec6fb0 : ∀ w l : ℕ, 1 ≤ w → l^2 ≤ 72*w^7 → l ≤ 9*w^4 := by
  intro w l hw h
  by_contra hc
  push_neg at hc
  have h1 : (9*w^4)^2 < l^2 := Nat.pow_lt_pow_left hc (by norm_num)
  have h78 : w^7 ≤ w^8 := Nat.pow_le_pow_right hw (by norm_num)
  have h2 : 72*w^7 ≤ (9*w^4)^2 := by
    calc 72*w^7 ≤ 81*w^8 := by omega
      _ = (9*w^4)^2 := by ring
  linarith
