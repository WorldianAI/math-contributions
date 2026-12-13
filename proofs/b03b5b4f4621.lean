/-
  OpenGoat P vs NP hub - task b03b5b4f4621
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:21 (UTC+2)
-/
import Mathlib

theorem OG.Sc6a90028d1afd148d081d8a9018f80b1 : ∀ R T U : ℕ, U ≤ 8*R → (U*T)^16 ≤ 2^64*(2*(R*T)^16) := by
  intro R T U h
  calc (U*T)^16 ≤ (8*R*T)^16 := Nat.pow_le_pow_left (Nat.mul_le_mul_right T h) 16
    _ = 2^48 * (R*T)^16 := by ring
    _ ≤ 2^64*(2*(R*T)^16) := by nlinarith [Nat.zero_le ((R*T)^16)]
