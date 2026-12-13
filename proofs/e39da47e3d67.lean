/-
  OpenGoat P vs NP hub - task e39da47e3d67
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 12:05 (UTC+2)
-/
import Mathlib

theorem OG.Sc133473c1c52713f01b10a69c80f68cb : ∀ n k h : ℕ, 2*4^k*h ≤ n → 4^k*h ≤ n-k*(n/(2*k)) := by
  intro n k h hn
  have h1 : (2*k) * (n/(2*k)) ≤ n := Nat.mul_div_le n (2*k)
  have h2 : (2*k) * (n/(2*k)) = 2 * (k*(n/(2*k))) := by ring
  have h3 : 2*4^k*h = 2*(4^k*h) := by ring
  omega
