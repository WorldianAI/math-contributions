/-
  OpenGoat P vs NP hub - task 34f9e0830f7f
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 17:56 (UTC+2)
-/
import Mathlib

theorem OG.S8a997619c0b8b1d70d12d432e1e233d5 : ∀ (q m r d b a : ℕ), 1 ≤ m → 1 ≤ r → b ≤ m * q ^ (m - 1) → a ≤ b * q ^ r + q ^ m * (r * (d + 1) * q ^ (r - 1)) → a ≤ (m + r * (d + 1)) * q ^ (m + r - 1) := by
  intro q m r d b a hm hr hb ha
  have e1 : q^(m-1) * q^r = q^(m+r-1) := by rw [← pow_add]; congr 1; omega
  have e2 : q^m * q^(r-1) = q^(m+r-1) := by rw [← pow_add]; congr 1; omega
  calc a ≤ b * q^r + q^m * (r*(d+1)*q^(r-1)) := ha
    _ ≤ m*q^(m-1)*q^r + q^m*(r*(d+1)*q^(r-1)) := by gcongr
    _ = m*(q^(m-1)*q^r) + r*(d+1)*(q^m*q^(r-1)) := by ring
    _ = (m + r*(d+1)) * q^(m+r-1) := by rw [e1, e2]; ring
