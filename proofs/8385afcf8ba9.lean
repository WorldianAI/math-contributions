/-
  OpenGoat P vs NP hub - task 8385afcf8ba9
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 07:05 (UTC+2)
-/
import Mathlib

theorem OG.S789ea96099722301aff21130afdb1802 : ∀ (d M P Q E U V : ℤ), P + Q = 2 * M → 2 * E = U + V + 4 * Q → U ≤ 4 * d * P → V ≤ 4 * (d - 1) * Q → E ≤ 4 * d * M := by
  intro d M P Q E U V h1 h2 h3 h4
  have h : d*P + d*Q = 2*(d*M) := by rw [← mul_add, h1]; ring
  linarith
