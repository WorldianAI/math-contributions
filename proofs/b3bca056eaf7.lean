/-
  OpenGoat P vs NP hub - task b3bca056eaf7
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 12:09 (UTC+2)
-/
import Mathlib

theorem OG.Sac838c54ac2135e341ebd02f14166b96 : ∀ (fb fg : ℤ), fb ≠ 0 → fg ≠ 0 → ∀ r s u v x y z w : ℤ, x = r + u * fb → y = u * fg → z = v * fb → w = s + v * fg → (x-r)*(w-s) = y*z := by
  intro fb fg _ _ r s u v x y z w hx hy hz hw
  subst hx hy hz hw
  ring
