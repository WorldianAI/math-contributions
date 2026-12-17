/-
  OpenGoat P vs NP hub - task 5d84f3ac530d
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 00:07 (UTC+2)
-/
import Mathlib

theorem OG.S28cdc51af2cc50d3b88b90ed5ac8f61e : ∀ d p q h : ℚ, d * (1+p) = 0 → 1+d-(1+q) = 0 → d*(1+p)-(1+h+q*(1+p)) = 0 → h = -1 := by
  intro d p q h h1 h2 h3
  linear_combination -h3 + (1+p)*h2
