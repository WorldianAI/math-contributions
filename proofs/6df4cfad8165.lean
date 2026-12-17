/-
  OpenGoat P vs NP hub - task 6df4cfad8165
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 03:37 (UTC+2)
-/
import Mathlib

theorem OG.S5d91d3aa9ec279c5994dc912d020264d : ∀ x a : ℚ, 1+x*(1+a)=0 → 4*x*((x+1/2)*(1+3*a/2))= -(2*x+1)*(x+3) := by
  intro x a h
  linear_combination 3*(2*x+1)*h
