/-
  OpenGoat P vs NP hub - task 4be92d0aa2d2
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 03:39 (UTC+2)
-/
import Mathlib

theorem OG.Scea0a71bee6e05b09b2c378c243a6e52 : ∀ x y z : ℚ, (2*x+1)*(x+3)=0 → 2*y+3=0 → 2*x*z=y-2*x → (z<0 ↔ x= -3 ∧ y= -3/2) := by
  intro x y z h1 h2 h3
  have hy : y = -3/2 := by linarith
  rcases mul_eq_zero.mp h1 with hx | hx
  · have hx' : x = -1/2 := by linarith
    subst hx'
    have hz : z = 1/2 := by linarith
    subst hz
    norm_num
  · have hx' : x = -3 := by linarith
    subst hx'
    have hz : z = -3/4 := by linarith
    subst hz
    norm_num [hy]
