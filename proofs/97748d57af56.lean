/-
  OpenGoat P vs NP hub - task 97748d57af56
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 03:35 (UTC+2)
-/
import Mathlib

theorem OG.S82844935c63954f7c300d3815b2109b9 : ∀ x y z s : ℚ, x≠0 → x=2*(1+x)*s → y=2*(1+y)*s → 2*x*z=y-2*x → z= -1/2 := by
  intro x y z s hx h1 h2 h3
  have e : (x - y)*(1-2*s) = 0 := by linear_combination h1 - h2
  have hs : 1 - 2*s ≠ 0 := by
    intro hs
    have : s = 1/2 := by linarith
    subst this
    linarith
  have hxy : x = y := by
    rcases mul_eq_zero.mp e with h | h
    · linarith
    · exact absurd h hs
  subst hxy
  have : x*(2*z+1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hx
  · linarith
