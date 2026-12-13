/-
  OpenGoat P vs NP hub - task 27425f21fb72
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 10:23 (UTC+2)
-/
import Mathlib

theorem OG.S5c7b2664c6f51906807c89364bde6eb3 : ∀ a b c d e f g h x y : Int, (a+b*x)*(c+d*y)+(e+f*x)*(g+h*y) = (a*c+e*g)+(b*c+f*g)*x+(a*d+e*h)*y+(b*d+f*h)*x*y := by
  intro a b c d e f g h x y
  ring
