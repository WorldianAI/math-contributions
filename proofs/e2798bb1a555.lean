/-
  OpenGoat P vs NP hub - task e2798bb1a555
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 16:01 (UTC+2)
-/
import Mathlib

theorem OG.S3dc6f88b77b52b2c03e7afeec81816bb : ∀ (b x y z t g p q r : ℤ), x ≠ 0 → b*y+x*z=0 → x*q=y*p → x*(r-t)=p*(z-g) → b*q+x*r=0 → g*p=t*x ∧ g*q=t*y ∧ g*r=t*z := by
  intro b x y z t g p q r hx h1 h2 h3 h4
  have e0 : x * (p*z - x*r) = 0 := by linear_combination p*h1 - x*h4 + b*h2
  have hz : p*z = x*r := by
    have := (mul_eq_zero.mp e0).resolve_left hx
    linarith
  have g1 : g*p = t*x := by linear_combination h3 + hz
  have e2 : x * (g*q - t*y) = 0 := by linear_combination g*h2 + y*g1
  have g2 : g*q = t*y := by
    have := (mul_eq_zero.mp e2).resolve_left hx
    linarith
  have e3 : x * (g*r - t*z) = 0 := by linear_combination g*h4 - t*h1 - b*g2
  have g3 : g*r = t*z := by
    have := (mul_eq_zero.mp e3).resolve_left hx
    linarith
  exact ⟨g1, g2, g3⟩
