/-
  OpenGoat P vs NP hub - task 7ba596b7fc06
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 03:26 (UTC+2)
-/
import Mathlib

theorem OG.S7000df9b4e57ed6248e7b202869a8ac5 : ∀ (u v h b q p i j a f : ℚ), v ≠ 0 → b ≠ 0 → u*b+v*q=0 → u*h*b+v*j=0 → u*q+v*(p*a+q*f)=0 → u*h*q+v*(i*a+j*f)=0 → a ≠ 0 → i=h*p ∧ j=h*q := by
  intro u v h b q p i j a f hv hb h1 h2 h3 h4 ha
  have hj : v*(j-h*q) = 0 := by linear_combination h2 - h*h1
  have hj0 : j - h*q = 0 := by
    rcases mul_eq_zero.mp hj with e | e
    · exact absurd e hv
    · exact e
  have hi : (v*a)*(i-h*p) = 0 := by linear_combination h4 - h*h3 - v*f*hj0
  have hi0 : i - h*p = 0 := by
    rcases mul_eq_zero.mp hi with e | e
    · exact absurd e (mul_ne_zero hv ha)
    · exact e
  constructor <;> linarith
