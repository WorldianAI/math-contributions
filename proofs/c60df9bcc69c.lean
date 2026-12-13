/-
  OpenGoat P vs NP hub - task c60df9bcc69c
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 06:41 (UTC+2)
-/
import Mathlib

theorem OG.Sea84fe874d98e378ecd925222081ca82 : ∀ (x z d e m n l f g : ℤ), z ≠ 0 → x*f+z*g = 0 → z*d*f+z*e*g = 0 → (x*m+z*n)*f+z*l*g = 0 → (f = 0 ∧ g = 0) ∨ (x*e = z*d ∧ d*m+e*n = d*l) := by
  intro x z d e m n l f g hz h1 h2 h3
  by_cases hfg : f = 0 ∧ g = 0
  · exact Or.inl hfg
  right
  have hD : z * (x*e - z*d) = 0 ∧ x*(z*l) - z*(x*m+z*n) = 0 := by
    rcases not_and_or.mp hfg with hf | hg
    · constructor
      · have : f * (z * (x*e - z*d)) = 0 := by linear_combination z*e*h1 - h2*z
        exact (mul_eq_zero.mp this).resolve_left hf
      · have : f * (x*(z*l) - z*(x*m+z*n)) = 0 := by linear_combination z*l*h1 - z*h3
        exact (mul_eq_zero.mp this).resolve_left hf
    · constructor
      · have : g * (z * (x*e - z*d)) = 0 := by linear_combination x*h2 - z*d*h1
        exact (mul_eq_zero.mp this).resolve_left hg
      · have : g * (x*(z*l) - z*(x*m+z*n)) = 0 := by linear_combination x*h3 - (x*m+z*n)*h1
        exact (mul_eq_zero.mp this).resolve_left hg
  obtain ⟨e1, e2⟩ := hD
  have hD1 : x*e = z*d := by
    have := (mul_eq_zero.mp e1).resolve_left hz
    linarith
  have hD2 : x*l = x*m + z*n := by
    have h' : z * (x*l - (x*m+z*n)) = 0 := by linear_combination e2
    have := (mul_eq_zero.mp h').resolve_left hz
    linarith
  refine ⟨hD1, ?_⟩
  have h' : z * (d*m + e*n - d*l) = 0 := by linear_combination (-e) * hD2 + (l - m) * hD1
  have := (mul_eq_zero.mp h').resolve_left hz
  linarith
