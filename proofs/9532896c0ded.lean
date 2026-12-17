/-
  OpenGoat P vs NP hub - task 9532896c0ded
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:46 (UTC+2)
-/
import Mathlib

theorem OG.S363d18252660b0f8a766ba44032f81e6 : ∀ (a b u v w p q r i j x y : ℤ), a ≠ 0 → a*u+b*p ≠ 0 → i ≠ 0 → a*i+b*j = 0 → (a*u+b*p)*i+(a*v+b*q)*j = 0 → a*w+b*r = 0 → x*b = 0 → y*(a*v+b*q) = 0 → a*(a*v+b*q) = b*(a*u+b*p) ∧ x = 0 ∧ y = 0 ∧ (r = 0 → w = 0) := by
  intro a b u v w p q r i j x y ha hS hi h1 h2 h3 h4 h5
  have hj : j ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ha hi (by linarith)
  have hb : b ≠ 0 := by
    rintro rfl
    exact mul_ne_zero ha hi (by linarith)
  have key : j*(a*(a*v+b*q) - b*(a*u+b*p)) = 0 := by linear_combination a*h2 - (a*u+b*p)*h1
  have k2 : a*(a*v+b*q) = b*(a*u+b*p) := by
    have := (mul_eq_zero.mp key).resolve_left hj; linarith
  have hT : a*v+b*q ≠ 0 := by
    intro hT; rw [hT, mul_zero] at k2
    exact mul_ne_zero hb hS k2.symm
  refine ⟨k2, (mul_eq_zero.mp h4).resolve_right hb, (mul_eq_zero.mp h5).resolve_right hT, fun hr => ?_⟩
  subst hr
  have : a*w = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left ha
