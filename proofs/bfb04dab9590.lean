/-
  OpenGoat P vs NP hub - task bfb04dab9590
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:48 (UTC+2)
-/
import Mathlib

theorem OG.S1e333f9337060eba7576253e86f907a3 : ∀ (a b x y z i j u v w l m t r n p : ℤ), b ≠ 0 → y ≠ 0 → i ≠ 0 → j ≠ 0 → u*l-v*w ≠ 0 → r ≠ 0 → n ≠ 0 → p ≠ 0 → (x*u+y*v+z*m)*(a*i)=0 → (x*w+y*l+z*t)*(a*j)=0 → z*r*(p*b-n*a)=0 → (a=0 ∧ z=0) ∨ (a ≠ 0 ∧ z ≠ 0 ∧ p*b=n*a) := by
  intro a b x y z i j u v w l m t r n p hb hy hi hj hd hr hn hp h1 h2 h3
  by_cases ha : a = 0
  · left
    refine ⟨ha, ?_⟩
    subst ha
    have : z*(r*(p*b)) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hr (mul_ne_zero hp hb))
  · right
    have e1 : x*u+y*v+z*m = 0 := (mul_eq_zero.mp h1).resolve_right (mul_ne_zero ha hi)
    have e2 : x*w+y*l+z*t = 0 := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero ha hj)
    have hz : z ≠ 0 := by
      intro hz; subst hz
      have : (u*l-v*w)*y = 0 := by linear_combination u*e2 - w*e1
      exact hy ((mul_eq_zero.mp this).resolve_left hd)
    refine ⟨ha, hz, ?_⟩
    have : p*b-n*a = 0 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hz hr)
    linarith
