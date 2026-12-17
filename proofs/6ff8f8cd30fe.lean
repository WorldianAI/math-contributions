/-
  OpenGoat P vs NP hub - task 6ff8f8cd30fe
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:40 (UTC+2)
-/
import Mathlib

theorem OG.Sca85a2f089459ad10fe7389e28886271 : ∀ (j b v n x y u z r s t l m w : ℤ), b ≠ 0 → v ≠ 0 → n ≠ 0 → x*z-y*u ≠ 0 → t ≠ 0 → l+m+w ≠ 0 → (b*j)*(x*l+y*m) = 0 → (v*b*j)*(u*l+z*m) = 0 → (b*n*j)*(r*l+s*m+t*w) = 0 → j = 0 := by
  intro j b v n x y u z r s t l m w hb hv hn hd ht hs h1 h2 h3
  by_contra hj
  have e1 : x*l+y*m = 0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hb hj)
  have e2 : u*l+z*m = 0 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (mul_ne_zero hv hb) hj)
  have e3 : r*l+s*m+t*w = 0 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (mul_ne_zero hb hn) hj)
  have hl : (x*z-y*u)*l = 0 := by linear_combination z*e1 - y*e2
  have hm : (x*z-y*u)*m = 0 := by linear_combination x*e2 - u*e1
  have l0 := (mul_eq_zero.mp hl).resolve_left hd
  have m0 := (mul_eq_zero.mp hm).resolve_left hd
  rw [l0, m0] at e3
  have : t*w = 0 := by linarith
  have w0 := (mul_eq_zero.mp this).resolve_left ht
  exact hs (by rw [l0, m0, w0]; ring)
