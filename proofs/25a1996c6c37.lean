/-
  OpenGoat P vs NP hub - task 25a1996c6c37
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 19:21 (UTC+2)
-/
import Mathlib

theorem OG.S53109a5a349b7790a252a992284ddf2b : ∀ x y t s : ℚ, x*y=1/2 → (x+t*(x-1))*(y+s*(y-1))=1/4 → (1-2*t)*s=0 → (1-2*(t+t*t))*(s+s*s)=0 → (x+(t+t*t)*(x-1))*(y+(s+s*s)*(y-1))=1/8 → x=1/2 ∧ y=1 := by
  intro x y t s h1 h2 h3 h4 h5
  rcases mul_eq_zero.mp h3 with h | h
  · have ht : t = 1/2 := by linarith
    subst ht
    have hss : s + s*s = 0 := by linear_combination (-2:ℚ)*h4
    have hy : y = 1 := by linear_combination (-4/3:ℚ)*(h5 - (7*x/4-3/4)*(y-1)*hss - (7/4:ℚ)*h1)
    subst hy
    exact ⟨by linear_combination h1, rfl⟩
  · subst h
    have ht : t = 1/2 := by linear_combination (-4:ℚ)*(h5 - h2 - t*h2 + t*h1)
    subst ht
    have hy : y = 1 := by linear_combination (-2:ℚ)*(h2 - h1) + h1
    subst hy
    exact ⟨by linear_combination h1, rfl⟩
