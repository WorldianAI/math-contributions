/-
  OpenGoat P vs NP hub - task 8eb3828b4762
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 03:32 (UTC+2)
-/
import Mathlib

theorem OG.S6610ca2985a15ef5854873fb2bcfdb06 : ∀ (r x y u v w g p n q k s t : ℚ), r ≠ 0 → x ≠ 0 → y ≠ 0 → w ≠ 0 → n ≠ 0 → (x*r)*u=0 → (y*r)*(u*g+v*p+w*q)=0 → s*v=0 → t*(v*n)=0 → q=0 ∨ (v ≠ 0 ∧ v*n ≠ 0 ∧ s=0 ∧ t=0) := by
  intro r x y u v w g p n q k s t hr hx hy hw hn h1 h2 h3 h4
  have hu : u = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (mul_ne_zero hx hr)
    · exact h
  have h5 : u*g+v*p+w*q = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (mul_ne_zero hy hr)
    · exact h
  by_cases hv : v = 0
  · left
    rw [hu, hv] at h5
    have : w*q = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hw
    · exact h
  · right
    have hvn : v*n ≠ 0 := mul_ne_zero hv hn
    refine ⟨hv, hvn, ?_, ?_⟩
    · rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h hv
    · rcases mul_eq_zero.mp h4 with h | h
      · exact h
      · exact absurd h hvn
