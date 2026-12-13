/-
  OpenGoat P vs NP hub - task cc3616b23a64
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 11:43 (UTC+2)
-/
import Mathlib

theorem OG.Sb221743ad5e908497c749572db109307 : ∀ (x y d p q m n : ℤ), y ≠ 0 → d ≠ 0 → m+n=0 → x*m+y*n=0 → x*(0-(p*m+q*n))-y*d=0 → p*m+q*n ≠ 0 ∧ x=y := by
  intro x y d p q m n hy hd h1 h2 h3
  have hn : n = -m := by linarith
  subst hn
  have hne : p*m+q*(-m) ≠ 0 := by
    intro h
    rw [h] at h3
    have : y * d = 0 := by linarith
    rcases mul_eq_zero.mp this with h4 | h4
    · exact hy h4
    · exact hd h4
  refine ⟨hne, ?_⟩
  have hm : m ≠ 0 := by
    rintro rfl
    apply hne; ring
  have : m * (x - y) = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left hm
  linarith
