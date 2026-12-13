/-
  OpenGoat P vs NP hub - task 43a64be82987
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 07:06 (UTC+2)
-/
import Mathlib

theorem OG.S37a138117be965e15ce71d90276f749f : ∀ a r v s b g : ℤ, a*v = -1 → (a+r)*(v+s) = 0 → b ≠ 0 → g ≠ 0 → (r*b ≠ 0 ∨ g*s ≠ 0) ∧ (s=0 → r*b ≠ 0) ∧ (r=0 → g*s ≠ 0) := by
  intro a r v s b g h1 h2 hb hg
  have ha : a ≠ 0 := by rintro rfl; simp at h1
  have hv : v ≠ 0 := by rintro rfl; simp at h1
  have hs : s = 0 → r*b ≠ 0 := by
    intro hs0
    rw [hs0, add_zero] at h2
    have h3 : a + r = 0 := (mul_eq_zero.mp h2).resolve_right hv
    have hr : r ≠ 0 := by intro hr; rw [hr, add_zero] at h3; exact ha h3
    exact mul_ne_zero hr hb
  have hr : r = 0 → g*s ≠ 0 := by
    intro hr0
    rw [hr0, add_zero] at h2
    have h3 : v + s = 0 := (mul_eq_zero.mp h2).resolve_left ha
    have hs' : s ≠ 0 := by intro hs'; rw [hs', add_zero] at h3; exact hv h3
    exact mul_ne_zero hg hs'
  refine ⟨?_, hs, hr⟩
  by_cases hr0 : r = 0
  · exact Or.inr (hr hr0)
  · exact Or.inl (mul_ne_zero hr0 hb)
