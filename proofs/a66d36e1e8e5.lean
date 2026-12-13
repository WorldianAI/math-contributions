/-
  OpenGoat P vs NP hub - task a66d36e1e8e5
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 09:31 (UTC+2)
-/
import Mathlib

theorem OG.S021fc433d5331fcda5aab7beaefc5598 : ∀ m p q x : ℚ, q = 2*m+p → x = 2*m+1 → x-1+p = q ∧ (x+p)*(x+p) = (q+1)^2 ∧ (x-1+p)*(x+p)*(x+p) = q*(q+1)^2 := by
  intro m p q x hq hx
  subst hq hx
  refine ⟨by ring, by ring, by ring⟩
