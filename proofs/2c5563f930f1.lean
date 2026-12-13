/-
  OpenGoat P vs NP hub - task 2c5563f930f1
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 05:15 (UTC+2)
-/
import Mathlib

theorem OG.S288722e8007bbe9311e204ebcf41ac61 : ∀ (x : List Bool) (s0 s1 s2 y : Bool), x.length = 8 → y = x.getD (7 + ((if s0 then 1 else 0) + (if s1 then 2 else 0) + (if s2 then 4 else 0))) false → (s0 = true ∨ s1 = true ∨ s2 = false ∨ y = false) := by
  intro x s0 s1 s2 y hx hy
  subst hy
  cases s0 <;> cases s1 <;> cases s2 <;> simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none, hx]
