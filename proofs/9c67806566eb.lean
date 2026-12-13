/-
  OpenGoat P vs NP hub - task 9c67806566eb
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 05:20 (UTC+2)
-/
import Mathlib

theorem OG.S770dec5b4c63e30c88e9ec2684bd8fed : ∀ (x : List Bool) (s0 s1 s2 y : Bool), x.length = 8 → y = x.getD (2 + ((if s0 then 1 else 0) + (if s1 then 2 else 0) + (if s2 then 4 else 0))) false → (s0 = true ∨ s1 = true ∨ s2 = false ∨ x.getD 6 false = true ∨ y = false) := by
  intro x s0 s1 s2 y hx hy
  subst hy
  cases s0 <;> cases s1 <;> cases s2 <;> simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none, hx]
