/-
  OpenGoat P vs NP hub - task a2deaabcd2fb
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 14:32 (UTC+2)
-/
import Mathlib

theorem OG.Sb048c41b28c1035849dfc15dfaddbb9e : ∀ (V : Finset ℕ) (E : ℕ → ℕ → Bool), let D := fun i : ℕ => V.filter (fun j => i ≠ j ∧ E i j = false ∧ E j i = false); let P := fun i : ℕ => insert (i,true) ((D i).image (fun j => (j,false))); let A := fun i : ℕ => insert (i,false) (P i); ∀ i j : ℕ, (j,true) ∈ A i ↔ j = i := by
  intro V E D P A i j
  simp [A, P, D]
