/-
  OpenGoat P vs NP hub - task 2cb11b24b0f8
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 23:50 (UTC+2)
-/
import Mathlib

theorem OG.Sdfb03385733db9bb6b31ee40b87a917d : ∀ c0 : Fin 3, (Finset.univ.filter (fun f : Fin 3 → Fin 3 => f 0 = c0 ∧ f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 0)).card = 2 := by
  decide
