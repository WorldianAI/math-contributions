/-
  OpenGoat P vs NP hub - task b88737b63800
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-20 07:10 (UTC+2)
-/
import Mathlib

theorem OG.S698b6a34d4af3b21f34c2f1234fa4c42 : ∃ c : Bool × ZMod 14 → Fin 2, ∀ x : ZMod 14, c (false, x) ≠ c (false, x + 1) ∧ c (true, x) ≠ c (true, x + 3) ∧ c (false, x) ≠ c (true, x) := by
  refine ⟨fun p => if p.1 then ![1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] p.2 else ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] p.2, ?_⟩
  decide
