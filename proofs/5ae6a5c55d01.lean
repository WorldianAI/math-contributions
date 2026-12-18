/-
  OpenGoat P vs NP hub - task 5ae6a5c55d01
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 05:54 (UTC+2)
-/
import Mathlib

theorem OG.Sd6fe34a0627513ab2b2ea22fee26f1da : ∃ c : ℕ → Fin 2, ∀ a d : ℕ, 1 ≤ d → (a + 2 * d ≤ 20 → ¬ (c a = 0 ∧ c (a + d) = 0 ∧ c (a + 2 * d) = 0)) ∧ (a + 4 * d ≤ 20 → ¬ (c a = 1 ∧ c (a + d) = 1 ∧ c (a + 2 * d) = 1 ∧ c (a + 3 * d) = 1 ∧ c (a + 4 * d) = 1)) := by
  refine ⟨fun a => if a = 2 ∨ a = 4 ∨ a = 9 ∨ a = 10 ∨ a = 12 ∨ a = 17 ∨ a = 19 then 0 else 1, ?_⟩
  intro a d hd
  constructor
  · intro h
    have ha : a ≤ 18 := by omega
    have hd' : d ≤ 10 := by omega
    interval_cases a <;> interval_cases d <;> first | omega | decide
  · intro h
    have ha : a ≤ 16 := by omega
    have hd' : d ≤ 5 := by omega
    interval_cases a <;> interval_cases d <;> first | omega | decide
