/-
  OpenGoat P vs NP hub - task 7075f05034f9
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 15:27 (UTC+2)
-/
import Mathlib

theorem OG.S67bd886147876253e2afa42223840b28 : ¬ ∃ f : Fin 5 → Fin 5, Function.Injective f ∧ ∀ i j : Fin 5, ((((f i).1 = 0 ∧ (f j).1 = 1) ∨ ((f i).1 = 1 ∧ (f j).1 = 0) ∨ ((f i).1 = 0 ∧ (f j).1 = 2) ∨ ((f i).1 = 2 ∧ (f j).1 = 0) ∨ ((f i).1 = 1 ∧ (f j).1 = 2) ∨ ((f i).1 = 2 ∧ (f j).1 = 1) ∨ ((f i).1 = 0 ∧ (f j).1 = 3) ∨ ((f i).1 = 3 ∧ (f j).1 = 0) ∨ ((f i).1 = 1 ∧ (f j).1 = 4) ∨ ((f i).1 = 4 ∧ (f j).1 = 1)) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) := by
  rintro ⟨f, finj, hf⟩
  have key : ∀ x0 x1 x2 x3 x4 : Fin 5, ¬ (
      (∀ p q : Fin 5, p ≠ q → ![x0, x1, x2, x3, x4] p ≠ ![x0, x1, x2, x3, x4] q) ∧
      (∀ i j : Fin 5, ((((![x0, x1, x2, x3, x4] i).1 = 0 ∧ (![x0, x1, x2, x3, x4] j).1 = 1) ∨ ((![x0, x1, x2, x3, x4] i).1 = 1 ∧ (![x0, x1, x2, x3, x4] j).1 = 0) ∨ ((![x0, x1, x2, x3, x4] i).1 = 0 ∧ (![x0, x1, x2, x3, x4] j).1 = 2) ∨ ((![x0, x1, x2, x3, x4] i).1 = 2 ∧ (![x0, x1, x2, x3, x4] j).1 = 0) ∨ ((![x0, x1, x2, x3, x4] i).1 = 1 ∧ (![x0, x1, x2, x3, x4] j).1 = 2) ∨ ((![x0, x1, x2, x3, x4] i).1 = 2 ∧ (![x0, x1, x2, x3, x4] j).1 = 1) ∨ ((![x0, x1, x2, x3, x4] i).1 = 0 ∧ (![x0, x1, x2, x3, x4] j).1 = 3) ∨ ((![x0, x1, x2, x3, x4] i).1 = 3 ∧ (![x0, x1, x2, x3, x4] j).1 = 0) ∨ ((![x0, x1, x2, x3, x4] i).1 = 1 ∧ (![x0, x1, x2, x3, x4] j).1 = 4) ∨ ((![x0, x1, x2, x3, x4] i).1 = 4 ∧ (![x0, x1, x2, x3, x4] j).1 = 1)) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)))) := by decide
  have hfe : f = ![f 0, f 1, f 2, f 3, f 4] := by
    funext i; fin_cases i <;> rfl
  refine key (f 0) (f 1) (f 2) (f 3) (f 4) ⟨fun p q hpq => ?_, ?_⟩
  · rw [← hfe]; exact fun h => hpq (finj h)
  · rw [← hfe]; exact hf
