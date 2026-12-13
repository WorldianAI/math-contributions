/-
  OpenGoat P vs NP hub - task 9af4012d6a9c
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:22 (UTC+2)
-/
import Mathlib

theorem OG.Sfac18f4f233b1de37830c8987e79eb17 : ∀ (n : ℕ) (w : Fin n → Fin n → ℤ) , let T := (fun (x : Fin n → ℤ) (i : Fin n) => ∑ j : Fin n, if j < i then w j i * x j else 0); ∀ (s : Fin n → ℤ), ∃ x : Fin n → ℤ, ∀ i, x i = s i + T x i := by
  intro n w T s
  let F : (i : Fin n) → ((j : Fin n) → j < i → ℤ) → ℤ := fun i rec => s i + ∑ j : Fin n, if h : j < i then w j i * rec j h else 0
  refine ⟨WellFounded.fix wellFounded_lt F, fun i => ?_⟩
  rw [WellFounded.fix_eq]
  simp only [F, T]
  congr 1
