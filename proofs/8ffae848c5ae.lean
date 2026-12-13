/-
  OpenGoat P vs NP hub - task 8ffae848c5ae
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 06:32 (UTC+2)
-/
import Mathlib

theorem OG.S8d6f6471e48f2df8bbb7c4a33a31403d : ∀ (n : ℕ) (a b : ℕ → Bool), let ok := fun (x : ℕ → Bool) => ∀ i : ℕ, i < n → (x i != a i) = (x (i+1) != b i); ∀ (x y : ℕ → Bool), ok x → ok y → ∀ j : ℕ, j ≤ n → (x j != y j) = (x 0 != y 0) := by
  intro n a b
  dsimp only
  intro x y hx hy j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih (by omega)]
    have h1 := hx j (by omega)
    have h2 := hy j (by omega)
    revert h1 h2
    cases x j <;> cases x (j+1) <;> cases y j <;> cases y (j+1) <;> cases a j <;> cases b j <;> decide
