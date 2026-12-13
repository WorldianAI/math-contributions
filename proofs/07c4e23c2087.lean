/-
  OpenGoat P vs NP hub - task 07c4e23c2087
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 07:25 (UTC+2)
-/
import Mathlib

theorem OG.S2992c450eacacd614e044d49dae9fd46 : let I := Fin 3 × Fin 3; ∀ (A B : Matrix (Fin 3) (Fin 3) ℤ) (T : Matrix I I ℤ), (∀ i j, T i j = A i.1 j.1 * B i.2 j.2) → ∀ (n : ℕ) (i j : I), (T^n) i j = (A^n) i.1 j.1 * (B^n) i.2 j.2 := by
  dsimp only
  intro A B T hT n i j
  have hK : T = Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A B := by
    ext i j
    rw [hT]
    rfl
  have hp : (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A B) ^ n = Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (A ^ n) (B ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, pow_zero, Matrix.one_kronecker_one]
    | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]
  rw [hK, hp]
  rfl
