/-
  OpenGoat P vs NP hub - task 5868a35199e2
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 21:17 (UTC+2)
-/
import Mathlib

theorem OG.Sfdbe7cce4bc45bb05fdc76d08badcb34 : let I := Fin 3
let M := Matrix I I ℤ
∀ (P A H : M) (c a p : I), a ≠ c → p ≠ c → A a p ≠ 0 →
(∀ i j, j ≠ c → A i j * A a p = A i p * A a j) →
H c a = 0 → (P * A * H) a a ≠ 0 → (A * H) a a ≠ 0 := by
  dsimp only
  intro P A H c a p hac hpc hap hrk hH hP h0
  apply hP
  have hcol : ∀ i, (A * H) i a = 0 := by
    intro i
    have e : A a p * (A * H) i a = A i p * (A * H) a a := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = c
      · subst hj; rw [hH]; ring
      · linear_combination H j a * hrk i j hj
    rw [h0, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hap
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [hcol]
