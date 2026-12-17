/-
  OpenGoat P vs NP hub - task c026c60230c2
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:59 (UTC+2)
-/
import Mathlib

theorem OG.S7f605f28d8d06b1791631c617a81502f : ∀ (m d : ℕ), 0 < m → ∀ (P : Fin m → Fin d → ℚ) (c : Fin d → ℚ), let μ : Fin d → ℚ := fun j => (∑ i : Fin m, P i j) * ((m : ℚ) ^ (-1 : ℤ)); (∑ i : Fin m, ∑ j : Fin d, (P i j - c j)^2) = (∑ i : Fin m, ∑ j : Fin d, (P i j - μ j)^2) + (m : ℚ) * ∑ j : Fin d, (μ j - c j)^2 := by
  intro m d hm P c μ
  have hm' : (m:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∀ j, ∑ i, (P i j - μ j) = 0 := by
    intro j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [μ]; rw [zpow_neg_one]; field_simp; ring
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => (P i j - μ j)^2), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have e : ∀ i, (P i j - c j)^2 = (P i j - μ j)^2 + 2*(μ j - c j)*(P i j - μ j) + (μ j - c j)^2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hsum j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
