/-
  OpenGoat P vs NP hub - task efc51709bd80
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 19:36 (UTC+2)
-/
import Mathlib

theorem OG.S1200976e4130eb158bf9bf0b8f876998 : ∀ (X Y H : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype H] [Nonempty H] (F : H → X → Y) (p : X → ℚ), (∀ x x', x ≠ x' → ((Finset.univ.filter (fun h => F h x = F h x')).card : ℚ) ≤ (Fintype.card H : ℚ) / Fintype.card Y) → (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → ∑ h, ∑ x, ∑ x', (if F h x = F h x' then p x * p x' else 0) ≤ (Fintype.card H : ℚ) * (∑ x, p x ^ 2 + 1 / Fintype.card Y) := by
  intro X Y H _ _ _ _ _ _ F p hF hp h1
  have hH : (0:ℚ) ≤ Fintype.card H := by positivity
  have hY : (0:ℚ) ≤ 1 / Fintype.card Y := by positivity
  have e1 : ∑ h, ∑ x, ∑ x', (if F h x = F h x' then p x * p x' else 0) = ∑ x, ∑ x', p x * p x' * ((Finset.univ.filter (fun h => F h x = F h x')).card : ℚ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x' _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
  have e2 : ∀ x x', p x * p x' * ((Finset.univ.filter (fun h => F h x = F h x')).card : ℚ) ≤ (Fintype.card H : ℚ) * ((if x = x' then p x * p x' else 0) + p x * p x' * (1 / Fintype.card Y)) := by
    intro x x'
    have hpp : 0 ≤ p x * p x' := mul_nonneg (hp x) (hp x')
    by_cases hxx : x = x'
    · subst hxx
      have hc : ((Finset.univ.filter (fun h => F h x = F h x)).card : ℚ) = Fintype.card H := by simp
      rw [hc, if_pos rfl]; nlinarith [mul_nonneg hpp hY, mul_nonneg hH (mul_nonneg hpp hY)]
    · rw [if_neg hxx]
      have hb := hF x x' hxx
      calc p x * p x' * ((Finset.univ.filter (fun h => F h x = F h x')).card : ℚ) ≤ p x * p x' * ((Fintype.card H : ℚ) / Fintype.card Y) := mul_le_mul_of_nonneg_left hb hpp
        _ = _ := by ring
  have s1 : ∑ x, ∑ x', (if x = x' then p x * p x' else 0) = ∑ x, p x ^ 2 := by
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_ite_eq]; simp [sq]
  have s2 : ∑ x, ∑ x', p x * p x' * (1 / (Fintype.card Y : ℚ)) = 1 / Fintype.card Y := by
    have : ∑ x, ∑ x', p x * p x' * (1 / (Fintype.card Y : ℚ)) = (∑ x, p x) * (∑ x', p x') * (1 / (Fintype.card Y : ℚ)) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
    rw [this, h1]; ring
  rw [e1]
  calc _ ≤ ∑ x, ∑ x', (Fintype.card H : ℚ) * ((if x = x' then p x * p x' else 0) + p x * p x' * (1 / Fintype.card Y)) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun x' _ => e2 x x'))
    _ = (Fintype.card H : ℚ) * (∑ x, ∑ x', (if x = x' then p x * p x' else 0) + ∑ x, ∑ x', p x * p x' * (1 / (Fintype.card Y : ℚ))) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [s1, s2]
