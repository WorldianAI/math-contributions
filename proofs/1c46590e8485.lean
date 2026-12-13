/-
  OpenGoat P vs NP hub - task 1c46590e8485
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 20:51 (UTC+2)
-/
import Mathlib

theorem OG.Sca77526c50d42ae9a69c9aafcffdacba : ∀ (m : ℕ) (S : Finset (Fin m → (Bool × Bool))), (∀ x ∈ S, 8 * (Finset.univ.filter fun i => x i = (true, false)).card ≤ m) → S.card * 2^(m - m/8) ≤ 7^m := by
  intro m S hS
  let f : Bool × Bool → ℕ := fun y => if y = (true, false) then 1 else 2
  have key : ∀ x ∈ S, 2^(m - m/8) ≤ ∏ i, f (x i) := by
    intro x hx
    have h := hS x hx
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (p := fun i => x i = (true, false))
    have hp : ∏ i, f (x i) = 2 ^ (Finset.univ.filter (fun i => ¬ x i = (true, false))).card := by
      simp only [f, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rw [hp]
    apply Nat.pow_le_pow_right (by norm_num)
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    omega
  calc S.card * 2^(m - m/8) = ∑ x ∈ S, 2^(m - m/8) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, ∏ i, f ((x : Fin m → Bool × Bool) i) := Finset.sum_le_sum key
    _ ≤ ∑ x : Fin m → Bool × Bool, ∏ i, f (x i) := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    _ = ∏ i : Fin m, ∑ y, f y := (Fintype.prod_sum (fun (_ : Fin m) y => f y)).symm
    _ = 7^m := by
      have : ∑ y : Bool × Bool, f y = 7 := by simp [f, Fintype.sum_prod_type]
      rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
