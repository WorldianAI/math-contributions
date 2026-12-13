/-
  OpenGoat P vs NP hub - task 70bfed7be423
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 19:16 (UTC+2)
-/
import Mathlib

theorem OG.Seb97bbfc208cc7b3307cf6e436fc8951 : ∀ (I : Type) [Fintype I] [DecidableEq I] (x y : I → Bool) (d : ℕ) (g : (I → Bool) → ℝ) (S : Finset (Finset I)) (a : Finset I → ℝ), (∀ z, g z = ∑ s ∈ S, a s * ∏ i ∈ s, if z i then (1 : ℝ) else 0) → (∀ s ∈ S, s.card ≤ d) → d < (Finset.univ.filter fun i => x i ≠ y i).card → (∑ z : I → Bool, (∏ i, if x i && z i then (-1 : ℝ) else 1) * g z * (∏ i, if z i && y i then (-1 : ℝ) else 1)) = 0 := by
  intro I _ _ x y d g S a hg hS hd
  have key : ∀ s ∈ S, ∑ z : I → Bool, (∏ i, if x i && z i then (-1:ℝ) else 1) * (a s * ∏ i ∈ s, if z i then (1:ℝ) else 0) * (∏ i, if z i && y i then (-1:ℝ) else 1) = 0 := by
    intro s hs
    obtain ⟨i, hi, his⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (hS s hs) hd)
    have hxy : x i ≠ y i := (Finset.mem_filter.mp hi).2
    let F : I → Bool → ℝ := fun j b => (if x j && b then (-1:ℝ) else 1) * (if j ∈ s then (if b then (1:ℝ) else 0) else 1) * (if b && y j then (-1:ℝ) else 1)
    have hz : ∀ z : I → Bool, (∏ j, if x j && z j then (-1:ℝ) else 1) * (a s * ∏ j ∈ s, if z j then (1:ℝ) else 0) * (∏ j, if z j && y j then (-1:ℝ) else 1) = a s * ∏ j, F j (z j) := by
      intro z
      simp only [F, Finset.prod_mul_distrib]
      rw [← Fintype.prod_extend_by_one s]
      ring
    rw [Finset.sum_congr rfl (fun z _ => hz z), ← Finset.mul_sum, ← Fintype.prod_sum]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [F, his, if_false, Fintype.sum_bool]
    cases hx : x i <;> cases hy : y i <;> simp_all
  have hrow : ∀ z : I → Bool, (∏ i, if x i && z i then (-1 : ℝ) else 1) * g z * (∏ i, if z i && y i then (-1 : ℝ) else 1) = ∑ s ∈ S, (∏ i, if x i && z i then (-1:ℝ) else 1) * (a s * ∏ i ∈ s, if z i then (1:ℝ) else 0) * (∏ i, if z i && y i then (-1:ℝ) else 1) := by
    intro z; rw [hg z, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun z _ => hrow z), Finset.sum_comm]
  exact Finset.sum_eq_zero key
