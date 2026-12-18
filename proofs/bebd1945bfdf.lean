/-
  OpenGoat P vs NP hub - task bebd1945bfdf
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 01:28 (UTC+2)
-/
import Mathlib

theorem OG.Sf8e6e1b4fc3b132b06cb165171f04ed5 : open Finset in ∀ (z : Fin 25 → Fin 30 → Prop) (F : List (Finset (Fin 25) × Finset (Fin 30))) (q : Finset (Fin 25) × Finset (Fin 30)) (S : Finset (Fin 25 × Fin 30)), (∀ x ∈ S, (x.1 ∈ q.1 → x.2 ∉ q.2) ∧ z x.1 x.2 ∧ ∀ r ∈ F, x.1 ∈ r.1 → x.2 ∉ r.2) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ (z x.1 y.2 ∧ z y.1 x.2)) → 11 ≤ S.card → ∃ w : Fin 25 → Fin 30 → ℕ, 655350 < (∑ i, ∑ j, w i j) ∧ (∀ i j, w i j ≠ 0 → (i ∈ q.1 → j ∉ q.2) ∧ z i j ∧ (∀ r ∈ F, i ∈ r.1 → j ∉ r.2)) ∧ ∀ r : Finset (Fin 25) × Finset (Fin 30), (∀ i ∈ r.1, ∀ j ∈ r.2, z i j) → (∑ i ∈ r.1, ∑ j ∈ r.2, w i j) ≤ 65535 := by
  intro z F q S hS hfool hcard
  classical
  refine ⟨fun i j => if (i, j) ∈ S then 65535 else 0, ?_, ?_, ?_⟩
  · have e : (∑ i : Fin 25, ∑ j : Fin 30, (if (i, j) ∈ S then 65535 else 0 : ℕ)) = S.card * 65535 := by
      rw [← Fintype.sum_prod_type' (fun i j => (if (i, j) ∈ S then 65535 else 0 : ℕ))]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
    rw [e]; omega
  · intro i j h
    have hm : (i, j) ∈ S := by by_contra hn; exact h (if_neg hn)
    exact hS _ hm
  · intro r hr
    rw [← Finset.sum_product' (f := fun i j => (if (i, j) ∈ S then 65535 else 0 : ℕ))]
    rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
    have h1 : ((r.1 ×ˢ r.2) ∩ S).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      rw [Finset.mem_inter, Finset.mem_product] at ha hb
      exact hfool a ha.2 b hb.2 hab ⟨hr _ ha.1.1 _ hb.1.2, hr _ hb.1.1 _ ha.1.2⟩
    calc ((r.1 ×ˢ r.2) ∩ S).card * 65535 ≤ 1 * 65535 := Nat.mul_le_mul_right _ h1
      _ = 65535 := by norm_num
