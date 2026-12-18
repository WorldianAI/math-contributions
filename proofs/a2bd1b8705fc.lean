/-
  OpenGoat P vs NP hub - task a2bd1b8705fc
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 18:44 (UTC+2)
-/
import Mathlib

theorem OG.Sd60a329bc3f9b02a3c97476d31a0a74c : ∀ (n m : ℕ) (A : Finset (Fin n → ZMod 2)) (B : Finset (Fin m → ZMod 2)) (S : Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2))), S ⊆ A ×ˢ B → S.card % 2 = 1 → ∃ S' ⊆ A, S'.card % 2 = 1 ∧ (∑ x ∈ S', x) = (∑ p ∈ S, p).1 := by
  intro n m A B S hS hodd
  classical
  have two : ∀ a : Fin n → ZMod 2, a + a = 0 := fun a => funext fun i => by
    show a i + a i = 0
    generalize a i = z; revert z; decide
  have sm : ∀ (k : ℕ) (a : Fin n → ZMod 2), k • a = if k % 2 = 1 then a else 0 := by
    intro k a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ih]
      by_cases h : k % 2 = 1
      · have h' : ¬ (k + 1) % 2 = 1 := by omega
        simp [h, h', two]
      · have h' : (k + 1) % 2 = 1 := by omega
        simp [h, h']
  have maps : ∀ p ∈ S, p.1 ∈ A := fun p hp => (Finset.mem_product.1 (hS hp)).1
  refine ⟨A.filter (fun a => (S.filter (fun p => p.1 = a)).card % 2 = 1), Finset.filter_subset _ _, ?_, ?_⟩
  · have hc : S.card = ∑ a ∈ A, (S.filter (fun p => p.1 = a)).card := Finset.card_eq_sum_card_fiberwise maps
    rw [Finset.card_filter]
    have e : ∑ a ∈ A, (if (S.filter (fun p => p.1 = a)).card % 2 = 1 then 1 else 0) = ∑ a ∈ A, (S.filter (fun p => p.1 = a)).card % 2 :=
      Finset.sum_congr rfl fun a _ => by split_ifs <;> omega
    rw [e, ← Finset.sum_nat_mod, ← hc, hodd]
  · calc (∑ x ∈ A.filter (fun a => (S.filter (fun p => p.1 = a)).card % 2 = 1), x)
          = ∑ a ∈ A, if (S.filter (fun p => p.1 = a)).card % 2 = 1 then a else 0 := Finset.sum_filter _ _
      _ = ∑ a ∈ A, (S.filter (fun p => p.1 = a)).card • a := Finset.sum_congr rfl (fun a _ => (sm _ _).symm)
      _ = ∑ a ∈ A, ∑ p ∈ S.filter (fun p => p.1 = a), p.1 := Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.1 hp).2), Finset.sum_const]
      _ = ∑ p ∈ S, p.1 := Finset.sum_fiberwise_of_maps_to maps (fun p => p.1)
      _ = (∑ p ∈ S, p).1 := Prod.fst_sum.symm
