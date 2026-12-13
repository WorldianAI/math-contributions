/-
  OpenGoat P vs NP hub - task 3da301993ccb
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:09 (UTC+2)
-/
import Mathlib

theorem OG.S872c5ef4f2e32ce92807e88c3c184bf7 : ∀ (A : Finset (Fin 25)) (S : Fin 13 → Finset (Fin 25)), A.card = 6 → (∀ x : Fin 25, x ∈ A → 3 ≤ (Finset.univ.filter (fun i : Fin 13 => x ∈ S i)).card) → 18 ≤ ∑ i : Fin 13, (S i ∩ A).card := by
  intro A S hA h
  have hdc : ∑ i : Fin 13, (S i ∩ A).card = ∑ x ∈ A, (Finset.univ.filter (fun i : Fin 13 => x ∈ S i)).card := by
    have e1 : ∀ i, (S i ∩ A).card = ∑ x ∈ A, if x ∈ S i then 1 else 0 := fun i => by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    simp only [e1, Finset.card_filter]
    exact Finset.sum_comm
  rw [hdc]
  calc 18 = ∑ _x ∈ A, 3 := by simp [Finset.sum_const, hA]
    _ ≤ _ := Finset.sum_le_sum h
