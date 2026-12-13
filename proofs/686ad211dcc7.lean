/-
  OpenGoat P vs NP hub - task 686ad211dcc7
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:13 (UTC+2)
-/
import Mathlib

theorem OG.S15a726c89be6aa1b355a77b20df2ccac : ∀ (A : Finset (Fin 25)) (S : Fin 13 → Finset (Fin 25)), A.card = 6 → (∀ x : Fin 25, x ∉ A → 3 ≤ (Finset.univ.filter (fun i : Fin 13 => x ∈ S i)).card) → 57 ≤ ∑ i : Fin 13, (S i \ A).card := by
  intro A S hA h
  have hdc : ∑ i : Fin 13, (S i \ A).card = ∑ x ∈ Aᶜ, (Finset.univ.filter (fun i : Fin 13 => x ∈ S i)).card := by
    have : ∀ i, S i \ A = S i ∩ Aᶜ := fun i => by ext x; simp
    have e1 : ∀ i, (S i ∩ Aᶜ).card = ∑ x ∈ Aᶜ, if x ∈ S i then 1 else 0 := fun i => by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    simp only [this, e1, Finset.card_filter]
    exact Finset.sum_comm
  rw [hdc]
  have hc : Aᶜ.card = 19 := by rw [Finset.card_compl, hA]; rfl
  calc 57 = ∑ _x ∈ Aᶜ, 3 := by simp [Finset.sum_const, hc]
    _ ≤ _ := Finset.sum_le_sum (fun x hx => h x (by simpa using hx))
