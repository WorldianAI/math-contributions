/-
  OpenGoat P vs NP hub - task cad87f86d8b4
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:46 (UTC+2)
-/
import Mathlib

theorem OG.Sf7956a66a1680967aa465027d0347f6a : ∀ (A C : Finset (Fin 47)) (B : Fin 47 → Finset (Fin 47)), A.card = 6 → C.card = 12 → (∀ i ∈ A, (A.filter fun j => (B i ∩ B j).card = 0).card + (C.filter fun j => (B i ∩ B j).card = 0).card = 3) → (∀ i ∈ C, (A.filter fun j => (B i ∩ B j).card = 0).card + (C.filter fun j => (B i ∩ B j).card = 0).card = 1) → (∑ i ∈ A, (A.filter fun j => (B i ∩ B j).card = 0).card) = 6 + (∑ i ∈ C, (C.filter fun j => (B i ∩ B j).card = 0).card) := by
  intro A C B hA hC h1 h2
  have sA := Finset.sum_congr rfl h1
  have sC := Finset.sum_congr rfl h2
  rw [Finset.sum_const, hA, Finset.sum_add_distrib] at sA
  rw [Finset.sum_const, hC, Finset.sum_add_distrib] at sC
  have swap : (∑ i ∈ A, (C.filter fun j => (B i ∩ B j).card = 0).card) = ∑ i ∈ C, (A.filter fun j => (B i ∩ B j).card = 0).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by rw [Finset.inter_comm]))
  simp only [smul_eq_mul] at sA sC
  omega
