/-
  OpenGoat P vs NP hub - task 88e802539653
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:25 (UTC+2)
-/
import Mathlib

theorem OG.Sb308dd3e7d1efa6f409064a350825b2c : ∀ (A B : Finset (Fin 25 × Fin 30)) (R : Fin 12 → Finset (Fin 25 × Fin 30)) (t : Fin 12), (∀ p ∈ A ∩ B ∩ R t, 2 + (Finset.univ.filter (fun i => p ∈ R i)).card ≤ 3) ↔ ∀ i : Fin 12, i ≠ t → ∀ p ∈ A ∩ B ∩ R t, p ∉ R i := by
  intro A B R t
  constructor
  · intro H i hi p hp hpi
    have h3 := H p hp
    have hpt : p ∈ R t := (Finset.mem_inter.mp hp).2
    have h2 : ({t, i} : Finset (Fin 12)) ⊆ Finset.univ.filter (fun j => p ∈ R j) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨Finset.mem_univ _, hpt⟩
      · exact ⟨Finset.mem_univ _, hpi⟩
    have hc := Finset.card_le_card h2
    rw [Finset.card_pair (Ne.symm hi)] at hc
    omega
  · intro H p hp
    have hsub : Finset.univ.filter (fun i => p ∈ R i) ⊆ {t} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_singleton]
      by_contra hne
      exact H i hne p hp hi.2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    omega
