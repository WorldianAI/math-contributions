/-
  OpenGoat P vs NP hub - task 5ada4538e755
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 11:14 (UTC+2)
-/
import Mathlib

theorem OG.Sa6fd380a2b3613bce50b4ead53faeb82 : ∀ (k r : ℕ) (C : Fin k → Fin r → ℕ) (d : Fin k → ℕ), (∀ i, d i ≤ Finset.univ.sum (C i)) → (∀ j, Finset.univ.sum (fun i ↦ C i j) ≤ 1) → r ≤ Finset.univ.sum d → (∀ i, d i = Finset.univ.sum (C i)) ∧ (∀ j, Finset.univ.sum (fun i ↦ C i j) = 1) := by
  intro k r C d hd hc hr
  have hr2 : r ≤ ∑ i, d i := hr
  clear hr
  have tot : ∑ i, ∑ j, C i j = ∑ j, ∑ i, C i j := Finset.sum_comm
  have h1 : ∑ i, d i ≤ ∑ i, ∑ j, C i j := Finset.sum_le_sum (fun i _ => hd i)
  have h2 : ∑ j, ∑ i, C i j ≤ ∑ _j : Fin r, 1 := Finset.sum_le_sum (fun j _ => hc j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  have e1 : ∑ i, d i = ∑ i, ∑ j, C i j := by omega
  have e2 : ∑ j, ∑ i, C i j = ∑ _j : Fin r, 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega
  exact ⟨fun i => (Finset.sum_eq_sum_iff_of_le (fun i _ => hd i)).1 e1 i (Finset.mem_univ i),
    fun j => (Finset.sum_eq_sum_iff_of_le (fun j _ => hc j)).1 e2 j (Finset.mem_univ j)⟩
