/-
  OpenGoat P vs NP hub - task 36bcb67a8934
  Points: 54
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 02:49 (UTC+2)
-/
import Mathlib

theorem OG.Se10048880e76961138ef0c8def4cea37 : ∀ (K : Type) [Fintype K] [DecidableEq K], Fintype.card K = 3 →
let C := Fin 3
let H := C → K
let R := Fin 4
let X := R → K
let tag := fun h : H => (if h 0 = h 1 then if h 1 = h 2 then 4 else 1 else if h 0 = h 2 then 2 else if h 1 = h 2 then 3 else 0 : Fin 5)
let edge := fun (r k : R) => k ∈ (![Finset.univ, {0,1,2}, {0,1,3}, {2,3}] : R → Finset R) r
let see := fun (h : H) (i j : C) (x : K) => x ≠ h i ∧ x ≠ h j
let block := fun (h : H) (r k : R) (a b : K) =>
  see h 0 (if k = 3 then 2 else 1) a ∧ see h (if k.val < 2 then 0 else 1) 2 b ∧ (edge r k → a ≠ b)
∀ h, tag h = 2 → ∀ r k, (¬ ∃ a b, block h r k a b) ↔ k = 2 ∧ r ≠ 2 := by
  intro K _ _ hK
  dsimp only
  intro h htag r k
  have hh : h 0 ≠ h 1 ∧ h 2 = h 0 := by
    by_cases e1 : h 0 = h 1 <;> by_cases e2 : h 0 = h 2 <;> by_cases e3 : h 1 = h 2 <;>
      simp only [e1, e2, e3, if_true, if_false] at htag <;>
      first | exact absurd htag (by decide) | exact ⟨e1, e2.symm⟩
  obtain ⟨h01, h20⟩ := hh
  obtain ⟨t, ht0, ht1⟩ : ∃ t, t ≠ h 0 ∧ t ≠ h 1 := by
    by_contra hc
    push_neg at hc
    have hsub : (Finset.univ : Finset K) ⊆ {h 0, h 1} := by
      intro x _
      by_cases hx : x = h 0
      · simp [hx]
      · simp [hc x hx]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, hK] at h1
    have h2 := Finset.card_le_two (a := h 0) (b := h 1)
    omega
  have hall : ∀ x, x ≠ h 0 → x ≠ h 1 → x = t := by
    intro u hu0 hu1
    by_contra hut
    have hc : ({h 0, h 1, t, u} : Finset K).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hut)]
      · simp [Ne.symm ht1, Ne.symm hu1]
      · simp [h01, Ne.symm ht0, Ne.symm hu0]
    have := Finset.card_le_univ ({h 0, h 1, t, u} : Finset K)
    omega
  fin_cases k <;> fin_cases r <;> simp [h20] <;>
    first
    | exact ⟨t, ht0, ht1, h 1, Ne.symm h01, ht1⟩
    | exact ⟨t, ht0, ht1, t, ht0⟩
    | exact ⟨t, ht0, ht1, t, ht1, ht0⟩
    | exact ⟨h 1, Ne.symm h01, t, ht1, ht0, fun e => ht1 e.symm⟩
    | exact ⟨⟨t, ht0⟩, t, ht1, ht0⟩
    | (intro x a b y c d; rw [hall x a b, hall y d c])
