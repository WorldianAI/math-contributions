/-
  OpenGoat P vs NP hub - task 10ee19e331ff
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 07:47 (UTC+2)
-/
import Mathlib

theorem OG.Sa41b1db562da7d83ba2397e2b162b6e3 : ∀ (V : Finset ℕ) (S : ℕ → Finset ℚ) (E : Finset (ℕ × ℕ)) (C : Finset ℕ), C ⊆ V → (∀ v ∈ V, (S v).card = 2) → (∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C) → let D := fun t : ℚ ↦ (-t, (1 : ℚ), -(t^2)); let I := fun (l : ℚ × ℚ × ℚ) (q : ℚ × ℚ) ↦ l.1*q.1 + l.2.1*q.2 = l.2.2; let X := fun z : ℚ × ℚ ↦ (z.1 + z.2, z.1 * z.2); let B := fun e : ℕ × ℕ ↦ ((S e.1 ×ˢ S e.2).image X); let L := (C.biUnion S).image D; L.card ≤ 2 * C.card ∧ ∀ q ∈ E.biUnion B, ∃ l ∈ L, I l q := by
  intro V S E C hCV hS hE D I X B L
  constructor
  · calc L.card ≤ (C.biUnion S).card := Finset.card_image_le
      _ ≤ ∑ v ∈ C, (S v).card := Finset.card_biUnion_le
      _ = ∑ v ∈ C, 2 := Finset.sum_congr rfl (fun v hv => hS v (hCV hv))
      _ = 2 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro q hq
    simp only [B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product] at hq
    obtain ⟨e, he, ⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hq
    rcases hE e he with h | h
    · refine ⟨D a, Finset.mem_image.2 ⟨a, Finset.mem_biUnion.2 ⟨e.1, h, ha⟩, rfl⟩, ?_⟩
      simp only [I, D, X]; ring
    · refine ⟨D b, Finset.mem_image.2 ⟨b, Finset.mem_biUnion.2 ⟨e.2, h, hb⟩, rfl⟩, ?_⟩
      simp only [I, D, X]; ring
