/-
  OpenGoat P vs NP hub - task 28769923d5ae
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 19:13 (UTC+2)
-/
import Mathlib

theorem OG.S81c5704cd959f3dc88789ba3b6abcd81 : ∀ (G H : Type) [Group G] [Group H] [Fintype G] (f g : G →* H) (w : G → H) (E D : Finset G), 2*(E.card + D.card) < Fintype.card G → (∀ x ∉ E, f x = w x) → (∀ x ∉ D, g x = w x) → f = g := by
  intro G H _ _ _ f g w E D hc hf hg
  classical
  by_contra hne
  have hKtop : MonoidHom.eqLocus f g ≠ ⊤ := by
    intro h; apply hne; ext x
    have hx : x ∈ MonoidHom.eqLocus f g := h ▸ Subgroup.mem_top x
    exact hx
  have hidx : 2 ≤ (MonoidHom.eqLocus f g).index := by
    have h1 : (MonoidHom.eqLocus f g).index ≠ 1 := fun h => hKtop (Subgroup.index_eq_one.mp h)
    have h0 : (MonoidHom.eqLocus f g).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  have hmul := (MonoidHom.eqLocus f g).card_mul_index
  have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  have hKc : Nat.card (MonoidHom.eqLocus f g) = (Finset.univ.filter (fun x => x ∈ MonoidHom.eqLocus f g)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : (Finset.univ : Finset G) ⊆ Finset.univ.filter (fun x => x ∈ MonoidHom.eqLocus f g) ∪ (E ∪ D) := by
    intro x _
    by_cases hE : x ∈ E
    · simp [hE]
    by_cases hD : x ∈ D
    · simp [hD]
    have hfx : f x = g x := (hf x hE).trans (hg x hD).symm
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Finset.univ.filter (fun x => x ∈ MonoidHom.eqLocus f g)) (E ∪ D)
  have h3 := Finset.card_union_le E D
  rw [Finset.card_univ] at h1
  rw [hG, hKc] at hmul
  nlinarith
