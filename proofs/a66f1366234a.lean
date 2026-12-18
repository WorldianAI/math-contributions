/-
  OpenGoat P vs NP hub - task a66f1366234a
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 22:46 (UTC+2)
-/
import Mathlib

theorem OG.Sb7c7201d8d6897c009f8e02fdf9f98a6 : ∀ (n k : ℕ), Nat.choose k (k / 2) + 1 ≤ n → ∀ col : Fin n × Fin n → Fin k, ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ col (a, b) = col (b, c) := by
  intro n k hn col
  classical
  by_contra hc
  push_neg at hc
  let inc : Fin n → Finset (Fin k) := fun a => Finset.univ.filter (fun c => ∃ x, x ≠ a ∧ col (x, a) = c)
  have key : ∀ a b : Fin n, a ≠ b → ¬ inc b ⊆ inc a := by
    intro a b hab hsub
    have hm : col (a, b) ∈ inc b := Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hab, rfl⟩
    obtain ⟨x, hxa, hx⟩ := (Finset.mem_filter.1 (hsub hm)).2
    exact hc x a b hxa hab hx
  have inj : Function.Injective inc := by
    intro a b h
    by_contra hab
    exact key a b hab (by rw [h])
  have anti : IsAntichain (· ⊆ ·) ((Finset.univ.image inc : Finset (Finset (Fin k))) : Set (Finset (Fin k))) := by
    intro s hs t ht hst hsub
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hs ht
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨b, rfl⟩ := ht
    exact key b a (fun h => hst (by rw [h])) hsub
  have sp := anti.sperner
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at sp
  omega
