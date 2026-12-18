/-
  OpenGoat P vs NP hub - task f2632e8f1edf
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 23:19 (UTC+2)
-/
import Mathlib

theorem OG.Sa925a9e50e6c2262c5cbb8b48dcd4aaf : ¬ ∃ c : Fin 4 → Fin 4 → ZMod 3, ∀ a b d : Fin 4, a ≠ b → b ≠ d → c a b ≠ c b d := by
  rintro ⟨c, hc⟩
  have main : ∀ (n k : ℕ), Nat.choose k (k / 2) + 1 ≤ n → ∀ col : Fin n × Fin n → Fin k, ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ col (a, b) = col (b, c) := by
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
  obtain ⟨a, b, d, hab, hbd, h⟩ := main 4 3 (by decide) (fun p => c p.1 p.2)
  exact hc a b d hab hbd h
