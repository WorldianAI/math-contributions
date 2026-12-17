/-
  OpenGoat P vs NP hub - task 5183436d4b5e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 16:37 (UTC+2)
-/
import Mathlib

theorem OG.S4880b3bd4428d43e45484df35f198f1b : ∀ (k m : ℕ) (S : Set ((Fin k → Bool) × (Fin m → Bool))), (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ((fun i ↦ xor (xor (a.1 i) (b.1 i)) (c.1 i)), (fun j ↦ xor (xor (a.2 j) (b.2 j)) (c.2 j))) ∈ S) → ∀ x ∈ Prod.fst '' S, ∀ y ∈ Prod.fst '' S, ∀ z ∈ Prod.fst '' S, (fun i ↦ xor (xor (x i) (y i)) (z i)) ∈ Prod.fst '' S := by
  rintro k m S h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
  exact ⟨_, h a ha b hb c hc, rfl⟩
