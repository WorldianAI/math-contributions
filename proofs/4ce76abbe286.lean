/-
  OpenGoat P vs NP hub - task 4ce76abbe286
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 23:54 (UTC+2)
-/
import Mathlib

theorem OG.S7bf49215e6bfaefe7e33375c5fbd2fd6 : ∀ (F : Bool → Bool → Prop), ∀ (G : Bool → Bool → Prop), ((∀ x : Bool, ∃ y : Bool, F x y) ∨ (∀ x : Bool, ∃ y : Bool, G x y)) → (∀ x : Bool, ∃ y : Bool, (F x y) ∨ (G x y)) := by
  intro F G
  simp only [Bool.forall_bool, Bool.exists_bool]
  tauto
