/-
  OpenGoat P vs NP hub - task abd2ad8ad345
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 18:28 (UTC+2)
-/
import Mathlib

theorem OG.S7813374c66ac6a23d17d5efd97c1c826 : ∀ (P Q : Bool → Bool → Bool → Prop), (∀ (x : Bool × Bool), ∀ (y : Bool × Bool), ∃ (z : Bool × Bool), P x.1 y.1 z.1 ∧ Q x.2 y.2 z.2) ↔ (∀ (x : Bool), ∀ (y : Bool), ∃ (z : Bool), P x y z) ∧ (∀ (x : Bool), ∀ (y : Bool), ∃ (z : Bool), Q x y z) := by
  intro P Q
  constructor
  · intro h
    exact ⟨fun x y => let ⟨z, hz⟩ := h (x, x) (y, y); ⟨z.1, hz.1⟩,
      fun x y => let ⟨z, hz⟩ := h (x, x) (y, y); ⟨z.2, hz.2⟩⟩
  · rintro ⟨h1, h2⟩ x y
    obtain ⟨z1, hz1⟩ := h1 x.1 y.1
    obtain ⟨z2, hz2⟩ := h2 x.2 y.2
    exact ⟨(z1, z2), hz1, hz2⟩
