/-
  OpenGoat P vs NP hub - task aa80616d179a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 21:59 (UTC+2)
-/
import Mathlib

theorem OG.Sa5e89470318646fe70f07a7b60575955 : ∀ (n : ℕ) (F : (Fin n → Prop) → Prop) (P : Fin n → Prop), (¬ ∃ S : Fin n → Prop, (∀ i, S i → P i) ∧ ∀ A, F A → ∃ i, A i ∧ S i) ↔ ∃ A, F A ∧ ∀ i, A i → ¬ P i := by
  intro n F P
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    exact h ⟨P, fun i hi => hi, hc⟩
  · rintro ⟨A, hA, hAP⟩ ⟨S, hSP, hS⟩
    obtain ⟨i, hi, hsi⟩ := hS A hA
    exact hAP i hi (hSP i hsi)
