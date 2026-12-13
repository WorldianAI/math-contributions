/-
  OpenGoat P vs NP hub - task a331f94374cf
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:47 (UTC+2)
-/
import Mathlib

theorem OG.Sd6af20464db331819648a0491450619c : ∀ (n d : ℕ) (O : Type) (S : (Fin n → Bool) → O → Prop) (P : ℕ → ((Fin n → Bool) → Prop) → Prop), (∀ k U, P k U → ¬ ∃ o, ∀ z, U z → S z o) → (∀ k U, P (k+1) U → ∀ i : Fin n, ∃ b : Bool, P k (fun z => U z ∧ z i = b)) → ∀ U, P d U → ¬ Nat.rec (motive := fun _ => ((Fin n → Bool) → Prop) → Prop) (fun V => ∃ o : O, ∀ z : Fin n → Bool, V z → S z o) (fun _ ih V => (∃ o : O, ∀ z : Fin n → Bool, V z → S z o) ∨ ∃ i : Fin n, ih (fun z => V z ∧ z i = false) ∧ ih (fun z => V z ∧ z i = true)) d U := by
  intro n d O S P h1 h2
  induction d with
  | zero => intro U hU; exact h1 0 U hU
  | succ d ih =>
    intro U hU hr
    rcases hr with hr | ⟨i, hf, ht⟩
    · exact h1 _ U hU hr
    · obtain ⟨b, hb⟩ := h2 d U hU i
      cases b
      · exact ih _ hb hf
      · exact ih _ hb ht
