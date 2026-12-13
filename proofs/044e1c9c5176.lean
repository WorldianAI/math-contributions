/-
  OpenGoat P vs NP hub - task 044e1c9c5176
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 06:43 (UTC+2)
-/
import Mathlib

theorem OG.Sf5798942760360aa58240363041d6fb8 : ∀ (F : Type) (n : ℕ) (H : Fin n → (Fin n → F) → List (List Bool)) (A : Fin n → (Fin n → F) → List Bool), (∀ j k x y, H j x = H k y → A j x = A k y) → ∃ P : List (List Bool) → List Bool, ∀ k x, P (H k x) = A k x := by
  intro F n H A hHA
  classical
  refine ⟨fun L => if h : ∃ k x, H k x = L then A h.choose h.choose_spec.choose else [], fun k x => ?_⟩
  have h : ∃ k' x', H k' x' = H k x := ⟨k, x, rfl⟩
  beta_reduce
  rw [dif_pos h]
  exact hHA _ _ _ _ h.choose_spec.choose_spec
