/-
  OpenGoat P vs NP hub - task b4ec02bc4668
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 09:27 (UTC+2)
-/
import Mathlib

theorem OG.Sc1616b14bd04812322e61b4646f13d39 : ∀ (r l p L n : ℕ) (E : Fin p → Fin L) (Z : Fin L → (Fin r → Fin l) → Fin L), (∀ y z u v, Z (E y) z = Z (E u) v → y = u ∧ z = v) → ∀ (A : Fin L → Fin r → Fin n → ℕ) (D : Fin l → Fin n → ℕ), ∃ B : Fin L → Fin r → Fin n → ℕ, ∀ y z i a, B (Z (E y) z) i a = A (E y) i a + D (z i) a := by
  intro r l p L n E Z hinj A D
  classical
  refine ⟨fun w i a => if h : ∃ yz : Fin p × (Fin r → Fin l), Z (E yz.1) yz.2 = w then A (E h.choose.1) i a + D (h.choose.2 i) a else 0, ?_⟩
  intro y z i a
  have hex : ∃ yz : Fin p × (Fin r → Fin l), Z (E yz.1) yz.2 = Z (E y) z := ⟨(y, z), rfl⟩
  simp only [dif_pos hex]
  obtain ⟨h1, h2⟩ := hinj _ _ _ _ hex.choose_spec
  rw [h1, h2]
