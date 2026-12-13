/-
  OpenGoat P vs NP hub - task 3dbd3ce0df8d
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 23:31 (UTC+2)
-/
import Mathlib

theorem OG.S606994d0d2afaf926743491fc20b7801 : ∀ (n : ℕ) (F : Finset (Finset (Fin n))) , (∀ i : Fin n, ∃ g : Finset (Fin n) → Prop, Monotone g ∧ ∀ x ∈ F, (g x ↔ i ∉ x)) ↔ ∀ x ∈ F, ∀ y ∈ F, x ⊆ y → x = y := by
  intro n F
  constructor
  · intro H x hx y hy hxy
    by_contra hne
    obtain ⟨i, hiy, hix⟩ : ∃ i, i ∈ y ∧ i ∉ x := by
      by_contra h'
      push_neg at h'
      exact hne (Finset.Subset.antisymm hxy h')
    obtain ⟨g, hg, hgF⟩ := H i
    have gx : g x := (hgF x hx).mpr hix
    have gy : g y := hg hxy gx
    exact ((hgF y hy).mp gy) hiy
  · intro H i
    refine ⟨fun z => ∃ x ∈ F, i ∉ x ∧ x ⊆ z, ?_, ?_⟩
    · intro a b hab h
      obtain ⟨x, hx, hix, hxa⟩ := h
      exact ⟨x, hx, hix, Finset.Subset.trans hxa hab⟩
    · intro x hx
      constructor
      · rintro ⟨x', hx', hix', hsub⟩
        rw [← H x' hx' x hx hsub]
        exact hix'
      · intro hix
        exact ⟨x, hx, hix, Finset.Subset.refl _⟩
