/-
  OpenGoat P vs NP hub - task 2460c31ec7b0
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:01 (UTC+2)
-/
import Mathlib

theorem OG.Sfc1f130b18ae0198062b11b8a8836293 : ∀ (c : Fin 3 → Fin 3) (i j : Fin 3), (∀ a b, c a = c b → a = b) → ((∃ x y : Fin 3, (∀ k, k ≠ i → x ≠ c k) ∧ (∀ k, k ≠ j → y ≠ c k) ∧ x ≠ y) ↔ i ≠ j) := by
  intro c i j hc
  have hinj : Function.Injective c := fun a b h => hc a b h
  have hsurj : Function.Surjective c := Finite.injective_iff_surjective.mp hinj
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩ hij
    subst hij
    obtain ⟨k1, hk1⟩ := hsurj x
    obtain ⟨k2, hk2⟩ := hsurj y
    have e1 : k1 = i := by
      by_contra h; exact hx k1 h hk1.symm
    have e2 : k2 = i := by
      by_contra h; exact hy k2 h hk2.symm
    exact hxy (by rw [← hk1, ← hk2, e1, e2])
  · intro hij
    exact ⟨c i, c j, fun k hk h => hk (hc _ _ h.symm), fun k hk h => hk (hc _ _ h.symm), fun h => hij (hc _ _ h)⟩
