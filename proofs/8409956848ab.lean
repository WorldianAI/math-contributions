/-
  OpenGoat P vs NP hub - task 8409956848ab
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:51 (UTC+2)
-/
import Mathlib

theorem OG.S1c9b2c37cf3e688c778c8c63d9d6aa88 : ∀ (I J : Type) (R : I → Prop) (C : J → Prop) (f : I → Fin 2) (g : J → Fin 2) (M Z : I → J → Prop) (h : I → J → Fin 2), (∀ i j, ¬ Z i j → R i ∧ C j ∧ f i ≠ g j) → (∀ i j, M i j → (R i → h i j = f i) ∧ (C j → h i j = g j)) → ∀ i j k l, M i j → M k l → h i j = h k l → Z i l ∧ Z k j := by
  intro I J R C f g M Z h hZ hM i j k l hij hkl he
  constructor
  · by_contra hc
    obtain ⟨hR, hC, hne⟩ := hZ i l hc
    exact hne (((hM i j hij).1 hR).symm.trans (he.trans ((hM k l hkl).2 hC)))
  · by_contra hc
    obtain ⟨hR, hC, hne⟩ := hZ k j hc
    exact hne (((hM k l hkl).1 hR).symm.trans (he.symm.trans ((hM i j hij).2 hC)))
