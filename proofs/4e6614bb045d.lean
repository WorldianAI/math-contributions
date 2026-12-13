/-
  OpenGoat P vs NP hub - task 4e6614bb045d
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 21:34 (UTC+2)
-/
import Mathlib

theorem OG.Sc019ec7c59c18d42912045980ee1ff05 : ∀ (m N t : ℕ) (e : (Fin m × Fin m) → Fin N) (f : Fin t → Fin m × Fin m × Fin m), (∀ u v, e u = e v → u = v) → ((∀ i j, (f i).1 = (f j).1 → i = j) ∧ ∀ i, (f i).2.1 ≠ (f i).2.2) → ((Finset.univ.image (fun i => e ((f i).1, (f i).2.1))) ∪ (Finset.univ.image (fun i => e ((f i).1, (f i).2.2)))).card = 2*t := by
  intro m N t e f he hf
  obtain ⟨hf1, hf2⟩ := hf
  have hd : Disjoint (Finset.univ.image (fun i => e ((f i).1, (f i).2.1))) (Finset.univ.image (fun i => e ((f i).1, (f i).2.2))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz1 hz2
    obtain ⟨i, rfl⟩ := hz1
    obtain ⟨j, hj⟩ := hz2
    have hh := he _ _ hj
    have hij := hf1 j i (Prod.mk.inj hh).1
    subst hij
    exact hf2 j (Prod.mk.inj hh).2.symm
  have i1 : Function.Injective (fun i => e ((f i).1, (f i).2.1)) := fun i j hij => hf1 i j (Prod.mk.inj (he _ _ hij)).1
  have i2 : Function.Injective (fun i => e ((f i).1, (f i).2.2)) := fun i j hij => hf1 i j (Prod.mk.inj (he _ _ hij)).1
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ i1, Finset.card_image_of_injective _ i2]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega
