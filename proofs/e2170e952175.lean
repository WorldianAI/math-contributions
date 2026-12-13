/-
  OpenGoat P vs NP hub - task e2170e952175
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 21:45 (UTC+2)
-/
import Mathlib

theorem OG.Sdd863720dc32a5df9036b6da0f735f0b : ∀ (r b : ℕ) (x : Fin r → Fin b), (Finset.univ.filter (fun i : Fin r × Fin b => x i.1 = i.2)).card = r := by
  intro r b x
  have h : Finset.univ.filter (fun i : Fin r × Fin b => x i.1 = i.2) = Finset.univ.image (fun i => (i, x i)) := by
    ext ⟨i, j⟩; simp [eq_comm]
  rw [h, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  simp
