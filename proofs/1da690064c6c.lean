/-
  OpenGoat P vs NP hub - task 1da690064c6c
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 03:24 (UTC+2)
-/
import Mathlib

theorem OG.S4ebe452c11cee89501499020676bb47f : let C := Fin 3 → Fin 3; let W := Fin 4 → Fin 3; let E := Fin 3 → Bool; let good := fun (o : W) (e : E) (c : C) (p : W) => (∀ i k, k ≠ o i → p i ≠ c k) ∧ (∀ j : Fin 3, e j = true → p j.castSucc ≠ p j.succ); let star := fun (t : Fin 3) (c : C) => ∀ k, k ≠ t → c t ≠ c k; let solo := fun (t : Fin 3) (c : C) => star t c ∧ ∀ i j, i ≠ t → j ≠ t → c i = c j; ∀ (c : C) (p o : W) (e : E) (σ : Equiv.Perm (Fin 3)), (good o e (σ ∘ c) (σ ∘ p) ↔ good o e c p) := by
  dsimp only
  intro c p o e σ
  simp [Function.comp_apply]
