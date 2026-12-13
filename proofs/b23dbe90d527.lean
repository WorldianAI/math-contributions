/-
  OpenGoat P vs NP hub - task b23dbe90d527
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 14:39 (UTC+2)
-/
import Mathlib

theorem OG.Sf8eda4df4f4eb5fdaf9f048da38278b5 : ∀ (V I : Type) [Fintype V] [Fintype I], let d := fun (a b : Fin 3) => if a = b then (0 : ℕ) else 1; let w := 6 * Fintype.card I + 1; let pin := fun (a b z : Fin 3) => w * (d z a + d z b); let pins := fun (f : V → Fin 3) (x y : I → Bool → Fin 3) => (∑ a : V, pin 0 1 (f a)) + (∑ i : I, ∑ b : Bool, (pin 1 2 (x i b) + pin 2 0 (y i b))); ∀ z : Fin 3, pin 0 1 z = (if z = 2 then 2 * w else w) ∧ pin 1 2 z = (if z = 0 then 2 * w else w) ∧ pin 2 0 z = (if z = 1 then 2 * w else w) := by
  intro V I _ _ d w pin pins z
  fin_cases z <;> simp [pin, d] <;> ring
