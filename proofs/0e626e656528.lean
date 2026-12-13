/-
  OpenGoat P vs NP hub - task 0e626e656528
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 14:26 (UTC+2)
-/
import Mathlib

theorem OG.S094a30021115f281784ad85f31acfa04 : ∀ (V I : Type) [Fintype V] [Fintype I], let d := fun (a b : Fin 3) => if a = b then (0 : ℕ) else 1; let w := 6 * Fintype.card I + 1; let pin := fun (a b z : Fin 3) => w * (d z a + d z b); let pins := fun (f : V → Fin 3) (x y : I → Bool → Fin 3) => (∑ a : V, pin 0 1 (f a)) + (∑ i : I, ∑ b : Bool, (pin 1 2 (x i b) + pin 2 0 (y i b))); ∀ n : ℕ, n * w ≤ 4 * Fintype.card I → n = 0 := by
  intro V I _ _ d w pin pins n h
  simp only [w] at h
  rcases n with _ | n
  · rfl
  · nlinarith
