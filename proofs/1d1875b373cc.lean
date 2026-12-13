/-
  OpenGoat P vs NP hub - task 1d1875b373cc
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 14:29 (UTC+2)
-/
import Mathlib

theorem OG.Seac3f7ffabf62ab38b15cf7ea20216a2 : ∀ (V I : Type) [Fintype V] [Fintype I], let d := fun (a b : Fin 3) => if a = b then (0 : ℕ) else 1; let w := 6 * Fintype.card I + 1; let pin := fun (a b z : Fin 3) => w * (d z a + d z b); let pins := fun (f : V → Fin 3) (x y : I → Bool → Fin 3) => (∑ a : V, pin 0 1 (f a)) + (∑ i : I, ∑ b : Bool, (pin 1 2 (x i b) + pin 2 0 (y i b))); ∀ (x y : I → Bool → Fin 3), (∑ i : I, ∑ b : Bool, ((if x i b = 0 then 2 * w else w) + (if y i b = 1 then 2 * w else w))) = 4 * Fintype.card I * w + w * ((Finset.univ.filter fun p : I × Bool => x p.1 p.2 = 0).card + (Finset.univ.filter fun p : I × Bool => y p.1 p.2 = 1).card) := by
  intro V I _ _ d w pin pins x y
  have h1 : ∀ i b, ((if x i b = 0 then 2 * w else w) + (if y i b = 1 then 2 * w else w)) = 2 * w + w * ((if x i b = 0 then 1 else 0) + (if y i b = 1 then 1 else 0)) := by
    intro i b; split_ifs <;> ring
  rw [Finset.card_filter, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]
  ring
