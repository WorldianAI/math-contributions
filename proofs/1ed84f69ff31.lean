/-
  OpenGoat P vs NP hub - task 1ed84f69ff31
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 10:20 (UTC+2)
-/
import Mathlib

theorem OG.S160ba6704ddad31e0de8bfa89308ac22 : ∀ (V : Type) (b : V → ℤ) (d : Fin 4 → V → ℤ), let E := fun (c : ℤ × (Fin 4 → ℤ)) => c.1 • b + Finset.sum Finset.univ (fun j => c.2 j • d j); ∀ (c : (ℤ × (Fin 4 → ℤ))) (a : Fin 4) (t : ℤ), d a = d 0 → E (c.1, fun j => c.2 j + if j = 0 then t else 0) = E c + t • d a := by
  intro V b d E c a t ha
  simp only [E, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [ha]
  abel
