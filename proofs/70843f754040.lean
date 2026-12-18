/-
  OpenGoat P vs NP hub - task 70843f754040
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 06:45 (UTC+2)
-/
import Mathlib

theorem OG.S83c635dd0106fc529e1472da0fa48f40 : let HasROABP : (n w : ℕ) → MvPolynomial (Fin n) (ZMod 3) → Prop := fun n w p ↦ ∃ M : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial (ZMod 3)), p = (List.ofFn fun i ↦ (M i).map (fun q ↦ Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) q)).prod 0 0; ∀ (n w : ℕ) (p : MvPolynomial (Fin n) (ZMod 3)) (k : Fin n) (a : ZMod 3), HasROABP n w p → HasROABP n w (MvPolynomial.aeval (Function.update MvPolynomial.X k (MvPolynomial.C a)) p) := by
  intro HasROABP n w p k a hp
  obtain ⟨M, hM⟩ := hp
  refine ⟨fun i => if i = k then (M i).map (fun q => Polynomial.C (q.eval a)) else M i, ?_⟩
  rw [hM]
  set φ := MvPolynomial.aeval (R := ZMod 3) (Function.update MvPolynomial.X k (MvPolynomial.C a) : Fin n → MvPolynomial (Fin n) (ZMod 3)) with hφ
  have hL : ∀ L : List (Matrix (Fin (w + 1)) (Fin (w + 1)) (MvPolynomial (Fin n) (ZMod 3))),
      φ (L.prod 0 0) = (L.map (fun A => A.map φ)).prod 0 0 := by
    intro L
    have := map_list_prod (φ.toRingHom.mapMatrix (m := Fin (w + 1))) L
    have h2 := congrArg (fun A => A 0 0) this
    exact h2
  have hfun : ∀ i : Fin n, (((M i).map fun q => Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) q).map φ) = ((if i = k then (M i).map (fun q => Polynomial.C (q.eval a)) else M i).map fun q => Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) q) := by
    intro i
    ext r s
    simp only [Matrix.map_apply]
    rw [← Polynomial.aeval_algHom_apply, hφ, MvPolynomial.aeval_X]
    by_cases hi : i = k
    · subst hi
      simp only [Function.update_self, if_true, Matrix.map_apply]
      rw [← MvPolynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_C]
      simp [Polynomial.coe_aeval_eq_eval, MvPolynomial.algebraMap_eq]
    · simp only [Function.update_of_ne hi, hi, if_false]
  rw [hL, List.map_ofFn]
  simp only [Function.comp_def, hfun]
