/-
  OpenGoat P vs NP hub - task e52f5c8c1a01
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 06:06 (UTC+2)
-/
import Mathlib

theorem OG.S79667d8862d250dca5beb0cfba43fd9a : let HasROABP : (n w : ℕ) → MvPolynomial (Fin n) (ZMod 3) → Prop := fun n w p ↦ ∃ M : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial (ZMod 3)), p = (List.ofFn fun i ↦ (M i).map (fun q ↦ Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) q)).prod 0 0; ∀ (n w : ℕ) (c : ZMod 3) (p : MvPolynomial (Fin n) (ZMod 3)), 0 < n → HasROABP n w p → HasROABP n w (MvPolynomial.C c * p) := by
  intro HasROABP n w c p hn hp
  obtain ⟨M, hM⟩ := hp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun i => if i = 0 then (Polynomial.C c) • M i else M i, ?_⟩
  rw [hM]
  simp only [List.ofFn_succ, List.prod_cons, Fin.succ_ne_zero, ite_true, ite_false]
  have hmap : (((Polynomial.C c) • M 0).map (fun q => Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) (ZMod 3)) q)) = (MvPolynomial.C c : MvPolynomial (Fin (k + 1)) (ZMod 3)) • (M 0).map (fun q => Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin (k + 1)) (ZMod 3)) q) := by
    ext a b
    simp [Matrix.map_apply, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [hmap, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
