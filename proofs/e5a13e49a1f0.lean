/-
  OpenGoat P vs NP hub - task e5a13e49a1f0
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 03:49 (UTC+2)
-/
import Mathlib

theorem OG.Se9462d5f314889f4305a5c1eef07788e : let HasROABP : (n w : ℕ) → MvPolynomial (Fin n) (ZMod 3) → Prop := fun n w p ↦ ∃ M : Fin n → Matrix (Fin (w + 1)) (Fin (w + 1)) (Polynomial (ZMod 3)), p = (List.ofFn fun i ↦ (M i).map (fun q ↦ Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)) q)).prod 0 0; ∀ (n : ℕ) (i : Fin n), HasROABP n 0 (MvPolynomial.X i ^ 3 - 1) := by
  intro HasROABP n i
  show ∃ M : Fin n → Matrix (Fin (0 + 1)) (Fin (0 + 1)) (Polynomial (ZMod 3)), _
  refine ⟨fun j => Matrix.scalar (Fin (0 + 1)) (if j = i then (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 3)) else 1), ?_⟩
  have key : ∀ j : Fin n, ((Matrix.scalar (Fin (0 + 1)) (if j = i then (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 3)) else 1)).map (fun q => Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 3)) q)) = Matrix.scalar (Fin (0 + 1)) (if j = i then (MvPolynomial.X i ^ 3 - 1 : MvPolynomial (Fin n) (ZMod 3)) else 1) := by
    intro j
    ext a b
    fin_cases a; fin_cases b
    split_ifs with h
    · subst h; simp
    · simp
  simp only [key]
  rw [show (List.ofFn fun j => Matrix.scalar (Fin (0 + 1)) (if j = i then (MvPolynomial.X i ^ 3 - 1 : MvPolynomial (Fin n) (ZMod 3)) else 1)) = (List.ofFn fun j => (if j = i then (MvPolynomial.X i ^ 3 - 1 : MvPolynomial (Fin n) (ZMod 3)) else 1)).map (Matrix.scalar (Fin (0 + 1))) by simp [List.map_ofFn, Function.comp_def]]
  rw [← map_list_prod, List.prod_ofFn, Finset.prod_ite_eq' Finset.univ i]
  simp
