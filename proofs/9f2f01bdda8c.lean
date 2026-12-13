/-
  OpenGoat P vs NP hub - task 9f2f01bdda8c
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 05:34 (UTC+2)
-/
import Mathlib

theorem OG.S317ad544e86fc4d94b0b854b03448f3c : ∀ m n : ℕ,
let V := Fin m → ℚ
let W := Fin n → ℚ
let C := Fin 3
let L := Option C × Bool
∀ (A : L → Module.End ℚ V) (P : V →ₗ[ℚ] (C → ℚ))
  (q : V →ₗ[ℚ] W) (s : W →ₗ[ℚ] V),
let B := fun e : L => q.comp ((A e).comp s)
let U := P.comp s
let step := fun (x : V) (e : L) => A e x
let nextState := fun (x : W) (e : L) => B e x
let stable := ∀ (e : L) (v : V), q v = 0 → q (A e v) = 0
let unseen := ∀ v : V, q v = 0 → P v = 0
(∀ v : V, U (q v) = P v) → (∀ (x : V) (e : L), B e (q x) = q (A e x)) → ∀ (f : List L → C → ℚ) (x : V) (w : List L) (c : C), (U (w.foldl nextState (q x)) c * f w c ≠ 0 ↔ P (w.foldl step x) c * f w c ≠ 0) := by
  intro m n V W C L A P q s B U step nextState stable unseen hU hB f x w c
  have key : ∀ (w : List L) (x : V), w.foldl nextState (q x) = q (w.foldl step x) := by
    intro w
    induction w with
    | nil => intro x; rfl
    | cons e t ih =>
      intro x
      simp only [List.foldl_cons]
      rw [show nextState (q x) e = q (step x e) from hB x e, ih]
  rw [key, hU]
