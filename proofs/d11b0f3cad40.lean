/-
  OpenGoat P vs NP hub - task d11b0f3cad40
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 05:49 (UTC+2)
-/
import Mathlib

theorem OG.S2b81c357b2862541d9afce27c84f8368 : ∀ m n : ℕ,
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
(∀ w : W, q (s w) = w) → (unseen ↔ ∀ v : V, U (q v) = P v) := by
  intro m n V W C L A P q s B U step nextState stable unseen hqs
  constructor
  · intro h v
    have h0 : q (v - s (q v)) = 0 := by rw [map_sub, hqs, sub_self]
    have := h _ h0
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  · intro h v hv
    have := h v
    rw [← this]
    show P (s (q v)) = 0
    rw [hv, map_zero, map_zero]
