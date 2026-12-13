/-
  OpenGoat P vs NP hub - task 846e00ad43db
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 05:52 (UTC+2)
-/
import Mathlib

theorem OG.S3f93b0f4f44ad9da63e4400da006ef39 : ∀ m n : ℕ,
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
(∀ w : W, q (s w) = w) → stable → ∀ u : List L, ∃ R : Module.End ℚ W, ∀ v : V, R (q v) = q (u.foldl step v) := by
  intro m n V W C L A P q s B U step nextState stable unseen hqs hst u
  have hB : ∀ (e : L) (v : V), B e (q v) = q (A e v) := by
    intro e v
    have h0 : q (v - s (q v)) = 0 := by rw [map_sub, hqs, sub_self]
    have := hst e _ h0
    rw [map_sub, map_sub, sub_eq_zero] at this
    exact this.symm
  induction u with
  | nil => exact ⟨LinearMap.id, fun v => rfl⟩
  | cons e t ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R.comp (B e), fun v => ?_⟩
    rw [LinearMap.comp_apply, hB e v]
    exact hR (A e v)
