/-
  OpenGoat P vs NP hub - task 4d8b39fb7cec
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 05:37 (UTC+2)
-/
import Mathlib

theorem OG.S75783a4daaa21802fc8a92ccb57d2245 : ∀ m n : ℕ,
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
let legal := fun u : List L => (u.filter fun e => e.1.isNone).length ≤ 1
∀ x : V, (∀ (u : List L) (e : L), legal (u ++ [e]) → B e (q (u.foldl step x)) = q (A e (u.foldl step x))) → ∀ w : List L, legal w → w.foldl nextState (q x) = q (w.foldl step x) := by
  intro m n V W C L A P q s B U step nextState stable unseen legal x hB w hw
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u e ih =>
    have hu : legal u := by
      have h := hw
      simp only [legal, List.filter_append, List.length_append] at h
      simp only [legal]
      omega
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil, ih hu]
    exact hB u e hw
