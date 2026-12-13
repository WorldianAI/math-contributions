/-
  OpenGoat P vs NP hub - task e38cfbc7230d
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 08:06 (UTC+2)
-/
import Mathlib

theorem OG.Scfe51f446a3411ec52c1dcfafd0ae126 : let f := fun (a : ℤ) (x : Fin 3 → ℤ) (i : Fin 3) => if a = 1 then (if i = 2 then 0 else x i) else (if i = 0 then 0 else x i); let e : Fin 3 → ℤ := fun _ => 1; let y := f 1 e; ∀ a b c d : ℤ, let u := fun i => b * f 0 e i - a * y i; let v := fun i => d * f 0 y i - c * f 1 y i; b ≠ 0 → c ≠ 0 → ∀ (p : Fin 3 → ℤ) (s t : ℤ), (∀ k, u k = s * p k) → (∀ k, v k = t * p k) → False := by
  dsimp only
  intro a b c d hb hc p s t hu hv
  have h2u : b = s * p 2 := by have := hu 2; simpa using this
  have h2v : 0 = t * p 2 := by have := hv 2; simpa using this
  have h0v : -c = t * p 0 := by have := hv 0; simpa using this
  have hp2 : p 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at h2u
    exact hb h2u
  have ht : t = 0 := by
    rcases mul_eq_zero.mp h2v.symm with h | h
    · exact h
    · exact absurd h hp2
  rw [ht, zero_mul] at h0v
  exact hc (by linarith)
