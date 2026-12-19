/-
  OpenGoat P vs NP hub - task 5ad6e054267b
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-19 07:25 (UTC+2)
-/
import Mathlib

theorem OG.S556a999ab88c58bab920fd0ba6597362 : ∀ (m k L : ℕ) (H : Fin m → Fin m → Bool) (f : (Fin k → Fin m) → Fin m) (dir : ℕ → Bool) (u v : Fin k → Fin m), (∀ a b : Fin k → Fin m, (∀ i : Fin k, H (a i) (b i) = true) → H (f a) (f b) = true) → (∀ i : Fin k, ∃ p : ℕ → Fin m, p 0 = u i ∧ p L = v i ∧ ∀ j : ℕ, j + 1 ≤ L → (if dir j = true then H (p j) (p (j + 1)) = true else H (p (j + 1)) (p j) = true)) → ∃ q : ℕ → Fin m, q 0 = f u ∧ q L = f v ∧ ∀ j : ℕ, j + 1 ≤ L → (if dir j = true then H (q j) (q (j + 1)) = true else H (q (j + 1)) (q j) = true) := by
  intro m k L H f dir u v hpol hw
  choose p hp0 hpL hstep using hw
  refine ⟨fun j => f (fun i => p i j), congrArg f (funext hp0), congrArg f (funext hpL), fun j hj => ?_⟩
  by_cases hd : dir j = true
  · rw [if_pos hd]
    apply hpol; intro i
    have := hstep i j hj; rwa [if_pos hd] at this
  · rw [if_neg hd]
    apply hpol; intro i
    have := hstep i j hj; rwa [if_neg hd] at this
