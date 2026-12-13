/-
  OpenGoat P vs NP hub - task 3f50fb4bcc6b
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 07:48 (UTC+2)
-/
import Mathlib

theorem OG.Sad16a0eafec055a43ea124a7c91b23c6 : ∀ (x : ℤ) (v s : ℕ → ℤ), s 0 = x → (∀ i, v i = s i) → (∀ i, s (i+1) = s i + v i) → ∀ i, v i = 2^i*x := by
  intro x v s h0 hv hs i
  have key : ∀ i, s i = 2^i * x := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ k ih => rw [hs, hv, ih, pow_succ]; ring
  rw [hv, key]
