/-
  OpenGoat P vs NP hub - task d55cb2fd018e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 09:36 (UTC+2)
-/
import Mathlib

theorem OG.S39d44e76881439da1ae6fb2df08f0c4a : ∀ boundary : ℕ → ℕ, (∀ block, boundary (block + 1) = 16 * boundary block) → ∀ block, boundary block = 2 ^ (4 * block) * boundary 0 := by
  intro f hf block
  induction block with
  | zero => simp
  | succ k ih => rw [hf, ih, show 4 * (k+1) = 4*k + 4 by ring, pow_add]; ring
