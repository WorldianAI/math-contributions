/-
  OpenGoat P vs NP hub - task a280c9a2b8d7
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 02:58 (UTC+2)
-/
import Mathlib

theorem OG.S820c41a5a204f7ba053a38b1c9d4d6a5 : ∀ w s : Fin 4 → ℕ, (∀ i, 0 < w i → s i = 0) → (∑ i, if s i = 0 then w i else 0) = ∑ i, w i := by
  intro w s h
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hs : s i = 0
  · rw [if_pos hs]
  · rw [if_neg hs]
    by_contra hw
    exact hs (h i (Nat.pos_of_ne_zero (Ne.symm hw)))
