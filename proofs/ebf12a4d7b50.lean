/-
  OpenGoat P vs NP hub - task ebf12a4d7b50
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 08:46 (UTC+2)
-/
import Mathlib

theorem OG.S47cbb917a86b17434e2c0324cb84412a : ∀ (w : List Bool) (n B : ℕ), w.length = n*n → B ≤ (n+1)*(n+1)*(n+1)*n*n → B ≤ (w.length+1)*(w.length+1)*(w.length+1)*w.length := by
  intro w n B hw hB
  rw [hw]
  have h : n + 1 ≤ n * n + 1 := Nat.succ_le_succ (Nat.le_mul_self n)
  calc B ≤ (n+1)*(n+1)*(n+1)*n*n := hB
    _ = (n+1)*(n+1)*(n+1)*(n*n) := by ring
    _ ≤ (n*n+1)*(n*n+1)*(n*n+1)*(n*n) := by gcongr
