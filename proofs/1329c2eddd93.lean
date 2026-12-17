/-
  OpenGoat P vs NP hub - task 1329c2eddd93
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 13:35 (UTC+2)
-/
import Mathlib

theorem OG.S255ee0b5f19f963f3d978476c2a49755 : ∀ (a b a2 b2 : Bool), (∃ t w₁ w₂ w₃ : Bool, (if a then (1 : ℕ) else 0) + (if b then 1 else 0) + (if t then 1 else 0) + 2 * (if w₁ then 1 else 0) = 2 ∧ (if t then (1 : ℕ) else 0) + (if b then 1 else 0) + (if a2 then 1 else 0) + 2 * (if w₂ then 1 else 0) = 2 ∧ (if t then (1 : ℕ) else 0) + (if a2 then 1 else 0) + (if b2 then 1 else 0) + 2 * (if w₃ then 1 else 0) = 2) ↔ (a2 = a ∧ b2 = b) := by
  decide
