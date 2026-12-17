/-
  OpenGoat P vs NP hub - task fbe059b2fed7
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 12:46 (UTC+2)
-/
import Mathlib

theorem OG.S9f5542b2588dc56f21e64c7a884ba27c : ∀ (n : ℕ) (edge : Fin n → Fin n → Prop) (c d : Fin n → Bool), (∀ i j, edge i j → c i ≠ c j) → (∀ i j, edge i j → d i ≠ d j) → ∀ i j, edge i j → (c i = d i ↔ c j = d j) := by
  intro n edge c d hc hd i j hij
  have h1 := hc i j hij
  have h2 := hd i j hij
  revert h1 h2
  cases c i <;> cases c j <;> cases d i <;> cases d j <;> decide
