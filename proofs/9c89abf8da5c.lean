/-
  OpenGoat P vs NP hub - task 9c89abf8da5c
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 18:12 (UTC+2)
-/
import Mathlib

theorem OG.S3af4809493b63a1344d4e62877d8c9f8 : let E : List (ℕ × ℕ) := [(0,1),(0,4),(0,6),(0,9),(1,2),(1,5),(1,7),(2,3),(2,6),(2,8),(3,4),(3,7),(3,9),(4,5),(4,8),(5,10),(5,11),(6,10),(6,11),(7,8),(7,11),(8,10),(9,10),(9,11)]; let ch : ℕ → ℕ → Bool := fun a b => or (E.contains (a, b)) (E.contains (b, a)); ∀ c : Fin 12 → Fin 3, ∃ a b : Fin 12, ch a.val b.val = true ∧ c a = c b := by
  intro E ch c
  by_contra hc
  push_neg at hc
  have key : ∀ a0 : Fin 3, ∀ a1 : Fin 3, a1 ≠ a0 → ∀ a2 : Fin 3, a2 ≠ a1 → ∀ a6 : Fin 3, a6 ≠ a0 → a6 ≠ a2 → ∀ a3 : Fin 3, a3 ≠ a2 → ∀ a4 : Fin 3, a4 ≠ a0 → a4 ≠ a3 → ∀ a5 : Fin 3, a5 ≠ a1 → a5 ≠ a4 → ∀ a7 : Fin 3, a7 ≠ a1 → a7 ≠ a3 → ∀ a8 : Fin 3, a8 ≠ a2 → a8 ≠ a4 → a8 ≠ a7 → ∀ a10 : Fin 3, a10 ≠ a6 → a10 ≠ a5 → a10 ≠ a8 → ∀ a9 : Fin 3, a9 ≠ a0 → a9 ≠ a3 → a9 ≠ a10 → ∀ a11 : Fin 3, a11 ≠ a6 → a11 ≠ a5 → a11 ≠ a7 → a11 ≠ a9 → False := by
    set_option synthInstance.maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
    set_option synthInstance.maxSize 100000 in
    decide
  have ne : ∀ i j : Fin 12, ch i.val j.val = true → c i ≠ c j := fun i j h => hc i j h
  exact key (c 0) (c 1) (ne 1 0 (by decide)) (c 2) (ne 2 1 (by decide)) (c 6) (ne 6 0 (by decide)) (ne 6 2 (by decide)) (c 3) (ne 3 2 (by decide)) (c 4) (ne 4 0 (by decide)) (ne 4 3 (by decide)) (c 5) (ne 5 1 (by decide)) (ne 5 4 (by decide)) (c 7) (ne 7 1 (by decide)) (ne 7 3 (by decide)) (c 8) (ne 8 2 (by decide)) (ne 8 4 (by decide)) (ne 8 7 (by decide)) (c 10) (ne 10 6 (by decide)) (ne 10 5 (by decide)) (ne 10 8 (by decide)) (c 9) (ne 9 0 (by decide)) (ne 9 3 (by decide)) (ne 9 10 (by decide)) (c 11) (ne 11 6 (by decide)) (ne 11 5 (by decide)) (ne 11 7 (by decide)) (ne 11 9 (by decide))
