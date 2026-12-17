/-
  OpenGoat P vs NP hub - task 13251f9ad231
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 13:24 (UTC+2)
-/
import Mathlib

theorem OG.S2115566dc737261c47f35d8641a8cd69 : ∀ (n c : ℕ) (k : Fin c → ℕ), 1 ≤ c → (∀ i : Fin c, 2 ≤ k i) → (Finset.univ : Finset (Fin c)).sum (fun i => k i - 1) + 1 = n → (Finset.univ : Finset (Fin c)).sum (fun i => k i - 2) + c + 1 = n ∧ ((Finset.univ : Finset (Fin c)).sum (fun i => k i - 2) + 2 = n ↔ c = 1) := by
  intro n c k hc hk hn
  have e : (Finset.univ : Finset (Fin c)).sum (fun i => k i - 1) = (Finset.univ : Finset (Fin c)).sum (fun i => k i - 2) + c := by
    have h : ∀ i ∈ (Finset.univ : Finset (Fin c)), k i - 1 = (k i - 2) + 1 := fun i _ => by have := hk i; omega
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
    simp
  constructor
  · omega
  · constructor <;> intro h <;> omega
