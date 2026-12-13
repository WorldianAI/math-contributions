/-
  OpenGoat P vs NP hub - task 1373bb826c38
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 21:30 (UTC+2)
-/
import Mathlib

theorem OG.S7fb916da48219023950b3507db988943 : ∀ (r t : ℕ) (I : Finset (Fin r)) (W : Finset (Finset (Fin r))), (∀ A ⊆ I, A.card = t → A ∈ W) → (I.powerset.filter (fun A => A.card = t)).card ≤ (W.filter (fun A => A ⊆ I)).card := by
  intro r t I W h
  apply Finset.card_le_card
  intro A hA
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  exact ⟨h A hA.1 hA.2, hA.1⟩
