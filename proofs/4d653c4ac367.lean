/-
  OpenGoat P vs NP hub - task 4d653c4ac367
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 01:19 (UTC+2)
-/
import Mathlib

theorem OG.S32c59efc3fa04af10f1d2266175f45af : let A : Finset (Fin 25) := {0,1,5,6,13,23}; let B : Finset (Fin 25) := {1,5,10,19}; ∀ O : Finset (Fin 25), Disjoint O A → ¬Disjoint O B → (10 : Fin 25) ∉ O → (19 : Fin 25) ∈ O := by
  intro A B O hA hB h10
  obtain ⟨b, hbO, hbB⟩ := Finset.not_disjoint_iff.1 hB
  have hbA : b ∉ A := Finset.disjoint_left.1 hA hbO
  simp only [B, A, Finset.mem_insert, Finset.mem_singleton] at hbB hbA
  rcases hbB with rfl | rfl | rfl | rfl
  · exact absurd (Or.inr (Or.inl rfl)) hbA
  · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hbA
  · exact absurd hbO h10
  · exact hbO
