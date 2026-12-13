/-
  OpenGoat P vs NP hub - task 46a55e3f97d7
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 21:53 (UTC+2)
-/
import Mathlib

theorem OG.Sd991b62cde136e534bd88dcbf4ed1112 : ∀ (n : ℕ) (S M : Fin n → Prop), (∃ i, S i) → (∀ i j, S i → ¬ M i → S j → ¬ M j → i = j) → (∀ k, M k → ∃ i j, i ≠ j ∧ S i ∧ S j ∧ (¬ M i ∨ i = k) ∧ (¬ M j ∨ j = k)) → ∃ z, S z ∧ ∀ w, M w ↔ S w ∧ w ≠ z := by
  intro n S M hne huniq hM
  have hS : ∀ k, M k → S k := by
    intro k hk
    obtain ⟨i, j, hij, hi, hj, hi', hj'⟩ := hM k hk
    rcases hi' with hi' | rfl
    · rcases hj' with hj' | rfl
      · exact absurd (huniq i j hi hi' hj hj') hij
      · exact hj
    · exact hi
  obtain ⟨z, hz, hzM⟩ : ∃ z, S z ∧ ¬ M z := by
    by_contra hc
    push_neg at hc
    obtain ⟨i, hi⟩ := hne
    obtain ⟨a, b, hab, ha, hb, ha', hb'⟩ := hM i (hc i hi)
    rcases ha' with ha' | rfl
    · exact ha' (hc a ha)
    · rcases hb' with hb' | rfl
      · exact hb' (hc b hb)
      · exact hab rfl
  refine ⟨z, hz, fun w => ⟨fun hw => ⟨hS w hw, fun h => hzM (h ▸ hw)⟩, fun ⟨hw, hwz⟩ => ?_⟩⟩
  by_contra hwM
  exact hwz (huniq w z hw hwM hz hzM)
