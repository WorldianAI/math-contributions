/-
  OpenGoat P vs NP hub - task 881beee6b8aa
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 22:39 (UTC+2)
-/
import Mathlib

theorem OG.Sfa7d127bb20dc6d85b81e2ffc97f2bfd : ∀ (R S : Fin 5 → Finset (Fin 5)) (I : Finset (Fin 5)), (∀ i ∈ I, ∀ j ∈ I, R i = R j) → (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≠ j → i ≠ k → j ≠ k → ∃ x ∈ R i, ∃ y ∈ S i, ¬(x ∈ R j ∧ y ∈ S j) ∧ ¬(x ∈ R k ∧ y ∈ S k)) → ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≠ j → i ≠ k → j ≠ k → ¬ S i ⊆ S j ∪ S k := by
  intro R S I hR h i hi j hj k hk hij hik hjk hsub
  obtain ⟨x, hx, y, hy, h1, h2⟩ := h i hi j hj k hk hij hik hjk
  have hxj : x ∈ R j := by rw [← hR i hi j hj]; exact hx
  have hxk : x ∈ R k := by rw [← hR i hi k hk]; exact hx
  rcases Finset.mem_union.1 (hsub hy) with h3 | h3
  · exact h1 ⟨hxj, h3⟩
  · exact h2 ⟨hxk, h3⟩
