/-
  OpenGoat P vs NP hub - task e35b6b61b162
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:21 (UTC+2)
-/
import Mathlib

theorem OG.S271d6e7043cdda3631a12f411cc23ed7 : ∀ (x y z m : ℕ) (L : ℕ → ℕ) (P : Finset ℕ), x ∈ P → y ∈ P → x ≠ y → (∀ i, z < i → i < m → L i ∈ P ∧ L i ≠ x ∧ L i ≠ y) → ∃ Q : Finset ℕ, Q.card+2 ≤ P.card ∧ ∀ i, z < i → i < m → L i ∈ Q := by
  intro x y z m L P hx hy hxy h
  refine ⟨(P.erase x).erase y, ?_, ?_⟩
  · have hy' : y ∈ P.erase x := Finset.mem_erase.mpr ⟨fun e => hxy e.symm, hy⟩
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
    have := Finset.card_le_card (show {x, y} ⊆ P by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
    rw [Finset.card_pair hxy] at this
    omega
  · intro i h1 h2
    obtain ⟨hp, hnx, hny⟩ := h i h1 h2
    exact Finset.mem_erase.mpr ⟨hny, Finset.mem_erase.mpr ⟨hnx, hp⟩⟩
