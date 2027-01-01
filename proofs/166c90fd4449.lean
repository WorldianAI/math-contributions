/-
  OpenGoat P vs NP hub - task 166c90fd4449
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 08:00 (UTC+2)
-/
import Mathlib

theorem OG.S81cd4acce03789364adaab55372e0a03 : ∀ (V : Type) [DecidableEq V] (N : V → Finset V) (R : Finset V) (p : ℕ → V) (d : ℕ), (∀ i ≤ d, ∀ j ≤ d, p i = p j → i = j) → (∀ i ≤ d, p i ∈ R) → (∀ i < d, p (i+1) ∈ N (p i)) → (∀ x ∈ R, ∀ y ∈ R, x ∈ N y ↔ y ∈ N x) → (N (p 0) ∩ R).card ≤ 1 → (∀ i < d, (N (p i) ∩ R).card ≤ 2) → ∀ i < d, ∀ x ∈ N (p i) ∩ R, x = p (i+1) ∨ (0 < i ∧ x = p (i-1)) := by
  intro V _ N R p d hinj hR hN hsym h0 h2 i hi x hx
  have hnext : p (i+1) ∈ N (p i) ∩ R := Finset.mem_inter.2 ⟨hN i hi, hR _ (by omega)⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · left
    exact Finset.card_le_one.1 h0 x hx _ hnext
  · by_cases hx1 : x = p (i+1)
    · exact Or.inl hx1
    · right; refine ⟨hpos, ?_⟩
      by_contra hx2
      have hprev : p (i-1) ∈ N (p i) ∩ R := by
        refine Finset.mem_inter.2 ⟨?_, hR _ (by omega)⟩
        have h := hN (i-1) (by omega)
        rw [show i - 1 + 1 = i by omega] at h
        exact (hsym _ (hR _ (by omega)) _ (hR _ (by omega))).1 h
      have hne : p (i+1) ≠ p (i-1) := fun h => by
        have := hinj _ (by omega) _ (by omega) h; omega
      have hsub : ({x, p (i+1), p (i-1)} : Finset V) ⊆ N (p i) ∩ R := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hx
        · exact hnext
        · exact hprev
      have hc : ({x, p (i+1), p (i-1)} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx1, hx2]), Finset.card_pair hne]
      have := Finset.card_le_card hsub
      have := h2 i hi
      omega
