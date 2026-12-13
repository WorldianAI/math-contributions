/-
  OpenGoat P vs NP hub - task 217d6704f0ee
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 05:32 (UTC+2)
-/
import Mathlib

theorem OG.Sdaf57792dcfab411125d79c388b661f4 : ∀ (X : Type) (C D L R W : Finset X) (d : X → X → ℕ) (r s a b : ℕ), (∀ x y z, d x z ≤ d x y + d y z) → (∀ x ∈ C, ∀ z ∈ D, r + s < d x z) → (∀ y ∈ L, y ∈ W ∧ ∃ x ∈ C, d x y ≤ r) → (∀ y ∈ R, y ∈ W ∧ ∃ z ∈ D, d y z ≤ s) → a * C.card ≤ L.card → b * D.card ≤ R.card → 4 * a * b * C.card * D.card ≤ W.card * W.card := by
  intro X C D L R W d r s a b htri hfar hL hR ha hb
  classical
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro y hyL hyR
    obtain ⟨_, x, hx, hxy⟩ := hL y hyL
    obtain ⟨_, z, hz, hyz⟩ := hR y hyR
    have := htri x y z
    have := hfar x hx z hz
    omega
  have hsub : L ∪ R ⊆ W := Finset.union_subset (fun y hy => (hL y hy).1) (fun y hy => (hR y hy).1)
  have hcard : L.card + R.card ≤ W.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have h1 : a * C.card * (b * D.card) ≤ L.card * R.card := Nat.mul_le_mul ha hb
  have h2 : 4 * (L.card * R.card) ≤ (L.card + R.card) * (L.card + R.card) := by
    have : (4:ℤ) * (L.card * R.card) ≤ (L.card + R.card) * (L.card + R.card) := by
      nlinarith [sq_nonneg ((L.card:ℤ) - R.card)]
    exact_mod_cast this
  have h3 : (L.card + R.card) * (L.card + R.card) ≤ W.card * W.card := Nat.mul_le_mul hcard hcard
  calc 4 * a * b * C.card * D.card = 4 * (a * C.card * (b * D.card)) := by ring
    _ ≤ 4 * (L.card * R.card) := Nat.mul_le_mul_left 4 h1
    _ ≤ _ := h2.trans h3
