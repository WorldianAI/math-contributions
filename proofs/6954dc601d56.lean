/-
  OpenGoat P vs NP hub - task 6954dc601d56
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 07:46 (UTC+2)
-/
import Mathlib

theorem OG.S4e207cbb4199ba2fd46c80514bf6e23e : ∀ (V : Finset ℕ) (S : ℕ → Finset ℚ) (E : Finset (ℕ × ℕ)) (L : Finset (ℚ × ℚ × ℚ)), let D := fun t : ℚ ↦ (-t, (1 : ℚ), -(t^2)); let A := fun v : ℕ ↦ (S v).filter fun t ↦ D t ∈ L; let R := fun v : ℕ ↦ (S v).filter fun t ↦ D t ∉ L; let I := fun (l : ℚ × ℚ × ℚ) (q : ℚ × ℚ) ↦ l.1*q.1 + l.2.1*q.2 = l.2.2; let X := fun z : ℚ × ℚ ↦ (z.1 + z.2, z.1 * z.2); let B := fun e : ℕ × ℕ ↦ ((S e.1 ×ˢ S e.2).image X); (∀ q ∈ E.biUnion B, ∃ l ∈ L, I l q) → let C := fun e : ℕ × ℕ ↦ ((R e.1 ×ˢ R e.2).image X); ∀ q ∈ E.biUnion C, ∃ l ∈ L \ ((V.biUnion A).image D), I l q := by
  intro V S E L D A R I X B hB C q hq
  simp only [C, R, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hq
  obtain ⟨e, he, ⟨a, b⟩, ⟨⟨ha, hDa⟩, ⟨hb, hDb⟩⟩, rfl⟩ := hq
  obtain ⟨l, hl, hI⟩ := hB (X (a, b)) (by
    simp only [B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
    exact ⟨e, he, (a, b), ⟨ha, hb⟩, rfl⟩)
  refine ⟨l, Finset.mem_sdiff.2 ⟨hl, fun hm => ?_⟩, hI⟩
  rw [Finset.mem_image] at hm
  obtain ⟨t, -, rfl⟩ := hm
  simp only [I, D, X] at hI
  have : (a - t) * (b - t) = 0 := by linear_combination hI
  rcases mul_eq_zero.1 this with h | h
  · have : t = a := by linarith
    subst this; exact hDa hl
  · have : t = b := by linarith
    subst this; exact hDb hl
