/-
  OpenGoat P vs NP hub - task c0fc0028db83
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:30 (UTC+2)
-/
import Mathlib

theorem OG.S5932d433b2d363db1cbf43b37091624d : ∀ (n b : ℕ) (E : Finset (Fin n)) (f : Fin n → ℕ) (j : Fin n), (Finset.univ.filter fun i : Fin n => i ∈ E ∨ b ≤ f i + (if i = j then 1 else 0)).card = (Finset.univ.filter fun i : Fin n => i ∈ E ∨ b ≤ f i).card + (if j ∉ E ∧ f j + 1 = b then 1 else 0) := by
  intro n b E f j
  have key : (Finset.univ.filter fun i : Fin n => i ∈ E ∨ b ≤ f i + (if i = j then 1 else 0)) =
      (Finset.univ.filter fun i : Fin n => i ∈ E ∨ b ≤ f i) ∪ (if j ∉ E ∧ f j + 1 = b then {j} else ∅) := by
    ext i
    by_cases hij : i = j
    · subst hij
      by_cases hE : i ∈ E <;> by_cases hb : f i + 1 = b <;> simp [hE, hb] <;> omega
    · by_cases h2 : j ∉ E ∧ f j + 1 = b <;> simp [hij, h2]
  rw [key]
  by_cases h2 : j ∉ E ∧ f j + 1 = b
  · rw [if_pos h2, if_pos h2, Finset.card_union_of_disjoint]
    · simp
    · obtain ⟨hE, hb⟩ := h2
      rw [Finset.disjoint_singleton_right]; simp [hE]; omega
  · rw [if_neg h2, if_neg h2]; simp
