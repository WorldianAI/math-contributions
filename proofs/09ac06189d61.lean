/-
  OpenGoat P vs NP hub - task 09ac06189d61
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:03 (UTC+2)
-/
import Mathlib

theorem OG.S5a3e70f047905dbd4e257069374170e9 : ∀ (w : List (Fin 4)) (b : ℤ) (p : Fin 3 → ℤ),
  let A := fun t : Fin 3 => ∀ l ∈ w, l = t.succ
  (∀ t, b + p t ≠ 0 ↔ A t) ↔
  ((w = [] → ∀ t, b + p t ≠ 0) ∧
   (w ≠ [] → (∃ r, ¬ A r ∧ b + p r = 0) ∧
     ∀ i j, i ≠ j → (p i ≠ p j ↔ (A i ∧ ¬ A j) ∨ (A j ∧ ¬ A i)))) := by
  intro w b p A
  have uniq : w ≠ [] → ∀ i j, A i → A j → i = j := by
    intro hw i j hi hj
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil w hw
    exact Fin.succ_inj.mp ((hi l hl).symm.trans (hj l hl))
  constructor
  · intro H
    refine ⟨fun hw t => (H t).mpr (by intro l hl; rw [hw] at hl; simp at hl), fun hw => ⟨?_, ?_⟩⟩
    · by_contra hc
      push_neg at hc
      have h0 : A 0 := by by_contra h; exact h ((H 0).mp (hc 0 h))
      have h1 : A 1 := by by_contra h; exact h ((H 1).mp (hc 1 h))
      exact absurd (uniq hw 0 1 h0 h1) (by decide)
    · intro i j hij
      constructor
      · intro hne
        by_cases hi : A i
        · left; exact ⟨hi, fun hj => hij (uniq hw i j hi hj)⟩
        · by_cases hj : A j
          · right; exact ⟨hj, hi⟩
          · exfalso
            have a := not_not.mp (mt (H i).mp hi)
            have c := not_not.mp (mt (H j).mp hj)
            exact hne (by linarith)
      · rintro (⟨hi, hj⟩ | ⟨hj, hi⟩) heq
        · exact (H i).mpr hi (by rw [heq]; exact not_not.mp (mt (H j).mp hj))
        · exact (H j).mpr hj (by rw [← heq]; exact not_not.mp (mt (H i).mp hi))
  · rintro ⟨h1, h2⟩ t
    by_cases hw : w = []
    · have hA : A t := by intro l hl; rw [hw] at hl; simp at hl
      exact ⟨fun _ => hA, fun _ => h1 hw t⟩
    · obtain ⟨⟨r, hr, hr0⟩, hx⟩ := h2 hw
      constructor
      · intro hne
        by_contra hA
        by_cases htr : t = r
        · subst htr; exact hne hr0
        · have e : p t = p r := by
            by_contra h
            rcases (hx t r htr).mp h with ⟨h', _⟩ | ⟨h', _⟩
            · exact hA h'
            · exact hr h'
          exact hne (by rw [e]; exact hr0)
      · intro hA
        have htr : t ≠ r := by rintro rfl; exact hr hA
        have hne := (hx t r htr).mpr (Or.inl ⟨hA, hr⟩)
        intro h0; exact hne (by linarith)
