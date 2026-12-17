/-
  OpenGoat P vs NP hub - task 1f1b28e90e47
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 13:07 (UTC+2)
-/
import Mathlib

theorem OG.S53edbb834f4487b60106f5f8ea91b1f9 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (m : Fin n → Bool) (u v : Fin n), (∀ w, adj u w = true → adj v w = true) → let cu := ((Finset.univ : Finset (Fin n)).filter (fun w => adj u w = true ∧ m w = true)).card; let cv := ((Finset.univ : Finset (Fin n)).filter (fun w => adj v w = true ∧ m w = true)).card; let diff := ((Finset.univ : Finset (Fin n)).filter (fun w => adj v w = true ∧ adj u w = false)).card; cu ≤ cv ∧ cv ≤ cu + diff ∧ (cv = cu → ∀ w, adj v w = true → adj u w = false → m w = false) ∧ (cv = cu + diff → ∀ w, adj v w = true → adj u w = false → m w = true) := by
  intro n adj m u v hsub
  set Fu := (Finset.univ : Finset (Fin n)).filter (fun w => adj u w = true ∧ m w = true) with hFu
  set Fv := (Finset.univ : Finset (Fin n)).filter (fun w => adj v w = true ∧ m w = true) with hFv
  set D := (Finset.univ : Finset (Fin n)).filter (fun w => adj v w = true ∧ adj u w = false) with hD
  have hsubF : Fu ⊆ Fv := by
    intro w hw
    simp only [hFu, hFv, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hsub w hw.1, hw.2⟩
  have hcov : Fv ⊆ Fu ∪ D := by
    intro w hw
    simp only [hFu, hFv, hD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    by_cases h : adj u w = true
    · exact Or.inl ⟨h, hw.2⟩
    · exact Or.inr ⟨hw.1, by simpa using h⟩
  refine ⟨Finset.card_le_card hsubF, le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _), ?_, ?_⟩
  · intro heq w hv hu
    by_contra hm
    have hmw : m w = true := by simpa using hm
    have hEq : Fu = Fv := Finset.eq_of_subset_of_card_le hsubF heq.le
    have hwv : w ∈ Fv := by simp [hFv, hv, hmw]
    rw [← hEq] at hwv
    simp [hFu, hu] at hwv
  · intro heq w hv hu
    by_contra hm
    have hmw : m w = false := by simpa using hm
    have hwD : w ∈ D := by simp [hD, hv, hu]
    have hcov2 : Fv ⊆ Fu ∪ D.erase w := by
      intro x hx
      have hx' := hx
      simp only [hFv, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      rcases Finset.mem_union.1 (hcov hx) with h | h
      · exact Finset.mem_union_left _ h
      · refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, h⟩)
        rintro rfl
        rw [hmw] at hx'
        simp at hx'
    have h1 := le_trans (Finset.card_le_card hcov2) (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hwD] at h1
    have hpos : 0 < D.card := Finset.card_pos.2 ⟨w, hwD⟩
    omega
