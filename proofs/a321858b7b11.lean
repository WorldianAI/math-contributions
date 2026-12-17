/-
  OpenGoat P vs NP hub - task a321858b7b11
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 07:11 (UTC+2)
-/
import Mathlib

theorem OG.S6eaf7f0f3cc35c583abfa1d685f34610 : ∀ (m k : ℕ) (F : List (List ℕ)) (r : Fin F.length), (∀ j : Fin F.length, m ∈ F.get j ↔ j = r) → ((∃ S : Finset (Fin F.length), S.card ≤ k + 1 ∧ ∀ x : ℕ, x < m + 1 → ∃ j ∈ S, x ∈ F.get j) ↔ ∃ T : Finset (Fin F.length), T.card ≤ k ∧ r ∉ T ∧ ∀ x : ℕ, x < m → x ∉ F.get r → ∃ j ∈ T, x ∈ F.get j) := by
  intro m k F r hm
  classical
  constructor
  · rintro ⟨S, hS, hcov⟩
    obtain ⟨j0, hj0, hmj⟩ := hcov m (by omega)
    have hr : r ∈ S := by rw [← (hm j0).mp hmj]; exact hj0
    refine ⟨S.erase r, ?_, Finset.notMem_erase r S, fun x hx hxr => ?_⟩
    · rw [Finset.card_erase_of_mem hr]; omega
    · obtain ⟨j, hj, hxj⟩ := hcov x (by omega)
      have hjr : j ≠ r := by rintro rfl; exact hxr hxj
      exact ⟨j, Finset.mem_erase.mpr ⟨hjr, hj⟩, hxj⟩
  · rintro ⟨T, hT, hrT, hcov⟩
    refine ⟨insert r T, by rw [Finset.card_insert_of_notMem hrT]; omega, fun x hx => ?_⟩
    by_cases hxr : x ∈ F.get r
    · exact ⟨r, Finset.mem_insert_self r T, hxr⟩
    · have hxm : x < m := by
        rcases Nat.lt_or_ge x m with h | h
        · exact h
        · have : x = m := by omega
          subst this; exact absurd ((hm r).mpr rfl) hxr
      obtain ⟨j, hj, hxj⟩ := hcov x hxm hxr
      exact ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
