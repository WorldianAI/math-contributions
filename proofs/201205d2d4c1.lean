/-
  OpenGoat P vs NP hub - task 201205d2d4c1
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 22:07 (UTC+2)
-/
import Mathlib

theorem OG.S79fb85b182a303d7c3600f3d5ebac28c : ∀ (count : ℕ) (pool : Finset ℕ) (bad : Fin count → Finset ℕ), 0 < count → (∀ msg ∈ pool, count ≤ 2 * ∑ tape, if msg ∈ bad tape then 1 else 0) → ∃ tape, pool.card ≤ 2 * (pool ∩ bad tape).card := by
  intro count pool bad hc hp
  by_contra h
  push_neg at h
  have hcard : ∀ tape, (pool ∩ bad tape).card = ∑ msg ∈ pool, if msg ∈ bad tape then 1 else 0 := by
    intro tape; rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  have hlt : ∑ tape : Fin count, 2 * (pool ∩ bad tape).card < ∑ _tape : Fin count, pool.card :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hc⟩⟩) (fun t _ => h t)
  have hge : ∑ _msg ∈ pool, count ≤ ∑ msg ∈ pool, 2 * ∑ tape : Fin count, (if msg ∈ bad tape then 1 else 0) := Finset.sum_le_sum hp
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hlt hge
  rw [← Finset.mul_sum, Finset.sum_comm] at hge
  simp only [hcard, ← Finset.mul_sum] at hlt
  nlinarith
