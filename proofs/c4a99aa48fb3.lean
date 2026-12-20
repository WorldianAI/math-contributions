/-
  OpenGoat P vs NP hub - task c4a99aa48fb3
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-19 23:34 (UTC+2)
-/
import Mathlib

theorem OG.S04ed95d334ce83627a21928be7e527a1 : ∀ (n m k : ℕ) (tiles : Fin (n * m) → Fin 4 → Fin k) (σ : Fin n × Fin m ≃ Fin (n * m)) (ρ : Fin n × Fin m → Fin 4), (∀ (i i2 : Fin n) (j : Fin m), i2.val = i.val + 1 → tiles (σ (i, j)) ((2 : Fin 4) - ρ (i, j)) = tiles (σ (i2, j)) ((0 : Fin 4) - ρ (i2, j))) → (∀ (i : Fin n) (j j2 : Fin m), j2.val = j.val + 1 → tiles (σ (i, j)) ((1 : Fin 4) - ρ (i, j)) = tiles (σ (i, j2)) ((3 : Fin 4) - ρ (i, j2))) → ∀ (i : Fin n) (j : Fin m), let P := fun d : Fin 4 ↦ ∀ (t : Fin (n * m)) (s : Fin 4), tiles t s = tiles (σ (i,j)) d → t = σ (i,j); (P (0 - ρ (i,j)) → i.val = 0) ∧ (P (2 - ρ (i,j)) → i.val + 1 = n) := by
  intro n m k tiles σ ρ hV hH i j P
  have L0 : ∀ d, d + ρ (i, j) = 0 → P d → i.val = 0 := by
    intro d hd hP; by_contra hi
    have hd' : d = 0 - ρ (i, j) := eq_sub_of_add_eq hd
    subst hd'
    have := hP (σ (⟨i.val - 1, by omega⟩, j)) (2 - ρ (⟨i.val - 1, by omega⟩, j))
      (by exact hV ⟨i.val - 1, by omega⟩ i j (by simp; omega))
    have := congrArg (fun p => p.1.val) (σ.injective this)
    simp at this; omega
  have L2 : ∀ d, d + ρ (i, j) = 2 → P d → i.val + 1 = n := by
    intro d hd hP; by_contra hi
    have hd' : d = 2 - ρ (i, j) := eq_sub_of_add_eq hd
    subst hd'
    have := hP (σ (⟨i.val + 1, by omega⟩, j)) (0 - ρ (⟨i.val + 1, by omega⟩, j))
      (by exact (hV i ⟨i.val + 1, by omega⟩ j rfl).symm)
    have := congrArg (fun p => p.1.val) (σ.injective this)
    simp at this
  have L1 : ∀ d, d + ρ (i, j) = 1 → P d → j.val + 1 = m := by
    intro d hd hP; by_contra hj
    have hd' : d = 1 - ρ (i, j) := eq_sub_of_add_eq hd
    subst hd'
    have := hP (σ (i, ⟨j.val + 1, by omega⟩)) (3 - ρ (i, ⟨j.val + 1, by omega⟩))
      (by exact (hH i j ⟨j.val + 1, by omega⟩ rfl).symm)
    have := congrArg (fun p => p.2.val) (σ.injective this)
    simp at this
  have L3 : ∀ d, d + ρ (i, j) = 3 → P d → j.val = 0 := by
    intro d hd hP; by_contra hj
    have hd' : d = 3 - ρ (i, j) := eq_sub_of_add_eq hd
    subst hd'
    have := hP (σ (i, ⟨j.val - 1, by omega⟩)) (1 - ρ (i, ⟨j.val - 1, by omega⟩))
      (by exact hH i ⟨j.val - 1, by omega⟩ j (by simp; omega))
    have := congrArg (fun p => p.2.val) (σ.injective this)
    simp at this; omega
  exact ⟨L0 _ (sub_add_cancel _ _), L2 _ (sub_add_cancel _ _)⟩
