/-
  OpenGoat P vs NP hub - task 35431fc70133
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 12:34 (UTC+2)
-/
import Mathlib

theorem OG.Scc042ee97ba87257aed25035be7ab85a : ∀ (k : ℕ) (p q : Fin (k + 1) → ℚ), (Finset.univ : Finset (Fin (k + 1))).sum (fun d => (p d) ^ 2) = (Finset.univ : Finset (Fin (k + 1))).sum (fun d => (q d) ^ 2) → (∀ i : Fin (k + 1), i.1 < k → (Finset.univ : Finset (Fin (k + 1))).sum (fun d => (p d - (if d = i then (1 : ℚ) else 0)) ^ 2) = (Finset.univ : Finset (Fin (k + 1))).sum (fun d => (q d - (if d = i then (1 : ℚ) else 0)) ^ 2)) → (∀ i : Fin (k + 1), i.1 < k → p i = q i) ∧ (p (Fin.last k) = q (Fin.last k) ∨ p (Fin.last k) = - q (Fin.last k)) := by
  intro k p q h1 h2
  have key : ∀ (f : Fin (k + 1) → ℚ) (i : Fin (k + 1)), (Finset.univ : Finset (Fin (k + 1))).sum (fun d => (f d - (if d = i then (1 : ℚ) else 0)) ^ 2) = (Finset.univ : Finset (Fin (k + 1))).sum (fun d => (f d) ^ 2) - 2 * f i + 1 := by
    intro f i
    have hx : ∀ d, (f d - (if d = i then (1 : ℚ) else 0)) ^ 2 = f d ^ 2 + (if d = i then (1 - 2 * f d) else 0) := by
      intro d; split_ifs <;> ring
    simp only [hx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have P1 : ∀ i : Fin (k + 1), i.1 < k → p i = q i := by
    intro i hi
    have := h2 i hi
    rw [key, key] at this
    linarith
  refine ⟨P1, ?_⟩
  have hc : ∀ i : Fin k, p (Fin.castSucc i) = q (Fin.castSucc i) := fun i => P1 _ (by simp)
  have h := h1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
  simp only [hc] at h
  have : p (Fin.last k) ^ 2 = q (Fin.last k) ^ 2 := by linarith
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this
