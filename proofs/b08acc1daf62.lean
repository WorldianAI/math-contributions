/-
  OpenGoat P vs NP hub - task b08acc1daf62
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 05:05 (UTC+2)
-/
import Mathlib

theorem OG.S9199a7ad4248af17de7e5c99fcd7fa21 : ∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (a : Fin n × Fin n) (d : ℕ), (∀ i, (∑ b ∈ E, if b.1 = i then 1 else 0) ≤ d) → (∀ j, (∑ b ∈ E, if b.2 = j then 1 else 0) ≤ d) → (∑ b ∈ E, if (b.1,a.2) ∈ E then 1 else 0) ≤ d^2 := by
  intro n E a d hrow hcol
  classical
  have h1 : (∑ b ∈ E, if (b.1, a.2) ∈ E then 1 else 0) = ∑ i, (if (i, a.2) ∈ E then 1 else 0) * (∑ b ∈ E, if b.1 = i then 1 else 0) := by
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single b.1]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have h2 : (∑ i : Fin n, if (i, a.2) ∈ E then 1 else 0) ≤ d := by
    have e : ∀ i : Fin n, (if (i, a.2) ∈ E then 1 else 0 : ℕ) = ∑ b ∈ E, if b = (i, a.2) then 1 else 0 := by
      intro i
      rw [Finset.sum_ite_eq']
    calc (∑ i : Fin n, if (i, a.2) ∈ E then 1 else 0) = ∑ b ∈ E, if b.2 = a.2 then 1 else 0 := by
          rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_eq_single b.1]
          · by_cases hb : b.2 = a.2 <;> simp [hb, Prod.ext_iff]
          · intro i _ hi
            simp [Prod.ext_iff, Ne.symm hi]
          · simp
      _ ≤ d := hcol a.2
  rw [h1]
  calc ∑ i, (if (i, a.2) ∈ E then 1 else 0) * (∑ b ∈ E, if b.1 = i then 1 else 0)
        ≤ ∑ i, (if (i, a.2) ∈ E then 1 else 0) * d := by
          gcongr with i
          exact hrow i
    _ = (∑ i, if (i, a.2) ∈ E then 1 else 0) * d := by rw [Finset.sum_mul]
    _ ≤ d * d := Nat.mul_le_mul_right d h2
    _ = d ^ 2 := by ring
