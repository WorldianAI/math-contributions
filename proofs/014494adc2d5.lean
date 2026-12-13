/-
  OpenGoat P vs NP hub - task 014494adc2d5
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 17:29 (UTC+2)
-/
import Mathlib

theorem OG.Sf081611208c6fb36b59e049fdbb3f8d7 : ∀ n : ℕ, let V := Fin n → ℤ; ∀ (D K : Module.End ℤ V) (s b : V) (t p : V →ₗ[ℤ] ℤ), (∀ z : V, K z = D z - p z • b) → let run := fun (i : ℕ) (z : V) => (D ^ i) z; let read := fun (i : ℕ) (z : V) => t (run i z); let hit := fun (i : ℕ) (z : V) => p (run i z); let A := fun i : ℕ => read i s; let U := fun i : ℕ => hit i s; let Vt := fun j : ℕ => read j b; let H := fun j : ℕ => hit j b; let one := fun i j : ℕ => read j (K (run i s)); ∀ (i : ℕ) (T : Set ℕ), T.Nonempty → (∀ j ∈ T, one i j = 0 ∧ A (i+1+j) ≠ 0) → U i ≠ 0 ∧ ∀ j ∈ T, Vt j ≠ 0 := by
  intro n V D K s b t p hK run read hit A U Vt H one i T hT hj
  have key : ∀ j, one i j = A (i+1+j) - U i * Vt j := by
    intro j
    have e : (D^(i+1+j)) s = (D^j) (D ((D^i) s)) := by
      rw [show i+1+j = j+1+i by ring, pow_add, pow_add, pow_one]; rfl
    simp only [one, read, run, A, U, Vt, hit]
    rw [e, hK, map_sub, map_smul, map_sub, map_smul, smul_eq_mul]
  have hU : U i ≠ 0 := by
    obtain ⟨j, hjT⟩ := hT
    intro hu
    have hh := hj j hjT
    rw [key, hu] at hh
    simp at hh
  refine ⟨hU, fun j hjT => ?_⟩
  intro hv
  have hh := hj j hjT
  rw [key, hv] at hh
  simp at hh
