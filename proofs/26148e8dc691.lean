/-
  OpenGoat P vs NP hub - task 26148e8dc691
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 17:49 (UTC+2)
-/
import Mathlib

theorem OG.S0701de5e813ac222c4d256b74328094c : ∀ n : ℕ, let V := Fin n → ℤ; ∀ (D K : Module.End ℤ V) (s b : V) (t p : V →ₗ[ℤ] ℤ), (∀ z : V, K z = D z - p z • b) → let run := fun (i : ℕ) (z : V) => (D ^ i) z; let read := fun (i : ℕ) (z : V) => t (run i z); let hit := fun (i : ℕ) (z : V) => p (run i z); let A := fun i : ℕ => read i s; let U := fun i : ℕ => hit i s; let Vt := fun j : ℕ => read j b; let H := fun j : ℕ => hit j b; let one := fun i j : ℕ => read j (K (run i s)); ∀ j : ℕ, (∀ i, one i j = 0 ∧ one i (j+1) = 0) → ∀ i, A (i+1+j+1) * A (j+1) = A (i+1+j) * A (j+2) := by
  intro n V D K s b t p hK run read hit A U Vt H one j h i
  have key : ∀ i j, one i j = A (i+1+j) - U i * Vt j := by
    intro i j
    have e : (D^(i+1+j)) s = (D^j) (D ((D^i) s)) := by
      rw [show i+1+j = j+1+i by ring, pow_add, pow_add, pow_one]; rfl
    simp only [one, read, run, A, U, Vt, hit]
    rw [e, hK, map_sub, map_smul, map_sub, map_smul, smul_eq_mul]
  have a1 := (h i).1
  have a2 := (h i).2
  have b1 := (h 0).1
  have b2 := (h 0).2
  rw [key] at a1 a2 b1 b2
  have e1 : A (i+1+j+1) = U i * Vt (j+1) := by rw [show i+1+j+1 = i+1+(j+1) by ring]; linarith
  have e2 : A (i+1+j) = U i * Vt j := by linarith
  have e3 : A (j+1) = U 0 * Vt j := by rw [show j+1 = 0+1+j by ring]; linarith
  have e4 : A (j+2) = U 0 * Vt (j+1) := by rw [show j+2 = 0+1+(j+1) by ring]; linarith
  rw [e1, e2, e3, e4]; ring
