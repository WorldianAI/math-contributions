/-
  OpenGoat P vs NP hub - task e507dc4672b7
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:57 (UTC+2)
-/
import Mathlib

theorem OG.S679ce6d6f612fbc62f81821869cc41ff : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let act := fun (T : M) (v : V) i => ∑ j : I, T i j * v j
∀ (R N : M) (x : V) (F : V →ₗ[ℤ] ℤ),
  let clean := act R (act R (act R x))
  let dirty : I → V := ![act R (act R (act N x)), act R (act N (act R x)), act N (act R (act R x))]
  F clean ≠ 0 → (∀ i, F (dirty i) = 0) →
  Matrix.det (Matrix.of dirty) = 0 ∧
    ¬ ∃ a : I → ℤ, ∃ k : ℤ, k ≠ 0 ∧ ∀ j : I, k * clean j = ∑ i : I, a i * dirty i j := by
  intro I V M act R N x F clean dirty hF hd
  constructor
  · rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun j => F (fun k => if j = k then 1 else 0), ?_, ?_⟩
    · intro h0
      apply hF
      rw [LinearMap.pi_apply_eq_sum_univ F clean]
      simp [congrFun h0]
    · funext i
      have := hd i
      rw [LinearMap.pi_apply_eq_sum_univ F (dirty i)] at this
      simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using this
  · rintro ⟨a, k, hk, h⟩
    have e : k • clean = ∑ i, a i • dirty i := by
      funext j; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]; exact h j
    have : k * F clean = 0 := by
      calc k * F clean = F (k • clean) := by rw [LinearMap.map_smul, smul_eq_mul]
        _ = F (∑ i, a i • dirty i) := by rw [e]
        _ = 0 := by
          rw [map_sum]; apply Finset.sum_eq_zero; intro i _; rw [LinearMap.map_smul, hd i, smul_zero]
    exact hF ((mul_eq_zero.mp this).resolve_left hk)
