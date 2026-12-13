/-
  OpenGoat P vs NP hub - task de4ce0afc1ff
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:33 (UTC+2)
-/
import Mathlib

theorem OG.S5a393b83831b3c2bdfb3e7125614029e : ∀ (p m n : ℕ) [Fact p.Prime] (f : (Fin m → ZMod p) → Fin m → ZMod p) (g : (Fin n → ZMod p) → Fin n → ZMod p) (u : ℕ → Fin m → ZMod p) (v : ℕ → Fin n → ZMod p), Function.Injective f → Function.Injective g → (∀ i, u (i+1) = f (u i)) → (∀ i, v (i+1) = g (v i)) → ∃ d : ℕ, 0 < d ∧ u d = u 0 ∧ v d = v 0 := by
  intro p m n _ f g u v hf hg hu hv
  have hbf : Function.Bijective f := ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  have hbg : Function.Bijective g := ⟨hg, Finite.injective_iff_surjective.mp hg⟩
  let σ : Equiv.Perm (Fin m → ZMod p) := Equiv.ofBijective f hbf
  let τ : Equiv.Perm (Fin n → ZMod p) := Equiv.ofBijective g hbg
  have hu' : ∀ i, u i = (σ ^ i) (u 0) := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [hu, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
  have hv' : ∀ i, v i = (τ ^ i) (v 0) := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [hv, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
  refine ⟨orderOf σ * orderOf τ, Nat.mul_pos (orderOf_pos σ) (orderOf_pos τ), ?_, ?_⟩
  · rw [hu', pow_mul, pow_orderOf_eq_one, one_pow]; rfl
  · rw [hv', mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]; rfl
