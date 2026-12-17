/-
  OpenGoat P vs NP hub - task ff2c1db2cd7a
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:32 (UTC+2)
-/
import Mathlib

theorem OG.S0eafa024a63fce19aca917a3c0a1f803 : ∀ N : ℕ, 1 ≤ N → ∃ k : ℕ, (k+1)*2^k ≤ N ∧ N < (k+2)*2^(k+1) ∧ ∃ (_e : (Fin k → Bool) ⊕ (Fin k × Fin (2^k)) ≃ Fin ((k+1)*2^k)) (ι : Fin ((k+1)*2^k) → Fin N), ∀ a b, ι a = ι b → a = b := by
  intro N hN
  classical
  have h1 : (Nat.findGreatest (fun k => (k+1)*2^k ≤ N) N + 1) * 2^(Nat.findGreatest (fun k => (k+1)*2^k ≤ N) N) ≤ N :=
    Nat.findGreatest_spec (P := fun k => (k+1)*2^k ≤ N) (m := 0) (Nat.zero_le N) (by simpa using hN)
  generalize hk : Nat.findGreatest (fun k => (k+1)*2^k ≤ N) N = k at h1
  have h2 : N < (k+2)*2^(k+1) := by
    by_contra hc
    push_neg at hc
    have hle : k+1 ≤ N := by
      have : k+2 ≤ (k+2)*2^(k+1) := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have hg := Nat.findGreatest_is_greatest (P := fun k => (k+1)*2^k ≤ N) (k := k+1) (by rw [hk]; omega) hle
    exact hg (by rw [show k+1+1 = k+2 by ring]; exact hc)
  refine ⟨k, h1, h2, Fintype.equivFinOfCardEq ?_, Fin.castLE h1, fun a b h => Fin.castLE_injective h1 h⟩
  simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring
