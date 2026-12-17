/-
  OpenGoat P vs NP hub - task e0db9c3afe5a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 15:53 (UTC+2)
-/
import Mathlib

theorem OG.Se14b9a2376410f52ee986bdc22b77747 : ∀ (m : ℕ) (F G : Finset (Fin m) → ℤ), (∀ x, F x * G x = 2^x.card) → (∀ x, -128 ≤ F x ∧ F x ≤ 128) → ∀ S : Finset (Finset (Fin m)), (∀ x, x ∈ S ↔ ∃ k : ℤ, G x = 2*k+1) → ∀ x ∈ S, x.card ≤ 7 := by
  intro m F G hFG hF S hS x hx
  obtain ⟨k, hk⟩ := (hS x).1 hx
  have h := hFG x
  rw [hk] at h
  have key : ∀ (w : ℕ) (f k : ℤ), f * (2*k+1) = 2^w → f = 2^w ∨ f = -(2^w) := by
    intro w f k h
    have hd : (2*k+1).natAbs ∣ 2^w := by
      have h1 : (2*k+1) ∣ (2:ℤ)^w := ⟨f, by rw [← h]; ring⟩
      have h2 := Int.natAbs_dvd_natAbs.2 h1
      simpa [Int.natAbs_pow] using h2
    obtain ⟨m, _, hm2⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    rcases m with _ | m
    · rw [pow_zero] at hm2
      rcases Int.natAbs_eq_iff.1 hm2 with h1 | h1
      · rw [h1] at h; left; push_cast at h; linarith
      · rw [h1] at h; right; push_cast at h; linarith
    · exfalso
      have hev : Even (2*k+1).natAbs := by rw [hm2, pow_succ]; exact ⟨2^m, by ring⟩
      rw [Int.natAbs_even] at hev
      obtain ⟨r, hr⟩ := hev
      omega
  have hf := key _ _ _ h
  by_contra hw
  push_neg at hw
  have h8 : (2:ℤ)^8 ≤ 2^x.card := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at h8
  obtain ⟨h1, h2⟩ := hF x
  rcases hf with hf | hf <;> rw [hf] at h1 h2 <;> linarith
