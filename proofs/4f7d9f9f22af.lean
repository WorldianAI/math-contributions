/-
  OpenGoat P vs NP hub - task 4f7d9f9f22af
  Points: 54
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:26 (UTC+2)
-/
import Mathlib

theorem OG.Sd39667bd6f8cf5add11693b1e07bb076 : ∀ (m e s d : ℕ) (A B : ℕ → Finset ℕ) (L : ℕ → ℕ), (∀ i, i < m → B (L i) ⊆ A i ∧ m-i-e ≤ (B (L i)).card) → (∀ x y, x ≤ y → y < m → ∀ S : Finset ℕ, S ⊆ A x → S ⊆ A y → ∃ T : Finset ℕ, S.card ≤ T.card+d ∧ ∀ k, x ≤ k → k ≤ y → T ⊆ A k) → let G := (fun i j : ℕ => ∃ T : Finset ℕ, m - i - (e+s) ≤ T.card ∧ ∀ k, i ≤ k → k ≤ j → T ⊆ A k); let a := (0 : ℕ); let r := d-s; (∀ x y, a ≤ x → x ≤ y → y < m → L x = L y → ∀ i j, x+r ≤ i → i ≤ j → j ≤ y → G i j) := by
  intro m e s d A B L hB hT G a r x y _ hxy hym hL i j hi hij hj
  obtain ⟨hBx, hcx⟩ := hB x (by omega)
  obtain ⟨hBy, _⟩ := hB y hym
  rw [hL] at hBx hcx
  obtain ⟨T, hTc, hTA⟩ := hT x y hxy hym (B (L y)) hBx hBy
  exact ⟨T, by simp only [r] at hi; omega, fun k hk1 hk2 => hTA k (by omega) (by omega)⟩
