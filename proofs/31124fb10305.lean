/-
  OpenGoat P vs NP hub - task 31124fb10305
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 19:02 (UTC+2)
-/
import Mathlib

theorem OG.Sb2a4692caf0350a4d65c017a60f2b7b9 : ∀ (d : ℕ) (A C : ℕ → ZMod d) (a c : ZMod d), (∀ i : ℕ, C (i+5) = -A i + A (i+3) + C (i+4) ∧ A (i+4) = A (i+2) + C i - C (i+5)) → let W := (fun n : ℕ ↦ (∀ j : ℕ, j ≤ 3 → A (n+j) = a) ∧ (∀ j : ℕ, j ≤ 4 → C (n+j) = c)); ¬ W 0 → ∀ n : ℕ, ¬ W n := by
  intro d A C a c h W hW0 n
  have back : ∀ n, W (n+1) → W n := by
    rintro n ⟨hA, hC⟩
    have a1 := hA 0 (by omega); have a2 := hA 1 (by omega); have a3 := hA 2 (by omega); have a4 := hA 3 (by omega)
    have c4 := hC 3 (by omega); have c5 := hC 4 (by omega)
    obtain ⟨e1, e2⟩ := h n
    have hAn : A n = a := by
      have h3 : A (n+3) = a := by rw [show n+3 = n+1+2 by omega]; exact a3
      have h4 : C (n+4) = c := by rw [show n+4 = n+1+3 by omega]; exact c4
      have h5 : C (n+5) = c := by rw [show n+5 = n+1+4 by omega]; exact c5
      rw [h3, h4, h5] at e1
      linear_combination e1
    have hCn : C n = c := by
      have h2 : A (n+2) = a := by rw [show n+2 = n+1+1 by omega]; exact a2
      have h4 : A (n+4) = a := by rw [show n+4 = n+1+3 by omega]; exact a4
      have h5 : C (n+5) = c := by rw [show n+5 = n+1+4 by omega]; exact c5
      rw [h2, h4, h5] at e2
      linear_combination -e2
    constructor
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · simpa using hAn
      · have := hA (j-1) (by omega)
        rwa [show n+1+(j-1) = n+j by omega] at this
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjp
      · simpa using hCn
      · have := hC (j-1) (by omega)
        rwa [show n+1+(j-1) = n+j by omega] at this
  intro hWn
  apply hW0
  induction n with
  | zero => exact hWn
  | succ m ih => exact ih (back m hWn)
