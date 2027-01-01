/-
  OpenGoat P vs NP hub - task 3e89edadefff
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 08:06 (UTC+2)
-/
import Mathlib

theorem OG.S2e7175c0972e30df1af39abdd0b9798d : ∀ n a b c e g h : ℕ, 0 ≠ a*b*c*e → a+b+g = 4*n → c+e+h = 4*n → g+2*h = 6*n → 4*(a*b+2*c*e)+2*(n%2) = (a+b)*g+2*(c+e)*h+12*n*n → g = 0 ∧ a = b ∧ c ≤ e+1 ∧ e ≤ c+1 := by
  intro n a b c e g h h0 h1 h2 h3 heq
  have ha : 1 ≤ a := by rcases Nat.eq_zero_or_pos a with h | h <;> [simp [h] at h0; omega]
  have hb : 1 ≤ b := by rcases Nat.eq_zero_or_pos b with h | h <;> [simp [h] at h0; omega]
  have hr : n % 2 ≤ 1 := by omega
  clear h0
  set r := n % 2 with hrdef
  zify at *
  have hg : (g:ℤ) = 4*n - a - b := by linarith
  have hh : (h:ℤ) = 4*n - c - e := by linarith
  have hab : (a:ℤ) = 6*n - 2*c - 2*e - b := by linarith
  have key : 12*((c:ℤ)+e-n)*((c:ℤ)+e-3*n) = ((a:ℤ)-b)^2 + 2*((c:ℤ)-e)^2 - 2*r := by
    rw [hg, hh] at heq
    rw [hab] at heq ⊢
    linear_combination heq
  have lo : (n:ℤ) ≤ c + e := by have := (Nat.cast_nonneg g : (0:ℤ) ≤ g); linarith
  have hi : (c:ℤ) + e ≤ 3*n - 1 := by linarith
  have hy : (c:ℤ) + e = n := by
    by_contra hne
    have h5 : (n:ℤ) + 1 ≤ c + e := by omega
    have h6 : 1 ≤ ((c:ℤ)+e-n)*(3*n-(c+e)) := by nlinarith
    have e7 : 12*((c:ℤ)+e-n)*((c:ℤ)+e-3*n) = -12*(((c:ℤ)+e-n)*(3*n-(c+e))) := by ring
    have := sq_nonneg ((a:ℤ)-b)
    have := sq_nonneg ((c:ℤ)-e)
    linarith
  rw [hy] at key
  have e8 : 12*((n:ℤ)-n)*((n:ℤ)-3*n) = 0 := by ring
  have s1 : ((a:ℤ)-b)^2 + 2*((c:ℤ)-e)^2 ≤ 2 := by linarith
  have bnd : ∀ t : ℤ, t^2 ≤ 2 → -1 ≤ t ∧ t ≤ 1 := by
    intro t ht; constructor <;> nlinarith
  have q1 := sq_nonneg ((a:ℤ)-b)
  have q2 := sq_nonneg ((c:ℤ)-e)
  obtain ⟨d2, d1⟩ := bnd ((a:ℤ)-b) (by linarith)
  obtain ⟨d4, d3⟩ := bnd ((c:ℤ)-e) (by linarith)
  refine ⟨by linarith, by omega, by omega, by omega⟩
