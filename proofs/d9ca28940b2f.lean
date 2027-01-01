/-
  OpenGoat P vs NP hub - task d9ca28940b2f
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 08:05 (UTC+2)
-/
import Mathlib

theorem OG.S2186f60bd8cc84027ac12d100c67adff : ∀ n a b c d e f g h i : ℕ, 2 ≤ n → 0 ≠ a*b*c*d*e*f → a+b+g = 4*n → c+d+h = 4*n → e+f+i = 4*n → g+h+i = 6*n → 4*(a*b+c*d+e*f)+16*n ≤ (a+b)*g+(c+d)*h+(e+f)*i+16*n*n+16 := by
  intro n a b c d e f g h i hn h0 h1 h2 h3 h4
  have ha : 1 ≤ a := by rcases Nat.eq_zero_or_pos a with h | h <;> [simp [h] at h0; omega]
  have hb : 1 ≤ b := by rcases Nat.eq_zero_or_pos b with h | h <;> [simp [h] at h0; omega]
  have hc : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with h | h <;> [simp [h] at h0; omega]
  have hd : 1 ≤ d := by rcases Nat.eq_zero_or_pos d with h | h <;> [simp [h] at h0; omega]
  have he : 1 ≤ e := by rcases Nat.eq_zero_or_pos e with h | h <;> [simp [h] at h0; omega]
  have hf : 1 ≤ f := by rcases Nat.eq_zero_or_pos f with h | h <;> [simp [h] at h0; omega]
  clear h0
  zify at *
  have q1 : 4*((a:ℤ)*b) ≤ ((a:ℤ)+b)*((a:ℤ)+b) := by linarith [sq_nonneg ((a:ℤ)-b), sq_nonneg ((a:ℤ)+b)]
  have q2 : 4*((c:ℤ)*d) ≤ ((c:ℤ)+d)*((c:ℤ)+d) := by linarith [sq_nonneg ((c:ℤ)-d)]
  have q3 : 4*((e:ℤ)*f) ≤ ((e:ℤ)+f)*((e:ℤ)+f) := by linarith [sq_nonneg ((e:ℤ)-f)]
  set x : ℤ := (a:ℤ)+b
  set y : ℤ := (c:ℤ)+d
  set z : ℤ := (e:ℤ)+f
  have hg : (g:ℤ) = 4*n - x := by linarith
  have hh : (h:ℤ) = 4*n - y := by linarith
  have hi : (i:ℤ) = 4*n - z := by linarith
  have hs : x + y + z = 6*n := by linarith
  have bx : 2 ≤ x := by linarith
  have by' : 2 ≤ y := by linarith
  have bz : 2 ≤ z := by linarith
  have ux : x ≤ 4*n := by have := (Nat.cast_nonneg g : (0:ℤ) ≤ g); linarith
  have uy : y ≤ 4*n := by have := (Nat.cast_nonneg h : (0:ℤ) ≤ h); linarith
  have uz : z ≤ 4*n := by have := (Nat.cast_nonneg i : (0:ℤ) ≤ i); linarith
  have hz : z = 6*n - x - y := by linarith
  have T1 : 0 ≤ (x-2)*(y-2)*(z-2) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have T2 : 0 ≤ (4*n-x)*(4*n-y)*(4*n-z) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hk : (4*(n:ℤ)-2) * (x*y+y*z+z*x - (8*n*n+4*n-4)) = (x-2)*(y-2)*(z-2) + (4*n-x)*(4*n-y)*(4*n-z) := by
    rw [hz]; ring
  have e2b : 8*(n:ℤ)*n+4*n-4 ≤ x*y+y*z+z*x := by
    by_contra hc
    push_neg at hc
    have : (4*(n:ℤ)-2) * (x*y+y*z+z*x - (8*n*n+4*n-4)) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  have hsq : x*x+y*y+z*z = 36*n*n - 2*(x*y+y*z+z*x) := by rw [hz]; ring
  have hsn : (n:ℤ)*x + n*y + n*z = 6*n*n := by rw [hz]; ring
  rw [hg, hh, hi]
  linarith [q1, q2, q3, hsq, e2b, hsn]
