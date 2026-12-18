/-
  OpenGoat P vs NP hub - task 1b1be45a8969
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 18:46 (UTC+2)
-/
import Mathlib

theorem OG.S1dfa846edbb65122e74831ad2c4ef12c : ∀ (j n B : ℕ) (L : Fin B → ℕ), 2 ≤ j → n = 2 ^ (2 ^ j) → 2 ≤ B → B + 1 ≤ 2 ^ j → (∀ i, n ^ 4 ≤ 2 * B * L i) → ∑ i, L i = n ^ 4 → ∃ k : Fin B → ℕ, (∀ i, n ^ 2 / 2 ^ (j + 1) ∣ k i ∧ k i + n ^ 2 / 2 ^ (j + 1) ≤ L i) ∧ n ^ 4 + 2 * n + 1 ≤ ∑ i, k i + n ^ 2 := by
  intro j n B L hj hn hB2 hBa hL hsum
  have h2a : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have a4 : 4 ≤ 2 ^ j := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have big : ∀ a, 4 ≤ a → 4 * a ≤ 2 ^ a := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => norm_num
    | succ a ha ih =>
      have : 4 ≤ 2 ^ a := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega
  have ltp : ∀ t : ℕ, t < 2 ^ t := fun t => by
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ]; omega
  have jle : j + 1 ≤ 2 * 2 ^ j := by have := ltp j; omega
  have hn2 : n ^ 2 = 2 ^ (2 * 2 ^ j) := by rw [hn, ← pow_mul, mul_comm]
  have hdvd : 2 ^ (j + 1) ∣ n ^ 2 := by rw [hn2]; exact Nat.pow_dvd_pow 2 (by omega)
  have hq : n ^ 2 / 2 ^ (j + 1) * (2 * 2 ^ j) = n ^ 2 := by rw [← h2a]; exact Nat.div_mul_cancel hdvd
  have na : 4 * 2 ^ j ≤ n := by rw [hn]; exact big _ a4
  generalize n ^ 2 / 2 ^ (j + 1) = q at hq ⊢
  generalize 2 ^ j = a at hq na a4 hBa
  have n1 : 1 ≤ n := by omega
  have hqn : n + 1 ≤ q := by
    have h : (n + 1) * (2 * a) ≤ q * (2 * a) := by rw [hq]; nlinarith
    exact Nat.le_of_mul_le_mul_right h (by omega)
  have qL : ∀ i, q ≤ L i := by
    intro i
    have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right n1 (by norm_num)
    have h : q * (2 * B) ≤ L i * (2 * B) := by
      calc q * (2 * B) ≤ q * (2 * a) := Nat.mul_le_mul_left _ (by omega)
        _ = n ^ 2 := hq
        _ ≤ n ^ 4 := h2
        _ ≤ 2 * B * L i := hL i
        _ = L i * (2 * B) := by ring
    exact Nat.le_of_mul_le_mul_right h (by omega)
  refine ⟨fun i => q * (L i / q - 1), fun i => ⟨Dvd.intro _ rfl, ?_⟩, ?_⟩
  · have h1 := (Nat.one_le_div_iff (by omega : 0 < q)).2 (qL i)
    have h2 : q * (L i / q) ≤ L i := Nat.mul_div_le (L i) q
    show q * (L i / q - 1) + q ≤ L i
    generalize L i / q = d at h1 h2 ⊢
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have : q * (e + 1) = q * e + q := by ring
    rw [this] at h2
    exact h2
  · have each : ∀ i, L i + 1 ≤ q * (L i / q - 1) + 2 * q := by
      intro i
      have hdm := Nat.div_add_mod (L i) q
      have hr := Nat.mod_lt (L i) (show q > 0 by omega)
      have h1 := (Nat.one_le_div_iff (by omega : 0 < q)).2 (qL i)
      generalize L i / q = d at hdm h1 ⊢
      generalize L i % q = r at hdm hr
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have : q * (e + 1) = q * e + q := by ring
      rw [this] at hdm
      generalize q * e = P at hdm ⊢
      omega
    have s1 : ∑ i, (L i + 1) ≤ ∑ i, (q * (L i / q - 1) + 2 * q) := Finset.sum_le_sum fun i _ => each i
    have e1 : ∑ i : Fin B, (L i + 1) = n ^ 4 + B := by rw [Finset.sum_add_distrib, hsum]; simp
    have e2 : ∑ i : Fin B, (q * (L i / q - 1) + 2 * q) = ∑ i, q * (L i / q - 1) + B * (2 * q) := by
      rw [Finset.sum_add_distrib]; simp
    rw [e1, e2] at s1
    have hB' : B * (2 * q) + 2 * q ≤ n ^ 2 := by
      rw [← hq]; nlinarith
    show n ^ 4 + 2 * n + 1 ≤ ∑ i, q * (L i / q - 1) + n ^ 2
    generalize ∑ i, q * (L i / q - 1) = K at s1 ⊢
    generalize B * (2 * q) = P at s1 hB'
    omega
