/-
  OpenGoat P vs NP hub - task 92b2688413c9
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 08:41 (UTC+2)
-/
import Mathlib

theorem OG.S9cecd0d4a265a848996074ee82c7290c : ∀ (d r k j : ℕ), Nat.log 2 d ≤ r → 0 < j → j ≤ d →
  2^(r - Nat.log 2 d) ∣ Nat.choose (k * 2^r) j := by
  intro d r k j hlog hj hjd
  obtain ⟨v, o, ho, hjvo⟩ := Nat.exists_eq_two_pow_mul_odd (n := j) (by omega)
  have hv : v ≤ Nat.log 2 d := by
    apply Nat.le_log_of_pow_le (by norm_num)
    have : 2^v ≤ j := by rw [hjvo]; exact Nat.le_mul_of_pos_right _ ho.pos
    omega
  have hmain : 2^r ∣ Nat.choose (k*2^r) j * j := by
    rcases Nat.eq_zero_or_pos (k*2^r) with h0 | hpos
    · rw [h0, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · obtain ⟨M, hM⟩ : ∃ M, k*2^r = M+1 := ⟨k*2^r - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
      rw [hM, ← Nat.add_one_mul_choose_eq M j']
      exact Dvd.dvd.mul_right ⟨k, by rw [← hM]; ring⟩ _
  have h2 : 2^(r - v) ∣ Nat.choose (k*2^r) j := by
    rcases le_or_gt r v with hrv | hrv
    · rw [Nat.sub_eq_zero_of_le hrv, pow_zero]; exact one_dvd _
    · have e : 2^r = 2^v * 2^(r-v) := by rw [← pow_add]; congr 1; omega
      rw [e, hjvo, show Nat.choose (k * (2 ^ v * 2 ^ (r - v))) (2 ^ v * o) * (2 ^ v * o) = 2^v * (Nat.choose (k * (2 ^ v * 2 ^ (r - v))) (2 ^ v * o) * o) by ring] at hmain
      have := Nat.dvd_of_mul_dvd_mul_left (by positivity) hmain
      have hco : Nat.Coprime (2^(r-v)) o := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ho)
      rw [e, hjvo]
      exact hco.dvd_of_dvd_mul_right this
  exact (Nat.pow_dvd_pow 2 (by omega)).trans h2
