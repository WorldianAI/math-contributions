/-
  AutoPrize (autoprize.org), problem linux-clocksource-mult-shift-delta-wrap
  Accepted 2026-12-31, proof id 61253, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
--auto
theorem de (M a d : Nat) (h1 : a < M) (h2 : d < M) : clocksourceDelta ((a + d) % M) a M = d := by
  unfold clocksourceDelta; rcases Nat.lt_or_ge (a + d) M with c | c
  · rw [Nat.mod_eq_of_lt c, show a + d + M - a = d + M from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  · rw [Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega : a + d - M < M), show a + d - M + M - a = d from by omega, Nat.mod_eq_of_lt h2]
theorem dn (M a n : Nat) (h1 : a < M) (h2 : n < M) : (a + clocksourceDelta n a M) % M = n := by
  unfold clocksourceDelta; rcases Nat.lt_or_ge n a with c | c
  · rw [Nat.mod_eq_of_lt (by omega : n + M - a < M), show a + (n + M - a) = n + M from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  · rw [show n + M - a = (n - a) + M from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n - a < M), show a + (n - a) = n from by omega, Nat.mod_eq_of_lt h2]
theorem cm (a b m t : Nat) (h : a ≤ b) : cyc2ns a m t ≤ cyc2ns b m t := Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
theorem ca (a b m t : Nat) : cyc2ns a m t + cyc2ns b m t ≤ cyc2ns (a + b) m t := by
  unfold cyc2ns; have k := Nat.two_pow_pos t; generalize 2 ^ t = K at *
  rw [Nat.le_div_iff_mul_le k, Nat.add_mul, Nat.add_mul]; exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
theorem ar (s : ClocksourceState) (n : Nat) (h : ValidClocksource s) : ValidClocksource (applyRead s n) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [applyRead]; split
  · exact h
  · rename_i z; split
    · exact h
    · refine ⟨h1, h2, h3, h4, h5, Nat.lt_of_not_le z, ?_, Nat.le_trans (Nat.add_le_add_right h8 _) (ca _ _ _ _)⟩
      (try dsimp only); rw [← Nat.mod_add_mod, ← h7]; exact (dn _ _ _ h6 (Nat.lt_of_not_le z)).symm
theorem step_ok (s : ClocksourceState) (o : CsOp) (h : ValidClocksource s) : ValidClocksource (stepCs s o) := by
  cases o with
  | tick d => simp only [stepCs]; split
              · exact h
              · exact ar s _ h
  | readRaw n => exact ar s n h
theorem ini (b m t c : Nat) (h1 : 1 ≤ b) (h2 : m > 0) (h3 : c < modulus b) (h4 : c * m < u64Limit) : ValidClocksource (initCs b m t c) := ⟨h1, h2, h3, h4, rfl, Nat.two_pow_pos _, (Nat.zero_mod _).symm, Nat.zero_le _⟩
theorem c7 (s : ClocksourceState) (d : Nat) (h : ValidClocksource s) (k : d ≤ s.maxCycles) (w : modulus s.bits ≤ s.lastCycle + d) :
    stepCs s (.tick d) = { s with lastCycle := (s.lastCycle + d) % modulus s.bits, totalCycles := s.totalCycles + d, monoNs := s.monoNs + cyc2ns d s.mult s.shift, wrapCount := s.wrapCount + 1 } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have b := de _ _ d h6 (Nat.lt_of_le_of_lt k h3); have a : (s.lastCycle + d) % modulus s.bits < modulus s.bits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have e : (s.lastCycle + d) % modulus s.bits < s.lastCycle := by rw [Nat.mod_eq_sub_mod w, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [stepCs, applyRead]; rw [if_neg (Nat.not_lt.2 k), if_neg (Nat.not_le.2 a), b, if_neg (Nat.not_lt.2 k), if_pos e]
--nohint de
--nohint dn
--nohint cm
--nohint ca
--nohint ar
--nohint ini
--nohint c7



theorem run_ok (ops : List CsOp) : ∀ s, ValidClocksource s → ValidClocksource (runCs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b c; exact de _ _ _ b c
  · (refine Nat.mod_lt _ ?_; first | omega | grind)
  · rename_i a b c d; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ c) b
  · rename_i a b c d; exact cm _ _ _ _ c
  · rename_i a b c d; exact cm _ _ _ _ d
  · exact ca _ _ _ _
  · rename_i a b c d; exact run_ok _ _ (ini _ _ _ _ a b c d)
  · rename_i h k w; exact congrArg (·.lastCycle) (c7 _ _ h k w)
  · rename_i h k w; exact congrArg (·.wrapCount) (c7 _ _ h k w)
  · rename_i h k w; exact congrArg (·.totalCycles) (c7 _ _ h k w)
  · rename_i h k w; exact congrArg (·.monoNs) (c7 _ _ h k w)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
