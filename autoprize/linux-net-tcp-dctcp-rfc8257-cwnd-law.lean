/-
  AutoPrize (autoprize.org), problem linux-net-tcp-dctcp-rfc8257-cwnd-law
  Accepted 2026-12-31, proof id 59674, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem ewma_le (g a e t : Nat) (h1 : 1 ≤ g) (h2 : g ≤ 10) (ha : a ≤ DCTCP_MAX_ALPHA) (he : e ≤ t) : ewmaAlpha g a e t ≤ DCTCP_MAX_ALPHA := by
  unfold ewmaAlpha DCTCP_MAX_ALPHA at *
  split
  · exact ha
  · rename_i ht
    have ht : 0 < t := by simp at ht; omega
    have hs : e * (1024 / 2 ^ g) / t ≤ 1024 / 2 ^ g := by
      apply Nat.div_le_of_le_mul; exact Nat.mul_le_mul_right _ he
    dsimp only
    have : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at hs ⊢ <;> omega

theorem step_ok (s : DctcpState) (op : DctcpOp) (h : ValidDctcp s) : ValidDctcp (stepDctcp s op) := by
  simp only [ValidDctcp] at h
  cases op <;> (try simp only [stepDctcp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDctcp]); (repeat' apply And.intro) <;> first | omega | grind [ValidDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le] | grind (splits := 20) [ValidDctcp, Option.isSome, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]) | ((skip) <;> grind [ValidDctcp, Option.isSome, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]) | (simp_all [Option.isSome]; grind [DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]) | grind (splits := 25) (ematch := 10) [ValidDctcp, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]))
theorem run_ok (ops : List DctcpOp) : ∀ s, ValidDctcp s → ValidDctcp (runDctcp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDctcp, initDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]; done) | grind [ValidDctcp, initDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le] | (simp [ValidDctcp, initDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]; omega))
  · grind [ValidDctcp, stepDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]
  · (rename_i s h; (skip) <;> simp_all [ValidDctcp, stepDctcp, Option.isSome, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le] <;> grind [DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le])
  · rename_i g a t h1 h2 h3 h4
    have ht : (t == 0) = false := by simp; omega
    have hs : t * (DCTCP_MAX_ALPHA / 2 ^ g) / t = DCTCP_MAX_ALPHA / 2 ^ g := Nat.mul_div_cancel_left _ h4
    simp only [ewmaAlpha, ht, Bool.false_eq_true, if_false, hs]
    have := Nat.div_le_div_right (c := 2 ^ g) h3
    have := Nat.div_le_self a (2 ^ g)
    omega
  · rename_i c a h1 h2
    simp only [dctcpSsthresh, DCTCP_MAX_ALPHA] at *
    have : c * a ≤ c * 1024 := Nat.mul_le_mul_left _ h2
    omega
  · grind [ValidDctcp, stepDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]
  · (simp_all [DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, initDctcp, stepDctcp, runDctcp, ValidDctcp, wDctcpOps, ewma_le]; done)
  · rename_i c a b h
    simp only [dctcpSsthresh, DCTCP_MAX_ALPHA] at *
    have : c * a ≤ c * b := Nat.mul_le_mul_left _ h
    omega
  · grind [ValidDctcp, stepDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]
  · (simp_all [DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, initDctcp, stepDctcp, runDctcp, ValidDctcp, wDctcpOps, ewma_le]; done)
  · (simp_all [DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, initDctcp, stepDctcp, runDctcp, ValidDctcp, wDctcpOps, ewma_le]; done)
  · (with_reducible apply run_ok; first | (simp [ValidDctcp, initDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]; done) | grind [ValidDctcp, initDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le] | (simp [ValidDctcp, initDctcp, DCTCP_MAX_ALPHA, ewmaAlpha, dctcpSsthresh, ewma_le]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
