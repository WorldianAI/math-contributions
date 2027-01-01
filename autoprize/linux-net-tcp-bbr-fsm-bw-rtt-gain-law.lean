/-
  AutoPrize (autoprize.org), problem linux-net-tcp-bbr-fsm-bw-rtt-gain-law
  Accepted 2026-12-31, proof id 60245, first solver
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
theorem pw (c : Nat) (l : List (Nat × Nat)) : windowValid c (pruneWindow c l) := by
  induction l with
  | nil => trivial
  | cons a t ih => obtain ⟨r, b⟩ := a; simp only [pruneWindow]; split
                   · rename_i z; exact ⟨z.1, z.2, ih⟩
                   · exact ih
--nohint pw

set_option maxHeartbeats 0 in
theorem step_ok (s : BbrState) (op : BbrOp) (h : ValidBbr s) : ValidBbr (stepBbr s op) := by
  simp only [ValidBbr] at h
  cases op <;> (try simp only [stepBbr]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBbr]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf, windowValid]
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · exact pw _ _
  · omega
  · grind [BBR_MIN_RTT_WIN, pruneWindow, maxBwOf]
  · omega
  · omega
  · omega
  · grind [windowValid]
  · omega
  · grind []
  · omega
  · omega
  · omega
  · grind [windowValid]
  · omega
  · grind []
theorem run_ok (ops : List BbrOp) : ∀ s, ValidBbr s → ValidBbr (runBbr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initRtt : Nat) : ValidBbr (initBbr initRtt) := by
  first | (simp [ValidBbr, initBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]; done) | grind [ValidBbr, initBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid] | (simp [ValidBbr, initBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]; omega)
theorem reach_ok (initRtt : Nat) (ops : List BbrOp) : ValidBbr (runBbr (initBbr initRtt) ops) := run_ok ops _ (init_ok initRtt)
grind_pattern reach_ok => runBbr (initBbr initRtt) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · ((try simp only [ValidBbr, stepBbr] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid, cases BbrMode])
  · ((try simp only [ValidBbr, stepBbr] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid, cases BbrMode])
  · ((try simp only [ValidBbr, stepBbr] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid, cases BbrMode])
  · ((try simp only [ValidBbr, stepBbr] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid, cases BbrMode])
  · (simp_all [BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid, initBbr, stepBbr, runBbr, ValidBbr, bbrWitnessOps]; done)
  · (simp_all [BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid, initBbr, stepBbr, runBbr, ValidBbr, bbrWitnessOps]; done)
  · (with_reducible apply run_ok; first | (simp [ValidBbr, initBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]; done) | grind [ValidBbr, initBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid] | (simp [ValidBbr, initBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]; omega))
  · grind [ValidBbr, stepBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]
  · grind [ValidBbr, stepBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]
  · grind [ValidBbr, stepBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]
  · grind [ValidBbr, stepBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBbr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBbr]) <;> (repeat' split) <;> first | rfl | grind [BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBbr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBbr]) <;> (repeat' split) <;> first | rfl | grind [BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]
       | cons op t ih =>
         simp only [runBbr] at *
         have h1 := ih (stepBbr s op)
         cases op <;> simp only [stepBbr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid])
  · (with_reducible apply run_ok; first | (simp [ValidBbr, initBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]; done) | grind [ValidBbr, initBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid] | (simp [ValidBbr, initBbr, BBR_UNIT, BBR_HIGH_GAIN, BBR_DRAIN_GAIN, BBR_CWND_GAIN, BBR_BW_WIN, BBR_MIN_RTT_WIN, pacingGain, cwndGain, pruneWindow, maxBwOf, windowValid]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
