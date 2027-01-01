/-
  AutoPrize (autoprize.org), problem linux-net-neighbour-nud-arpq-permanent-law
  Accepted 2026-12-31, proof id 59695, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : NeighState) (op : NeighOp) (h : ValidNeigh s) : ValidNeigh (stepNeigh s op) := by
  simp only [ValidNeigh] at h
  cases op <;> (try simp only [stepNeigh]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNeigh]); (repeat' apply And.intro) <;> first | omega | grind [ValidNeigh] | grind (splits := 20) [ValidNeigh, Option.isSome, cases NudState] | (simp_all; done) | ((cases hq0 : s.nud <;> cases hq1 : s.lladdr) <;> simp_all [Option.isSome] <;> grind [ValidNeigh, cases NudState]) | ((cases hq0 : s.nud <;> cases hq1 : s.lladdr) <;> grind [ValidNeigh, Option.isSome, cases NudState]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidNeigh, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases NudState]))
theorem run_ok (ops : List NeighOp) : ∀ s, ValidNeigh s → ValidNeigh (runNeigh s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap maxProbes : Nat) (isPerm : Bool) (permMac : Nat) : ValidNeigh (initNeigh cap maxProbes isPerm permMac) := by
  first | (simp [ValidNeigh, initNeigh]; done) | grind [ValidNeigh, initNeigh] | (simp [ValidNeigh, initNeigh]; omega)
theorem reach_ok (cap maxProbes : Nat) (isPerm : Bool) (permMac : Nat) (ops : List NeighOp) : ValidNeigh (runNeigh (initNeigh cap maxProbes isPerm permMac) ops) := run_ok ops _ (init_ok cap maxProbes isPerm permMac)
grind_pattern reach_ok => runNeigh (initNeigh cap maxProbes isPerm permMac) ops

theorem az9s (sz : NeighState) (op : NeighOp) (hv : ValidNeigh sz) (h : (sz.nud = NudState.permanent)) : (((stepNeigh sz op).nud = NudState.permanent)) ∧ ((stepNeigh sz op).arpQueue = []) := by
  cases op <;> simp only [stepNeigh, ValidNeigh] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initNeigh, stepNeigh, runNeigh, ValidNeigh, wNudOps, wPermOps] | (rename_i xx _; cases xx <;> simp_all [initNeigh, stepNeigh, runNeigh, ValidNeigh, wNudOps, wPermOps]; done) | (rename_i xx _ _; cases xx <;> simp_all [initNeigh, stepNeigh, runNeigh, ValidNeigh, wNudOps, wPermOps]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initNeigh, stepNeigh, runNeigh, ValidNeigh, wNudOps, wPermOps]; done)
theorem az9 (opsz : List NeighOp) : ∀ sz : NeighState, ValidNeigh sz → ((sz.nud = NudState.permanent)) → (runNeigh sz opsz).arpQueue = [] := by
  induction opsz with
  | nil => intro sz hv h; simp only [runNeigh, ValidNeigh] at * <;> first | (simp_all; done) | omega | grind | grind [initNeigh, stepNeigh, runNeigh, ValidNeigh, wNudOps, wPermOps]
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az9s  sz op hv h
    have h2 := ih (stepNeigh sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runNeigh] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az9s
--nohint az9

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNeigh, initNeigh]; done) | grind [ValidNeigh, initNeigh] | (simp [ValidNeigh, initNeigh]; omega))
  · (simp_all [initNeigh, stepNeigh, runNeigh, ValidNeigh, wNudOps, wPermOps]; done)
  · (simp_all [initNeigh, stepNeigh, runNeigh, ValidNeigh, wNudOps, wPermOps]; done)
  · grind [ValidNeigh, stepNeigh]
  · grind [ValidNeigh, stepNeigh]
  · grind [ValidNeigh, stepNeigh]
  · grind [ValidNeigh, stepNeigh]
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runNeigh]
       | cons op t ih =>
         simp only [runNeigh] at *
         have h1 := ih (stepNeigh s op)
         cases op <;> simp only [stepNeigh] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNeigh])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runNeigh]
       | cons op t ih =>
         simp only [runNeigh] at *
         have h1 := ih (stepNeigh s op)
         cases op <;> simp only [stepNeigh] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNeigh])
  · apply az9 <;> first | assumption | trivial | (simp_all; done) | grind
  · (with_reducible apply run_ok; first | (simp [ValidNeigh, initNeigh]; done) | grind [ValidNeigh, initNeigh] | (simp [ValidNeigh, initNeigh]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidNeigh, initNeigh]; done) | grind [ValidNeigh, initNeigh] | (simp [ValidNeigh, initNeigh]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidNeigh, initNeigh]; done) | grind [ValidNeigh, initNeigh] | (simp [ValidNeigh, initNeigh]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidNeigh, initNeigh]; done) | grind [ValidNeigh, initNeigh] | (simp [ValidNeigh, initNeigh]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
