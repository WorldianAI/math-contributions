/-
  AutoPrize (autoprize.org), problem linux-net-cake-8way-diffserv-host-fair-law
  Accepted 2026-12-31, proof id 59670, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem fw (fid : Nat) (l : List (Option Nat)) : ∀ i j, findWayAux fid i l = some j → j < i + l.length := by
  induction l with
  | nil => intro i j h; simp [findWayAux] at h
  | cons a t ih =>
    intro i j h; simp only [findWayAux] at h; split at h
    · simp at h; simp; omega
    · have := ih _ _ h; simp; omega
theorem ff (l : List (Option Nat)) : ∀ i j, findFreeAux i l = some j → j < i + l.length := by
  induction l with
  | nil => intro i j h; simp [findFreeAux] at h
  | cons a t ih =>
    intro i j h; cases a with
    | none => simp [findFreeAux] at h; simp; omega
    | some v => simp only [findFreeAux] at h; have := ih _ _ h; simp; omega
--nohint fw
--nohint ff

theorem step_ok (s : CakeState) (op : CakeOp) (h : ValidCake s) : ValidCake (stepCake s op) := by
  simp only [ValidCake] at h
  cases op <;> (try simp only [stepCake]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCake]); (repeat' apply And.intro) <;> first | omega | grind [ValidCake, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum] | grind (splits := 20) [ValidCake, Option.isSome, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum, cases TinId] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidCake, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum, cases TinId]) | ((skip) <;> grind [ValidCake, Option.isSome, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum, cases TinId]) | (simp_all [Option.isSome]; grind [CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum]) | grind (splits := 25) (ematch := 10) [ValidCake, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum, cases TinId]))
theorem run_ok (ops : List CakeOp) : ∀ s, ValidCake s → ValidCake (runCake s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidCake (initCake ) := by
  first | (simp [ValidCake, initCake, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum]; done) | grind [ValidCake, initCake, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum] | (simp [ValidCake, initCake, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum]; omega)
theorem reach_ok  (ops : List CakeOp) : ValidCake (runCake (initCake ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCake (initCake ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [ValidCake, stepCake, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum]
  · rename_i w f h
    simp only [assignWay]
    split
    · rename_i j e; have := fw _ _ _ _ e; dsimp only; omega
    · split
      · rename_i j e; have := ff _ _ _ e; dsimp only; omega
      · show (0 : Nat) < CAKE_SET_WAYS; decide
  · (simp_all [CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, initCake, enqTin, deqTin, stepCake, runCake, totalBacklog, totalServed, totalCobaltDrops, ValidCake, hostFairQuantum, wCakeOps]; done)
  · (with_reducible apply run_ok; first | (simp [ValidCake, initCake, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum]; done) | grind [ValidCake, initCake, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum] | (simp [ValidCake, initCake, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum]; omega))
  · (simp_all [CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, initCake, enqTin, deqTin, stepCake, runCake, totalBacklog, totalServed, totalCobaltDrops, ValidCake, hostFairQuantum, wCakeOps]; done)
  · grind [ValidCake, stepCake, CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, enqTin, deqTin, totalBacklog, totalServed, totalCobaltDrops, hostFairQuantum]
  · (simp_all [CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, initCake, enqTin, deqTin, stepCake, runCake, totalBacklog, totalServed, totalCobaltDrops, ValidCake, hostFairQuantum, wCakeOps]; done)
  · (simp_all [CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, initCake, enqTin, deqTin, stepCake, runCake, totalBacklog, totalServed, totalCobaltDrops, ValidCake, hostFairQuantum, wCakeOps]; done)
  · (simp_all [CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, initCake, enqTin, deqTin, stepCake, runCake, totalBacklog, totalServed, totalCobaltDrops, ValidCake, hostFairQuantum, wCakeOps]; done)
  · (simp_all [CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, initCake, enqTin, deqTin, stepCake, runCake, totalBacklog, totalServed, totalCobaltDrops, ValidCake, hostFairQuantum, wCakeOps]; done)
  · (simp_all [CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, initCake, enqTin, deqTin, stepCake, runCake, totalBacklog, totalServed, totalCobaltDrops, ValidCake, hostFairQuantum, wCakeOps]; done)
  · (simp_all [CAKE_SET_WAYS, findWayAux, findFreeAux, assignWay, initWaySet, initTin, initCake, enqTin, deqTin, stepCake, runCake, totalBacklog, totalServed, totalCobaltDrops, ValidCake, hostFairQuantum, wCakeOps]; done)
  · rename_i b k h
    simp only [hostFairQuantum]; rw [Nat.max_eq_right h]; exact Nat.mul_div_le b k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
