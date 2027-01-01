/-
  AutoPrize (autoprize.org), problem linux-lkmm-store-release-load-acquire-mp-sb
  Accepted 2026-12-31, proof id 59659, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem la (a : Bool) (e : StoreEntry) (l : List StoreEntry) : lookupBuf a (l ++ [e]) = if e.addr == a then some e.val else lookupBuf a l := by
  induction l with
  | nil => simp [lookupBuf]
  | cons b t ih => simp only [List.cons_append, lookupBuf, ih]; by_cases c : e.addr = a <;> simp [c]
theorem da (e : StoreEntry) (l : List StoreEntry) : ∀ x y, drainBuf x y (l ++ [e]) = applyStore (drainBuf x y l).1 (drainBuf x y l).2 e := by
  induction l with
  | nil => intro x y; rfl
  | cons b t ih => intro x y; exact ih _ _
--nohint la
--nohint da

theorem step_ok (s : LkmmState) (op : LkmmOp) (h : ValidLkmm s) : ValidLkmm (stepLkmm s op) := by
  simp only [ValidLkmm] at h
  cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLkmm]); (repeat' apply And.intro) <;> first | omega | grind [ValidLkmm, applyStore, drainBuf, lookupBuf, readAddr] | grind (splits := 20) [ValidLkmm, Option.isSome, applyStore, drainBuf, lookupBuf, readAddr, cases Interleave] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidLkmm, applyStore, drainBuf, lookupBuf, readAddr, cases Interleave]) | ((skip) <;> grind [ValidLkmm, Option.isSome, applyStore, drainBuf, lookupBuf, readAddr, cases Interleave]) | (simp_all [Option.isSome]; grind [applyStore, drainBuf, lookupBuf, readAddr]) | grind (splits := 25) (ematch := 10) [ValidLkmm, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, applyStore, drainBuf, lookupBuf, readAddr, cases Interleave]))
theorem run_ok (ops : List LkmmOp) : ∀ s, ValidLkmm s → ValidLkmm (runLkmm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidLkmm (initLkmm ) := by
  first | (simp [ValidLkmm, initLkmm, applyStore, drainBuf, lookupBuf, readAddr]; done) | grind [ValidLkmm, initLkmm, applyStore, drainBuf, lookupBuf, readAddr] | (simp [ValidLkmm, initLkmm, applyStore, drainBuf, lookupBuf, readAddr]; omega)
theorem reach_ok  (ops : List LkmmOp) : ValidLkmm (runLkmm (initLkmm ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runLkmm (initLkmm ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLkmm, initLkmm, applyStore, drainBuf, lookupBuf, readAddr]; done) | grind [ValidLkmm, initLkmm, applyStore, drainBuf, lookupBuf, readAddr] | (simp [ValidLkmm, initLkmm, applyStore, drainBuf, lookupBuf, readAddr]; omega))
  · (simp_all [applyStore, drainBuf, lookupBuf, initLkmm, readAddr, stepLkmm, runLkmm, ValidLkmm, sbProg0, sbProg1, sbWeakWitness]; done)
  · rename_i s v h
    simp [runLkmm, stepLkmm, readAddr, h, lookupBuf, da, applyStore]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidLkmm, stepLkmm, Option.isSome, applyStore, drainBuf, lookupBuf, initLkmm, readAddr, stepLkmm, runLkmm, ValidLkmm, sbProg0, sbProg1, sbWeakWitness, cases Interleave]
  · rename_i s c a v
    cases c <;> simp [stepLkmm, readAddr, la]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyStore, drainBuf, lookupBuf, readAddr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> first | rfl | grind [applyStore, drainBuf, lookupBuf, readAddr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyStore, drainBuf, lookupBuf, readAddr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> first | rfl | grind [applyStore, drainBuf, lookupBuf, readAddr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyStore, drainBuf, lookupBuf, readAddr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> first | rfl | grind [applyStore, drainBuf, lookupBuf, readAddr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyStore, drainBuf, lookupBuf, readAddr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> first | rfl | grind [applyStore, drainBuf, lookupBuf, readAddr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [applyStore, drainBuf, lookupBuf, readAddr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLkmm]) <;> (repeat' split) <;> first | rfl | grind [applyStore, drainBuf, lookupBuf, readAddr]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
