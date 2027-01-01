/-
  AutoPrize (autoprize.org), problem linux-drivers-iommu-iova-rcache-mag-fsm
  Accepted 2026-12-31, proof id 59839, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--w87
theorem ms (n : Nat) (l : List (List Nat)) (h : ∀ m, m ∈ l → m.length = n) : sumMagLens l = l.length * n := by
  induction l with
  | nil => simp [sumMagLens]
  | cons a t ih => simp only [sumMagLens, List.length_cons, Nat.succ_mul, ih (fun m hm => h m (by simp [hm])), h a (by simp)]; omega
theorem mtt (s : IovaRcacheState) (h : ValidIovaRcache s) : sumMagLens s.depot = s.depot.length * s.magSize := ms _ _ h.2.2.2.2.2.1
--nohint ms
--stepalt have q := mtt s hv0; omega
theorem iz (a b : Nat) : ValidIovaRcache (initIovaRcache a b) := by
  unfold ValidIovaRcache initIovaRcache; dsimp only; refine ⟨?_, ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ <;> split <;> simp_all <;> omega
--nohint iz

theorem step_ok (s : IovaRcacheState) (op : IovaOp) (h : ValidIovaRcache s) : ValidIovaRcache (stepIovaRcache s op) := by
  have hv0 := h
  simp only [ValidIovaRcache] at h
  cases op <;> (try simp only [stepIovaRcache]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIovaRcache]); (repeat' apply And.intro) <;> first | omega | (have q := mtt s hv0; omega) | grind [ValidIovaRcache, sumMagLens, mtt] | grind (splits := 20) [ValidIovaRcache, Option.isSome, sumMagLens, mtt] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIovaRcache, sumMagLens, mtt]) | ((skip) <;> grind [ValidIovaRcache, Option.isSome, sumMagLens, mtt]) | (simp_all [Option.isSome]; grind [sumMagLens, mtt]) | grind (splits := 25) (ematch := 10) [ValidIovaRcache, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sumMagLens, mtt]))
theorem run_ok (ops : List IovaOp) : ∀ s, ValidIovaRcache s → ValidIovaRcache (runIovaRcache s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mSz dCap : Nat) : ValidIovaRcache (initIovaRcache mSz dCap) := by
  first | (simp [ValidIovaRcache, initIovaRcache, sumMagLens, mtt]; done) | grind [ValidIovaRcache, initIovaRcache, sumMagLens, mtt] | (simp [ValidIovaRcache, initIovaRcache, sumMagLens, mtt]; omega)
theorem reach_ok (mSz dCap : Nat) (ops : List IovaOp) : ValidIovaRcache (runIovaRcache (initIovaRcache mSz dCap) ops) := run_ok ops _ (init_ok mSz dCap)
grind_pattern reach_ok => runIovaRcache (initIovaRcache mSz dCap) ops

theorem rz (ops : List IovaOp) : ∀ s, ValidIovaRcache s → ValidIovaRcache (runIovaRcache s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIovaRcache, initIovaRcache, sumMagLens, mtt]; done) | grind [ValidIovaRcache, initIovaRcache, sumMagLens, mtt] | (simp [ValidIovaRcache, initIovaRcache, sumMagLens, mtt]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIovaRcache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumMagLens, mtt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIovaRcache]) <;> (repeat' split) <;> first | rfl | grind [sumMagLens, mtt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIovaRcache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumMagLens, mtt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIovaRcache]) <;> (repeat' split) <;> first | rfl | grind [sumMagLens, mtt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIovaRcache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumMagLens, mtt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIovaRcache]) <;> (repeat' split) <;> first | rfl | grind [sumMagLens, mtt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIovaRcache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumMagLens, mtt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIovaRcache]) <;> (repeat' split) <;> first | rfl | grind [sumMagLens, mtt]))
  · grind [ValidIovaRcache, stepIovaRcache, sumMagLens, mtt]
  · grind [ValidIovaRcache, stepIovaRcache, sumMagLens, mtt]
  · grind [ValidIovaRcache, stepIovaRcache, sumMagLens, mtt]
  · (simp_all [sumMagLens, initIovaRcache, stepIovaRcache, runIovaRcache, ValidIovaRcache, iovaWitnessTrace, mtt]; done)
  · (simp_all [sumMagLens, initIovaRcache, stepIovaRcache, runIovaRcache, ValidIovaRcache, iovaWitnessTrace, mtt]; done)
  · rfl
  · rfl
  · rfl
  · grind [ValidIovaRcache, stepIovaRcache, sumMagLens, mtt]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
