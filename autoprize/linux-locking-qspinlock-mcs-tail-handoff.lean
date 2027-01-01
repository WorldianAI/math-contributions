/-
  AutoPrize (autoprize.org), problem linux-locking-qspinlock-mcs-tail-handoff
  Accepted 2026-12-31, proof id 59778, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--w114
theorem ndi (l : List CpuId) : NoDupCpu l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupCpu]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem ndp (x : CpuId) (l m : List CpuId) (p : m.Perm (x :: l)) (h : NoDupCpu l) (hx : x ∉ l) : NoDupCpu m := by
  rw [ndi, p.nodup_iff, List.nodup_cons, ← ndi]; exact ⟨hx, h⟩
--nohint ndi
--nohint ndp

theorem iu (s : QspinState) (c : CpuId) (h : ¬ inUse s c = true) : c ∉ allParticipants s := by
  unfold inUse at h; unfold allParticipants; cases h1 : s.locked <;> cases h2 : s.pending <;> simp_all [optList] <;> grind
theorem eq1 (s t : QspinState) (n : CpuId) (h1 : t.locked = s.locked) (h2 : t.pending = s.pending) (h3 : t.mcsQueue = s.mcsQueue ++ [n]) (h : NoDupCpu (allParticipants s)) (hm : ¬ inUse s n = true) : NoDupCpu (allParticipants t) := by
  refine ndp n (allParticipants s) _ ?_ h (iu _ _ hm)
  simp only [allParticipants, h1, h2, h3, ← List.append_assoc]; exact List.perm_append_singleton _ _
theorem eq2 (s t : QspinState) (n : CpuId) (h1 : t.locked = s.locked) (h2 : t.pending = some n) (h3 : t.mcsQueue = s.mcsQueue) (h4 : s.pending = none) (h : NoDupCpu (allParticipants s)) (hm : ¬ inUse s n = true) : NoDupCpu (allParticipants t) := by
  refine ndp n (allParticipants s) _ ?_ h (iu _ _ hm)
  simp only [allParticipants, h1, h2, h3, h4, optList, List.append_nil, List.append_assoc, List.singleton_append]; exact List.perm_middle
--nohint iu
--nohint eq1
--nohint eq2
--stepalt exact eq1 s _ _ rfl rfl rfl h.1 (by assumption)
--stepalt exact eq2 s _ _ rfl rfl rfl (by simp_all) h.1 (by assumption)

theorem step_ok (s : QspinState) (op : QspinOp) (h : ValidQspin s) : ValidQspin (stepQspin s op) := by
  simp only [ValidQspin] at h
  cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidQspin]); (repeat' apply And.intro) <;> first | omega | (exact eq1 s _ _ rfl rfl rfl h.1 (by assumption)) | (exact eq2 s _ _ rfl rfl rfl (by simp_all) h.1 (by assumption)) | grind [ValidQspin, NoDupCpu, optList, allParticipants, inUse] | grind (splits := 20) [ValidQspin, Option.isSome, NoDupCpu, optList, allParticipants, inUse, cases CpuId] | (simp_all; done) | ((cases hq0 : s.locked <;> cases hq1 : s.pending) <;> simp_all [Option.isSome] <;> grind [ValidQspin, NoDupCpu, optList, allParticipants, inUse, cases CpuId]) | ((cases hq0 : s.locked <;> cases hq1 : s.pending) <;> grind [ValidQspin, Option.isSome, NoDupCpu, optList, allParticipants, inUse, cases CpuId]) | (simp_all [Option.isSome]; grind [NoDupCpu, optList, allParticipants, inUse]) | grind (splits := 25) (ematch := 10) [ValidQspin, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupCpu, optList, allParticipants, inUse, cases CpuId]))
theorem run_ok (ops : List QspinOp) : ∀ s, ValidQspin s → ValidQspin (runQspin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidQspin (initQspin ) := by
  first | (simp [ValidQspin, initQspin, NoDupCpu, optList, allParticipants, inUse]; done) | grind [ValidQspin, initQspin, NoDupCpu, optList, allParticipants, inUse] | (simp [ValidQspin, initQspin, NoDupCpu, optList, allParticipants, inUse]; omega)
theorem reach_ok  (ops : List QspinOp) : ValidQspin (runQspin (initQspin ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runQspin (initQspin ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQspin, initQspin, NoDupCpu, optList, allParticipants, inUse]; done) | grind [ValidQspin, initQspin, NoDupCpu, optList, allParticipants, inUse] | (simp [ValidQspin, initQspin, NoDupCpu, optList, allParticipants, inUse]; omega))
  · ((try simp only [stepQspin]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidQspin, stepQspin, NoDupCpu, optList, allParticipants, inUse])
  · ((try simp only [stepQspin]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidQspin, stepQspin, NoDupCpu, optList, allParticipants, inUse])
  · ((try simp only [stepQspin]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidQspin, stepQspin, NoDupCpu, optList, allParticipants, inUse])
  · ((try simp only [stepQspin]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidQspin, stepQspin, NoDupCpu, optList, allParticipants, inUse])
  · (simp_all [NoDupCpu, optList, allParticipants, inUse, initQspin, stepQspin, runQspin, ValidQspin, qspinWitnessTrace]; done)
  · (simp_all [NoDupCpu, optList, allParticipants, inUse, initQspin, stepQspin, runQspin, ValidQspin, qspinWitnessTrace]; done)
  · (simp_all [NoDupCpu, optList, allParticipants, inUse, initQspin, stepQspin, runQspin, ValidQspin, qspinWitnessTrace]; done)
  · (simp_all [NoDupCpu, optList, allParticipants, inUse, initQspin, stepQspin, runQspin, ValidQspin, qspinWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupCpu, optList, allParticipants, inUse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [NoDupCpu, optList, allParticipants, inUse]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupCpu, optList, allParticipants, inUse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [NoDupCpu, optList, allParticipants, inUse]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupCpu, optList, allParticipants, inUse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [NoDupCpu, optList, allParticipants, inUse]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupCpu, optList, allParticipants, inUse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [NoDupCpu, optList, allParticipants, inUse]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupCpu, optList, allParticipants, inUse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [NoDupCpu, optList, allParticipants, inUse]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupCpu, optList, allParticipants, inUse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [NoDupCpu, optList, allParticipants, inUse]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupCpu, optList, allParticipants, inUse])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [NoDupCpu, optList, allParticipants, inUse]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
