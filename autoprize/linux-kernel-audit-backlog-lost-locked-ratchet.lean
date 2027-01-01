/-
  AutoPrize (autoprize.org), problem linux-kernel-audit-backlog-lost-locked-ratchet
  Accepted 2026-12-31, proof id 60001, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem StrictAscSeq_so (a : AuditRecord) (l : List AuditRecord) : StrictAscSeq (a :: l) ↔ (∀ x ∈ l, a.seq < x.seq) ∧ StrictAscSeq l := by
  induction l generalizing a <;> first | grind [StrictAscSeq] | grind (splits := 20) [StrictAscSeq, Option.isSome]
theorem StrictAscSeq_st (a : AuditRecord) (l : List AuditRecord) (h : StrictAscSeq (a :: l)) : StrictAscSeq l := by
  induction l <;> first | grind [StrictAscSeq] | grind (splits := 20) [StrictAscSeq, Option.isSome]
theorem StrictAscSeq_sa (b : AuditRecord) (l : List AuditRecord) (h : StrictAscSeq l) (h2 : ∀ x ∈ l, x.seq < b.seq) : StrictAscSeq (l ++ [b]) := by
  induction l <;> first | grind [StrictAscSeq, StrictAscSeq_so] | grind (splits := 20) [StrictAscSeq, StrictAscSeq_so, Option.isSome]
--auto
theorem adz (ops : List AuditOp) : ∀ s : AuditState, s.queue.length ≤ s.backlogLimit → s.queue.length + s.drainedTotal + s.lostTotal = s.emittedTotal → (runAudit s ops).queue.length ≤ (runAudit s ops).backlogLimit ∧ (runAudit s ops).queue.length + (runAudit s ops).drainedTotal + (runAudit s ops).lostTotal = (runAudit s ops).emittedTotal := by
  induction ops with
  | nil => intro s h1 h2; exact ⟨h1, h2⟩
  | cons o r ih => intro s h1 h2; refine ih _ ?_ ?_ <;> cases o <;> simp only [stepAudit] <;> (repeat' split) <;> simp_all <;> omega
--nohint adz

theorem step_ok (s : AuditState) (op : AuditOp) (h : ValidAudit s) : ValidAudit (stepAudit s op) := by
  simp only [ValidAudit] at h
  cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidAudit]); (repeat' apply And.intro) <;> first | omega | grind [ValidAudit, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa] | grind (splits := 20) [ValidAudit, Option.isSome, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa, cases AuditEnabled] | (simp_all; done) | ((cases hq0 : s.enabled <;> cases hq1 : s.lastDrained) <;> simp_all [Option.isSome] <;> grind [ValidAudit, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa, cases AuditEnabled]) | ((cases hq0 : s.enabled <;> cases hq1 : s.lastDrained) <;> grind [ValidAudit, Option.isSome, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa, cases AuditEnabled]) | (simp_all [Option.isSome]; grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]) | grind (splits := 25) (ematch := 10) [ValidAudit, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa, cases AuditEnabled]))
theorem run_ok (ops : List AuditOp) : ∀ s, ValidAudit s → ValidAudit (runAudit s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidAudit, initAudit, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]; done) | grind [ValidAudit, initAudit, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa] | (simp [ValidAudit, initAudit, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]; omega))
  · rename_i l ops h
    exact (adz ops _ (by simp [initAudit]) rfl).1
  · rename_i l ops h
    exact (adz ops _ (by simp [initAudit]) rfl).2
  · (simp_all [StrictAscSeq, initAudit, stepAudit, runAudit, ValidAudit, auditWitnessTrace, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]; done)
  · (simp_all [StrictAscSeq, initAudit, stepAudit, runAudit, ValidAudit, auditWitnessTrace, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]; done)
  · (simp_all [StrictAscSeq, initAudit, stepAudit, runAudit, ValidAudit, auditWitnessTrace, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]; done)
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAudit, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]
       | cons op t ih =>
         simp only [runAudit] at *
         have h1 := ih (stepAudit s op)
         cases op <;> simp only [stepAudit] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAudit, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAudit, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]
       | cons op t ih =>
         simp only [runAudit] at *
         have h1 := ih (stepAudit s op)
         cases op <;> simp only [stepAudit] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAudit, StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa])
  · (simp_all [StrictAscSeq, initAudit, stepAudit, runAudit, ValidAudit, auditWitnessTrace, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]; done)
  · (simp_all [StrictAscSeq, initAudit, stepAudit, runAudit, ValidAudit, auditWitnessTrace, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]; done)
  · (simp_all [StrictAscSeq, initAudit, stepAudit, runAudit, ValidAudit, auditWitnessTrace, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]; done)
  · (simp_all [StrictAscSeq, initAudit, stepAudit, runAudit, ValidAudit, auditWitnessTrace, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> first | rfl | grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> first | rfl | grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> first | rfl | grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> first | rfl | grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAudit]) <;> (repeat' split) <;> first | rfl | grind [StrictAscSeq, StrictAscSeq_so, StrictAscSeq_st, StrictAscSeq_sa]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
