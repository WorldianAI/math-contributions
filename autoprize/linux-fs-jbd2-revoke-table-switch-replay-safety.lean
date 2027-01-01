/-
  AutoPrize (autoprize.org), problem linux-fs-jbd2-revoke-table-switch-replay-safety
  Accepted 2026-12-30, proof id 59609, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem rmBlk_mem (k : Nat) (l : List RevokeRec) (x : RevokeRec) (h : x ∈ rmBlk k l) : x ∈ l := by
  induction l <;> first | grind [rmBlk] | grind (splits := 20) [rmBlk, Option.isSome]
theorem NoDupBlks_rmBlk (k : Nat) (l : List RevokeRec) (h : NoDupBlks l) : NoDupBlks (rmBlk k l) := by
  induction l <;> first | grind [rmBlk, NoDupBlks, rmBlk_mem] | grind (splits := 20) [rmBlk, NoDupBlks, rmBlk_mem, Option.isSome]
theorem rmBlk_ne (k : Nat) (l : List RevokeRec) (x : RevokeRec) (hn : NoDupBlks l) (h : x ∈ rmBlk k l) : x.blkNr ≠ k := by
  induction l <;> first | grind [rmBlk, NoDupBlks, rmBlk_mem] | grind (splits := 20) [rmBlk, NoDupBlks, rmBlk_mem, Option.isSome]
theorem NoDupBlks_append (l : List RevokeRec) (a : RevokeRec) (h : NoDupBlks l) (h2 : ∀ x ∈ l, x.blkNr ≠ a.blkNr) : NoDupBlks (l ++ [a]) := by
  induction l <;> first | grind [NoDupBlks] | grind (splits := 20) [NoDupBlks, Option.isSome]
theorem NoDupBlks_cat_blkNr (l m : List RevokeRec) : NoDupBlks (l ++ m) ↔ NoDupBlks l ∧ NoDupBlks m ∧ ∀ x ∈ l, ∀ y ∈ m, x.blkNr ≠ y.blkNr := by
  induction l <;> first | grind [NoDupBlks] | grind (splits := 20) [NoDupBlks, Option.isSome]
theorem hasBlk_ex_blkNr (k : Nat) (l : List RevokeRec) : hasBlk k l = true ↔ ∃ e ∈ l, e.blkNr = k := by
  induction l <;> first | grind [hasBlk] | grind (splits := 20) [hasBlk, Option.isSome]
theorem hasBlk_gx (blk : Nat) (l : List RevokeRec) : hasBlk blk l = true ↔ ∃ x ∈ l, (x.blkNr == blk) := by
  induction l <;> first | grind [hasBlk] | grind (splits := 20) [hasBlk, Option.isSome]
theorem rmBlk_gm (blk : Nat) (l : List RevokeRec) (x : RevokeRec) (h : x ∈ rmBlk blk l) : x ∈ l := by
  induction l <;> first | grind [rmBlk] | grind (splits := 20) [rmBlk, Option.isSome]
theorem rmBlk_gi (blk : Nat) (l : List RevokeRec) (x : RevokeRec) : x ∈ rmBlk blk l ↔ x ∈ l ∧ ¬(x.blkNr == blk) := by
  induction l <;> first | grind [rmBlk] | grind (splits := 20) [rmBlk, Option.isSome]
theorem isRevokedAt_gx (blk replayTid : Nat) (l : List RevokeRec) : isRevokedAt blk replayTid l = true ↔ ∃ x ∈ l, ((x.blkNr == blk && replayTid ≤ x.revTid)) := by
  induction l <;> first | grind [isRevokedAt] | grind (splits := 20) [isRevokedAt, Option.isSome]
theorem hasBlk_app_or (blk : Nat) (l m : List RevokeRec) : hasBlk blk (l ++ m) = (hasBlk blk l || hasBlk blk m) := by
  induction l <;> first | grind [hasBlk] | grind (splits := 20) [hasBlk, Option.isSome]
theorem isRevokedAt_app_or (blk replayTid : Nat) (l m : List RevokeRec) : isRevokedAt blk replayTid (l ++ m) = (isRevokedAt blk replayTid l || isRevokedAt blk replayTid m) := by
  induction l <;> first | grind [isRevokedAt] | grind (splits := 20) [isRevokedAt, Option.isSome]
theorem step_ok (s : Jbd2RevokeState) (op : RevokeOp) (h : ValidRevoke s) : ValidRevoke (stepRevoke s op) := by
  simp only [ValidRevoke] at h
  cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRevoke]); (repeat' apply And.intro) <;> first | omega | grind [ValidRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or] | grind (splits := 20) [ValidRevoke, Option.isSome, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]) | ((skip) <;> grind [ValidRevoke, Option.isSome, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]) | (simp_all [Option.isSome]; grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]) | grind (splits := 25) (ematch := 10) [ValidRevoke, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]))
theorem run_ok (ops : List RevokeOp) : ∀ s, ValidRevoke s → ValidRevoke (runRevoke s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRevoke (initRevoke ) := by
  first | (simp [ValidRevoke, initRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]; done) | grind [ValidRevoke, initRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or] | (simp [ValidRevoke, initRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]; omega)
theorem reach_ok  (ops : List RevokeOp) : ValidRevoke (runRevoke (initRevoke ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRevoke (initRevoke ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRevoke, initRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]; done) | grind [ValidRevoke, initRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or] | (simp [ValidRevoke, initRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]; omega))
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]
       | cons op t ih =>
         simp only [runRevoke] at *
         have h1 := ih (stepRevoke s op)
         cases op <;> simp only [stepRevoke] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or])
  · grind [ValidRevoke, stepRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]
  · grind [ValidRevoke, stepRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]
  · grind [ValidRevoke, stepRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]
  · grind [ValidRevoke, stepRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]
  · grind [ValidRevoke, stepRevoke, hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]
  · rfl
  · rfl
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> first | rfl | grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> first | rfl | grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> first | rfl | grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> first | rfl | grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRevoke]) <;> (repeat' split) <;> first | rfl | grind [hasBlk, rmBlk, isRevokedAt, allRevokes, NoDupBlks, rmBlk_mem, NoDupBlks_rmBlk, rmBlk_ne, NoDupBlks_append, NoDupBlks_cat_blkNr, hasBlk_ex_blkNr, hasBlk_gx, rmBlk_gm, rmBlk_gi, isRevokedAt_gx, hasBlk_app_or, isRevokedAt_app_or]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
