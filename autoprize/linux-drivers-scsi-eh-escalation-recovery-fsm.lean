/-
  AutoPrize (autoprize.org), problem linux-drivers-scsi-eh-escalation-recovery-fsm
  Accepted 2026-12-30, proof id 59618, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : ScsiEhState) (op : ScsiEhOp) (h : ValidScsiEh s) : ValidScsiEh (stepScsiEh s op) := by
  obtain ⟨hs, el, a, f, sb, c, ea, er, eo, es, rc, rj⟩ := s
  cases hs <;> cases el <;> cases op <;> simp [stepScsiEh, nextLevel, ValidScsiEh] at h ⊢ <;> (repeat' split) <;> first | omega | (simp_all; done) | (simp_all; omega) | grind
theorem off1 (s : ScsiEhState) (op : ScsiEhOp) (h : ValidScsiEh s) (h2 : s.hostState = .offline) : (stepScsiEh s op).hostState = .offline := by
  obtain ⟨hs, el, a, f, sb, c, ea, er, eo, es, rc, rj⟩ := s
  cases hs <;> cases el <;> cases op <;> simp [stepScsiEh, nextLevel, ValidScsiEh] at h h2 ⊢ <;> (repeat' split) <;> first | rfl | omega | (simp_all; done) | (simp_all; omega) | grind
--nohint off1


theorem run_ok (ops : List ScsiEhOp) : ∀ s, ValidScsiEh s → ValidScsiEh (runScsiEh s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidScsiEh (initScsiEh ) := by
  first | (simp [ValidScsiEh, initScsiEh, levelRank, nextLevel]; done) | grind [ValidScsiEh, initScsiEh, levelRank, nextLevel] | (simp [ValidScsiEh, initScsiEh, levelRank, nextLevel]; omega)
theorem reach_ok  (ops : List ScsiEhOp) : ValidScsiEh (runScsiEh (initScsiEh ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runScsiEh (initScsiEh ) ops

theorem offr (ops : List ScsiEhOp) : ∀ s, ValidScsiEh s → s.hostState = .offline → ValidScsiEh (runScsiEh s ops) ∧ (runScsiEh s ops).hostState = .offline := by
  induction ops with
  | nil => intro s h h2; exact ⟨h, h2⟩
  | cons a t ih => intro s h h2; exact ih _ (step_ok _ _ h) (off1 _ _ h h2)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidScsiEh, initScsiEh, levelRank, nextLevel]; done) | grind [ValidScsiEh, initScsiEh, levelRank, nextLevel] | (simp [ValidScsiEh, initScsiEh, levelRank, nextLevel]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, nextLevel])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | rfl | grind [levelRank, nextLevel]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, nextLevel])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | rfl | grind [levelRank, nextLevel]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, nextLevel])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | rfl | grind [levelRank, nextLevel]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, nextLevel])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | rfl | grind [levelRank, nextLevel]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, nextLevel])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | rfl | grind [levelRank, nextLevel]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, nextLevel])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | rfl | grind [levelRank, nextLevel]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, nextLevel])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiEh]) <;> (repeat' split) <;> first | rfl | grind [levelRank, nextLevel]))
  · (simp_all [levelRank, nextLevel, initScsiEh, stepScsiEh, runScsiEh, ValidScsiEh, scsiEhWitnessTrace]; done)
  · (simp_all [levelRank, nextLevel, initScsiEh, stepScsiEh, runScsiEh, ValidScsiEh, scsiEhWitnessTrace]; done)
  · (simp_all [levelRank, nextLevel, initScsiEh, stepScsiEh, runScsiEh, ValidScsiEh, scsiEhWitnessTrace]; done)
  · grind [ValidScsiEh, stepScsiEh, levelRank, nextLevel]
  · grind [ValidScsiEh, stepScsiEh, levelRank, nextLevel]
  · grind [ValidScsiEh, stepScsiEh, levelRank, nextLevel]
  · grind [ValidScsiEh, stepScsiEh, levelRank, nextLevel]
  · rename_i s h1 h2 h3 h4 h5
    obtain ⟨hs, el, a, f, sb, c, ea, er, eo, es, rc, rj⟩ := s
    cases el <;> simp_all [stepScsiEh, nextLevel]
  · rename_i s h1 h2 h3 h4 h5
    obtain ⟨hs, el, a, f, sb, c, ea, er, eo, es, rc, rj⟩ := s
    cases el <;> simp_all [stepScsiEh, nextLevel, levelRank]
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runScsiEh, levelRank, nextLevel]
       | cons op t ih =>
         simp only [runScsiEh] at *
         have h1 := ih (stepScsiEh s op)
         cases op <;> simp only [stepScsiEh] at * <;> (repeat' split at *) <;> first | omega | grind [ValidScsiEh, levelRank, nextLevel])
  · rename_i s ops h h2
    have h3 := offr ops s h h2
    exact (h3.1.2.2.1 h3.2).1
  · rename_i s ops h h2
    have h3 := offr ops s h h2
    exact (h3.1.2.2.1 h3.2).2.1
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
  · decide +kernel
  · decide +kernel
