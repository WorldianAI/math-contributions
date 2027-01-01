/-
  AutoPrize (autoprize.org), problem linux-rcu-rcuscale-gp-seq-phase-cb-batch-bound
  Accepted 2026-12-31, proof id 60799, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumDoneBatches_app_add (curSeq : Nat) (l m : List CbBatch) : sumDoneBatches curSeq (l ++ m) = sumDoneBatches curSeq l + sumDoneBatches curSeq m := by
  induction l <;> first | grind [sumDoneBatches] | grind (splits := 20) [sumDoneBatches, Option.isSome]
theorem sumActiveBatches_app_add (curSeq : Nat) (l m : List CbBatch) : sumActiveBatches curSeq (l ++ m) = sumActiveBatches curSeq l + sumActiveBatches curSeq m := by
  induction l <;> first | grind [sumActiveBatches] | grind (splits := 20) [sumActiveBatches, Option.isSome]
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
theorem sumDoneBatches_ml_hh (curSeq0 : Nat) (l : List CbBatch) (e : CbBatch) (h : e ∈ l) : sumDoneBatches curSeq0 [e] ≤ sumDoneBatches curSeq0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumDoneBatches]; omega
                    · have := ih g; simp only [sumDoneBatches] at *; omega
grind_pattern sumDoneBatches_ml_hh => sumDoneBatches curSeq0 l, e ∈ l
theorem sumActiveBatches_ml_hh (curSeq0 : Nat) (l : List CbBatch) (e : CbBatch) (h : e ∈ l) : sumActiveBatches curSeq0 [e] ≤ sumActiveBatches curSeq0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumActiveBatches]; omega
                    · have := ih g; simp only [sumActiveBatches] at *; omega
grind_pattern sumActiveBatches_ml_hh => sumActiveBatches curSeq0 l, e ∈ l
--auto
theorem s1 (c : Nat) (l : List CbBatch) (x : CbBatch) : sumDoneBatches c (l ++ [x]) = sumDoneBatches c l + sumDoneBatches c [x] ∧ sumActiveBatches c (l ++ [x]) = sumActiveBatches c l + sumActiveBatches c [x] := by
  induction l with
  | nil => simp [sumDoneBatches, sumActiveBatches]
  | cons a t ih => simp only [List.cons_append, sumDoneBatches, sumActiveBatches] at ih ⊢; exact ⟨by omega, by omega⟩
theorem cg (g p q : Nat) (l : List CbBatch) (hp : p < 4) (hq : q < 4) (h : ∀ b ∈ l, b.targetGpSeq % 4 = 0) : sumDoneBatches (g * 4 + p) l = sumDoneBatches (g * 4 + q) l ∧ sumActiveBatches (g * 4 + p) l = sumActiveBatches (g * 4 + q) l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => have i := ih (fun b m => h b (List.mem_cons_of_mem _ m)); have m := h a (by simp)
                   have e : rcuSeqDone (g * 4 + p) a.targetGpSeq = rcuSeqDone (g * 4 + q) a.targetGpSeq := by simp only [rcuSeqDone, decide_eq_decide]; omega
                   simp only [sumDoneBatches, sumActiveBatches, e, i.1, i.2]; exact ⟨trivial, trivial⟩
theorem ad (c d : Nat) (l : List CbBatch) (h : ∀ b ∈ l, b.targetGpSeq ≤ c) : sumDoneBatches c l = sumDoneBatches d l + sumActiveBatches d l ∧ sumActiveBatches c l = 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => have i := ih (fun b m => h b (List.mem_cons_of_mem _ m)); have m := h a (by simp)
                   have e : rcuSeqDone c a.targetGpSeq = true := decide_eq_true m
                   simp only [sumDoneBatches, sumActiveBatches, e, i.1, i.2]; cases rcuSeqDone d a.targetGpSeq <;> simp <;> omega
theorem pc (p : GpPhase) : phaseCode p < 4 := by cases p <;> decide
theorem G (s : RcuScaleState) (h : ValidRcuScale s) (q : Nat) (l : q < 4) : sumDoneBatches (s.gpNum * 4 + q) s.batchLog = s.completedCbs ∧ sumActiveBatches (s.gpNum * 4 + q) s.batchLog = s.activeCbs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have e := cg s.gpNum q (phaseCode s.phase) s.batchLog l (pc _) (fun b m => (h8 b m).2.1)
  exact ⟨e.1.trans h9, e.2.trans h10⟩
theorem ini (n : Nat) (h : 0 < n) : ValidRcuScale (initRcuScale n) := by simp [ValidRcuScale, initRcuScale, sumDoneBatches, sumActiveBatches, h]
theorem ne (p q : GpPhase) (h : ¬ (p != q) = true) : p = q := by simpa using h
theorem ra (s : RcuScaleState) (a b : List RcuScaleOp) : runRcuScale s (a ++ b) = runRcuScale (runRcuScale s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons c t ih => exact ih _
theorem rq (k : Nat) (t : RcuScaleState) (h : t.phase = .wait) (q : t.qsRemaining = k) : runRcuScale t (repeatQs k) = { t with qsRemaining := 0 } := by
  induction k generalizing t with
  | zero => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := t; cases q; rfl
  | succ k ih => have e : stepRcuScale t .reportQs = { t with qsRemaining := k } := by simp [stepRcuScale, h, q]
                 show runRcuScale (stepRcuScale t .reportQs) (repeatQs k) = _; rw [e, ih { t with qsRemaining := k } h rfl]
theorem fg (s : RcuScaleState) (h : ValidRcuScale s) (z : s.phase = .idle) : (runRcuScale s (fullGpOps s.numCpus)).phase = .idle ∧ gpSeq (runRcuScale s (fullGpOps s.numCpus)) = gpSeq s + 4 ∧ (runRcuScale s (fullGpOps s.numCpus)).completedCbs = s.completedCbs + s.pendingCbs ∧ (runRcuScale s (fullGpOps s.numCpus)).pendingCbs = 0 ∧ (runRcuScale s (fullGpOps s.numCpus)).activeCbs = 0 := by
  have e : ∃ t, runRcuScale s [.startGp, .finishInit] = t ∧ t.phase = .wait ∧ t.qsRemaining = s.numCpus ∧ t.gpNum = s.gpNum ∧ t.completedCbs = s.completedCbs ∧ t.activeCbs = s.pendingCbs ∧ t.pendingCbs = 0 := by
    refine ⟨_, rfl, ?_⟩; simp [runRcuScale, stepRcuScale, z]
  obtain ⟨t, e, a1, a2, a3, a4, a5, a6⟩ := e
  have f : runRcuScale s (fullGpOps s.numCpus) = { t with qsRemaining := 0, phase := .idle, gpNum := t.gpNum + 1, completedCbs := t.completedCbs + t.activeCbs, activeCbs := 0, completedGpCount := t.completedGpCount + 1 } := by
    rw [fullGpOps, ra, ra, e, rq _ t a1 a2]; simp [runRcuScale, stepRcuScale, a1]
  rw [f]; refine ⟨rfl, ?_, by show t.completedCbs + t.activeCbs = _; rw [a4, a5], a6, rfl⟩
  show (t.gpNum + 1) * 4 + 0 = s.gpNum * 4 + phaseCode s.phase + 4; rw [a3, z]; show _ = s.gpNum * 4 + 0 + 4; omega
--nohint s1
--nohint cg
--nohint ad
--nohint pc
--nohint G
--nohint ne
--nohint ra
--nohint rq
--nohint fg

set_option maxHeartbeats 0 in
theorem step_ok (s : RcuScaleState) (op : RcuScaleOp) (h : ValidRcuScale s) : ValidRcuScale (stepRcuScale s op) := by
  have hv0 := h
  simp only [ValidRcuScale] at h
  cases op <;> (try simp only [stepRcuScale]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRcuScale]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind [phaseCode, sumDoneBatches, gpSeq, sumDoneBatches_app_add]
  · grind [phaseCode, sumActiveBatches, gpSeq, sumActiveBatches_app_add]
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · show sumDoneBatches (s.gpNum * 4 + 1) (s.batchLog ++ [_]) = _
    rw [(s1 _ _ _).1, (G s h 1 (by decide)).1]; simp [sumDoneBatches, rcuSeqDone]; omega
  · rename_i z _; have z := ne _ _ z; have a := (h.2.2.2.1 z).1
    show sumActiveBatches (s.gpNum * 4 + 1) (s.batchLog ++ [_]) = s.pendingCbs
    rw [(s1 _ _ _).2, (G s h 1 (by decide)).2, a]; simp [sumActiveBatches, rcuSeqDone]; omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · exact (G s h 1 (by decide)).1
  · rename_i z y; have z := ne _ _ z; have a := (h.2.2.2.1 z).1; have q := (G s h 1 (by decide)).2
    show sumActiveBatches (s.gpNum * 4 + 1) s.batchLog = s.pendingCbs; omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · exact (G s h 2 (by decide)).1
  · exact (G s h 2 (by decide)).2
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind [phaseCode, sumDoneBatches, gpSeq, sumDoneBatches_app_add]
  · grind [phaseCode, sumActiveBatches, gpSeq, sumActiveBatches_app_add]
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · exact (G s h 3 (by decide)).1
  · exact (G s h 3 (by decide)).2
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · rename_i z; have z := ne _ _ z; have q := G s h 0 (by decide)
    have k := ad ((s.gpNum + 1) * 4) (s.gpNum * 4 + 0) s.batchLog (fun b m => (h.2.2.2.2.2.2.2.1 b m).2.2.2 (by rw [z]; decide))
    rw [q.1, q.2] at k; exact k.1
  · rename_i z; have z := ne _ _ z
    exact (ad ((s.gpNum + 1) * 4) (s.gpNum * 4 + 0) s.batchLog (fun b m => (h.2.2.2.2.2.2.2.1 b m).2.2.2 (by rw [z]; decide))).2
theorem run_ok (ops : List RcuScaleOp) : ∀ s, ValidRcuScale s → ValidRcuScale (runRcuScale s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRcuScale, initRcuScale, phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, repeatQs, fullGpOps, sumDoneBatches_app_add, sumActiveBatches_app_add, ini]; done) | grind [ValidRcuScale, initRcuScale, phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, repeatQs, fullGpOps, sumDoneBatches_app_add, sumActiveBatches_app_add, ini] | (simp [ValidRcuScale, initRcuScale, phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, repeatQs, fullGpOps, sumDoneBatches_app_add, sumActiveBatches_app_add, ini]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcuScale]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, repeatQs, fullGpOps, sumDoneBatches_app_add, sumActiveBatches_app_add, ini])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcuScale]) <;> (repeat' split) <;> first | rfl | grind [phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, repeatQs, fullGpOps, sumDoneBatches_app_add, sumActiveBatches_app_add, ini]))
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runRcuScale, phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, repeatQs, fullGpOps, sumDoneBatches_app_add, sumActiveBatches_app_add, ini]
       | cons op t ih =>
         simp only [runRcuScale] at *
         have h1 := ih (stepRcuScale s op)
         cases op <;> simp only [stepRcuScale] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRcuScale, phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, repeatQs, fullGpOps, sumDoneBatches_app_add, sumActiveBatches_app_add, ini])
  · (simp_all [phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, initRcuScale, stepRcuScale, runRcuScale, repeatQs, fullGpOps, ValidRcuScale, rcuScaleWitnessTrace, sumDoneBatches_app_add, sumActiveBatches_app_add, ini]; done)
  · (simp_all [phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, initRcuScale, stepRcuScale, runRcuScale, repeatQs, fullGpOps, ValidRcuScale, rcuScaleWitnessTrace, sumDoneBatches_app_add, sumActiveBatches_app_add, ini]; done)
  · (simp_all [phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, initRcuScale, stepRcuScale, runRcuScale, repeatQs, fullGpOps, ValidRcuScale, rcuScaleWitnessTrace, sumDoneBatches_app_add, sumActiveBatches_app_add, ini]; done)
  · grind [ValidRcuScale, stepRcuScale, phaseCode, rcuSeqDone, sumDoneBatches, sumActiveBatches, gpSeq, repeatQs, fullGpOps, sumDoneBatches_app_add, sumActiveBatches_app_add, ini]
  · rename_i n ops h; exact Nat.le_of_eq (run_ok ops _ (ini _ h)).2.2.2.2.2.2.2.2.1
  · rename_i n ops h; have := (run_ok ops _ (ini _ h)).2.2.2.2.2.2.1; omega
  · exact (fg _ (by assumption) (by assumption)).1
  · exact (fg _ (by assumption) (by assumption)).2.1
  · exact (fg _ (by assumption) (by assumption)).2.2.1
  · exact (fg _ (by assumption) (by assumption)).2.2.2.1
  · exact (fg _ (by assumption) (by assumption)).2.2.2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
