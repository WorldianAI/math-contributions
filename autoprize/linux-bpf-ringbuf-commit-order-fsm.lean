/-
  AutoPrize (autoprize.org), problem linux-bpf-ringbuf-commit-order-fsm
  Accepted 2026-12-31, proof id 60149, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allAligned_mem (l : List RingRecord) (e : RingRecord) (h : allAligned l) (hm : e ∈ l) : hdrSize ≤ e.bytes ∧ e.bytes % 8 = 0 := by
  induction l <;> first | grind [allAligned] | grind (splits := 20) [allAligned, Option.isSome]
theorem queueBytes_append (l m : List RingRecord) : queueBytes (l ++ m) = queueBytes l + queueBytes m := by
  induction l <;> first | grind [queueBytes] | grind (splits := 20) [queueBytes, Option.isSome]
theorem allAligned_append (l m : List RingRecord) : allAligned (l ++ m) ↔ allAligned l ∧ allAligned m := by
  induction l <;> first | grind [allAligned] | grind (splits := 20) [allAligned, Option.isSome]
theorem allAligned_cat (l m : List RingRecord) : allAligned (l ++ m) ↔ allAligned l ∧ allAligned m := by
  induction l <;> first | grind [allAligned] | grind (splits := 20) [allAligned, Option.isSome]
theorem hasRecId_ex_id (k : Nat) (l : List RingRecord) : hasRecId k l = true ↔ ∃ e ∈ l, e.id = k := by
  induction l <;> first | grind [hasRecId] | grind (splits := 20) [hasRecId, Option.isSome]
theorem idsDistinctLt_mono (k j : Nat) (l : List RingRecord) (h : idsDistinctLt k l) (hj : k ≤ j) : idsDistinctLt j l := by
  induction l <;> first | grind [idsDistinctLt] | grind (splits := 20) [idsDistinctLt, Option.isSome]
theorem idsDistinctLt_lt_id (k : Nat) (l : List RingRecord) (e : RingRecord) (h : idsDistinctLt k l) (hm : e ∈ l) : e.id < k := by
  induction l <;> first | grind [idsDistinctLt] | grind (splits := 20) [idsDistinctLt, Option.isSome]
theorem hasRecId_gx (id : Nat) (l : List RingRecord) : hasRecId id l = true ↔ ∃ x ∈ l, ((x.id == id)) := by
  induction l <;> first | grind [hasRecId] | grind (splits := 20) [hasRecId, Option.isSome]
theorem allAligned_gp  (l : List RingRecord) (x : RingRecord) (h : allAligned l) (hm : x ∈ l) : (hdrSize ≤ x.bytes ∧ x.bytes % 8 = 0) := by
  induction l <;> first | grind [allAligned] | grind (splits := 20) [allAligned, Option.isSome]
theorem queueBytes_app_add  (l m : List RingRecord) : queueBytes  (l ++ m) = queueBytes  l + queueBytes  m := by
  induction l <;> first | grind [queueBytes] | grind (splits := 20) [queueBytes, Option.isSome]
theorem hasRecId_app_or (id : Nat) (l m : List RingRecord) : hasRecId id (l ++ m) = (hasRecId id l || hasRecId id m) := by
  induction l <;> first | grind [hasRecId] | grind (splits := 20) [hasRecId, Option.isSome]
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
theorem queueBytes_ml_hh  (l : List RingRecord) (e : RingRecord) (h : e ∈ l) : queueBytes  [e] ≤ queueBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [queueBytes]; omega
                    · have := ih g; simp only [queueBytes] at *; omega
grind_pattern queueBytes_ml_hh => queueBytes  l, e ∈ l
--auto
theorem fr (i : Nat) (st : RecStatus) (l : List RingRecord) : ∀ m, finishRec i st l = some m → queueBytes m = queueBytes l ∧ (allAligned l → allAligned m) ∧ (∀ k, hasRecId k m = hasRecId k l) ∧ (∀ b, idsDistinctLt b l → idsDistinctLt b m) := by
  induction l with
  | nil => intro m h; simp [finishRec] at h
  | cons a t ih =>
    intro m h; simp only [finishRec] at h; split at h
    · split at h
      · cases h; exact ⟨rfl, id, fun _ => rfl, fun _ => id⟩
      · cases h
    · cases e : finishRec i st t with
      | none => rw [e] at h; cases h
      | some r =>
        rw [e] at h; cases h; obtain ⟨i1, i2, i3, i4⟩ := ih _ e
        refine ⟨by simp only [queueBytes, i1], fun g => ⟨g.1, g.2.1, i2 g.2.2⟩, fun k => by simp only [hasRecId, i3], fun b g => ⟨g.1, by rw [i3]; exact g.2.1, i4 b g.2.2⟩⟩
theorem ha (k : Nat) (x : RingRecord) (l : List RingRecord) : hasRecId k (l ++ [x]) = (hasRecId k l || x.id == k) := by
  induction l with
  | nil => simp [hasRecId]
  | cons a t ih => simp only [List.cons_append, hasRecId, ih, Bool.or_assoc]
theorem ia (n b : Nat) (st : RecStatus) (l : List RingRecord) (h : idsDistinctLt n l) : idsDistinctLt (n + 1) (l ++ [{ id := n, bytes := b, status := st }]) := by
  induction l with
  | nil => exact ⟨Nat.lt_succ_self _, rfl, trivial⟩
  | cons a t ih => refine ⟨Nat.lt_succ_of_lt h.1, ?_, ih h.2.2⟩; have := h.1; show hasRecId a.id (t ++ [_]) = false; rw [ha, h.2.1]; simp; omega
--nohint fr
--nohint ha
--nohint ia

set_option maxHeartbeats 0 in
theorem step_ok (s : RingbufState) (op : RingbufOp) (h : ValidRingbuf s) : ValidRingbuf (stepRingbuf s op) := by
  simp only [ValidRingbuf] at h
  cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRingbuf]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [hdrSize, align8, recSize, queueBytes, queueBytes_append, queueBytes_app_add]
  · omega
  · exact ia _ _ _ _ h.2.2.2.2.1
  · grind [hdrSize, align8, recSize, allAligned, allAligned_mem, allAligned_append, allAligned_cat, allAligned_gp]
  · omega
  · grind [hdrSize, align8, recSize, queueBytes, queueBytes_append, queueBytes_app_add]
  · omega
  · omega
  · have q := fr _ _ _ _ (by assumption); rw [q.1]; exact h.2.2.1
  · omega
  · have q := fr _ _ _ _ (by assumption); exact q.2.2.2 _ h.2.2.2.2.1
  · have q := fr _ _ _ _ (by assumption); exact q.2.1 h.2.2.2.2.2.1
  · omega
  · have q := fr _ _ _ _ (by assumption); rw [q.1]; exact h.2.2.2.2.2.2.2
  · omega
  · omega
  · have q := fr _ _ _ _ (by assumption); rw [q.1]; exact h.2.2.1
  · omega
  · have q := fr _ _ _ _ (by assumption); exact q.2.2.2 _ h.2.2.2.2.1
  · have q := fr _ _ _ _ (by assumption); exact q.2.1 h.2.2.2.2.2.1
  · omega
  · have q := fr _ _ _ _ (by assumption); rw [q.1]; exact h.2.2.2.2.2.2.2
  · omega
  · grind [queueBytes]
  · grind [queueBytes, queueBytes_append, queueBytes_app_add]
  · omega
  · grind [idsDistinctLt, idsDistinctLt_mono, idsDistinctLt_lt_id]
  · grind [allAligned, allAligned_append, allAligned_cat]
  · omega
  · grind [queueBytes, queueBytes_append, queueBytes_app_add]
  · omega
  · grind [queueBytes]
  · grind [queueBytes, queueBytes_append, queueBytes_app_add]
  · omega
  · grind [idsDistinctLt, idsDistinctLt_mono, idsDistinctLt_lt_id]
  · grind [allAligned, allAligned_append, allAligned_cat]
  · omega
  · grind [queueBytes, queueBytes_append, queueBytes_app_add]
theorem run_ok (ops : List RingbufOp) : ∀ s, ValidRingbuf s → ValidRingbuf (runRingbuf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidRingbuf (initRingbuf cap) := by
  first | (simp [ValidRingbuf, initRingbuf, hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done) | grind [ValidRingbuf, initRingbuf, hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or] | (simp [ValidRingbuf, initRingbuf, hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; omega)
theorem reach_ok (cap : Nat) (ops : List RingbufOp) : ValidRingbuf (runRingbuf (initRingbuf cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runRingbuf (initRingbuf cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRingbuf, initRingbuf, hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done) | grind [ValidRingbuf, initRingbuf, hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or] | (simp [ValidRingbuf, initRingbuf, hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; omega))
  · (simp_all [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, initRingbuf, stepRingbuf, runRingbuf, ValidRingbuf, rbWitnessOps, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done)
  · (simp_all [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, initRingbuf, stepRingbuf, runRingbuf, ValidRingbuf, rbWitnessOps, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done)
  · (simp_all [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, initRingbuf, stepRingbuf, runRingbuf, ValidRingbuf, rbWitnessOps, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done)
  · (simp_all [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, initRingbuf, stepRingbuf, runRingbuf, ValidRingbuf, rbWitnessOps, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done)
  · (simp_all [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, initRingbuf, stepRingbuf, runRingbuf, ValidRingbuf, rbWitnessOps, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done)
  · grind [ValidRingbuf, stepRingbuf, hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]
  · grind [ValidRingbuf, stepRingbuf, hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]
  · simp only [stepRingbuf]; split
    · rfl
    · exact (fr _ _ _ _ (by assumption)).1
  · grind [ValidRingbuf, stepRingbuf, hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]
  · grind [ValidRingbuf, stepRingbuf, hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]
  · simp only [stepRingbuf]; split
    · rfl
    · exact (fr _ _ _ _ (by assumption)).1
  · (simp_all [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, initRingbuf, stepRingbuf, runRingbuf, ValidRingbuf, rbWitnessOps, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done)
  · (simp_all [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, initRingbuf, stepRingbuf, runRingbuf, ValidRingbuf, rbWitnessOps, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done)
  · (simp_all [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, initRingbuf, stepRingbuf, runRingbuf, ValidRingbuf, rbWitnessOps, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done)
  · (simp_all [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, initRingbuf, stepRingbuf, runRingbuf, ValidRingbuf, rbWitnessOps, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | rfl | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | rfl | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | rfl | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | rfl | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | rfl | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | rfl | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | rfl | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | rfl | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | rfl | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRingbuf]) <;> (repeat' split) <;> first | rfl | grind [hdrSize, align8, recSize, queueBytes, hasRecId, idsDistinctLt, allAligned, finishRec, allAligned_mem, queueBytes_append, allAligned_append, allAligned_cat, hasRecId_ex_id, idsDistinctLt_mono, idsDistinctLt_lt_id, hasRecId_gx, allAligned_gp, queueBytes_app_add, hasRecId_app_or]))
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
