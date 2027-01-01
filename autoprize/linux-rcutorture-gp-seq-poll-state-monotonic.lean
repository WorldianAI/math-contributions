/-
  AutoPrize (autoprize.org), problem linux-rcutorture-gp-seq-poll-state-monotonic
  Accepted 2026-12-31, proof id 60214, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCookie_mem (k : Nat) (l : List PollCookie) (e : PollCookie) (h : getCookie k l = some e) : e ∈ l ∧ e.cid = k := by
  induction l <;> first | grind [getCookie] | grind (splits := 20) [getCookie, Option.isSome]
theorem getCookie_none (k : Nat) (l : List PollCookie) (h : getCookie k l = none) : ∀ e ∈ l, e.cid ≠ k := by
  induction l <;> first | grind [getCookie] | grind (splits := 20) [getCookie, Option.isSome]
theorem getCookie_isNone (k : Nat) (l : List PollCookie) (h : (getCookie k l).isSome = false) : getCookie k l = none := by
  induction l <;> first | grind [getCookie, Option.isSome] | grind (splits := 20) [getCookie, Option.isSome, Option.isSome]
theorem hasReader_ex_rid (k : Nat) (l : List ActiveReader) : hasReader k l = true ↔ ∃ e ∈ l, e.rid = k := by
  induction l <;> first | grind [hasReader] | grind (splits := 20) [hasReader, Option.isSome]
theorem hasReader_gx (rid : Nat) (l : List ActiveReader) : hasReader rid l = true ↔ ∃ x ∈ l, ((x.rid == rid)) := by
  induction l <;> first | grind [hasReader] | grind (splits := 20) [hasReader, Option.isSome]
theorem getCookie_gs (cid : Nat) (l : List PollCookie) (x : PollCookie) (h : getCookie cid l = some x) : x ∈ l ∧ (x.cid == cid) := by
  induction l <;> first | grind [getCookie] | grind (splits := 20) [getCookie, Option.isSome]
theorem getCookie_gn (cid : Nat) (l : List PollCookie) (h : getCookie cid l = none) : ∀ x ∈ l, ¬(x.cid == cid) := by
  induction l <;> first | grind [getCookie] | grind (splits := 20) [getCookie, Option.isSome]
theorem hasReader_app_or (rid : Nat) (l m : List ActiveReader) : hasReader rid (l ++ m) = (hasReader rid l || hasReader rid m) := by
  induction l <;> first | grind [hasReader] | grind (splits := 20) [hasReader, Option.isSome]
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
theorem getCookie_pk_hh (cid0 : Nat) (l : List PollCookie) (e : PollCookie) (h : getCookie cid0 l = some e) : e ∈ l ∧ (e.cid == cid0) := by
  induction l generalizing e with
  | nil => simp [getCookie] at h
  | cons a0 t ih => first | grind [getCookie] | (simp only [getCookie] at h; (repeat' split at h) <;> grind)
grind_pattern getCookie_pk_hh => getCookie cid0 l, some e
theorem getCookie_pk (cid0 : Nat) (l : List PollCookie) (e : PollCookie) (h : getCookie cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getCookie] at h
  | cons a0 t ih => first | grind [getCookie] | (simp only [getCookie] at h; (repeat' split at h) <;> grind)
--auto
--inv V2
def V2 (s : RcuPollState) : Prop :=
  (s.gpSeq % 4 = 0 ∨ s.gpSeq % 4 = 1) ∧
  (s.gpSeq % 4 = 0 → s.gpBlockingReaders = []) ∧
  (∀ r ∈ s.activeReaders, r.rid < s.nextRid ∧ r.enteredAtGp ≤ s.gpSeq ∧
    (s.gpSeq % 4 = 1 → r.enteredAtGp < s.gpSeq → r.rid ∈ s.gpBlockingReaders)) ∧
  (∀ c ∈ s.cookies,
    c.cid < s.nextCid ∧ c.issuedAtGp ≤ s.gpSeq ∧
    c.snap = rcuSeqSnap c.issuedAtGp ∧ c.snap % 4 = 0 ∧
    (c.completed = true → c.snap ≤ s.gpSeq) ∧
    (∀ rid ∈ c.readersAtIssue, rid < s.nextRid ∧
      ∀ r ∈ s.activeReaders, r.rid = rid → r.enteredAtGp ≤ c.issuedAtGp ∧ s.gpSeq < c.snap)) ∧
  (s.cookies.map (fun c => c.cid)).Nodup
theorem v2 (s : RcuPollState) (h : V2 s) : ValidRcuPoll s := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem gu (k : Nat) (l : List PollCookie) (hn : (l.map (fun c => c.cid)).Nodup) (c x : PollCookie) (h : getCookie k l = some c) (hx : x ∈ l) (e : x.cid = k) : x = c := by
  induction l with
  | nil => simp at hx
  | cons a t ih => simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn; simp only [getCookie] at h; grind
theorem ga (k : Nat) (l : List PollCookie) (h : ∀ c ∈ l, c.cid ≠ k) (c : PollCookie) (e : c.cid = k) : getCookie k (l ++ [c]) = some c := by
  induction l with
  | nil => simp [getCookie, e]
  | cons a t ih => have := h a (by simp); simp only [List.cons_append, getCookie]; simp [this]; exact ih (fun c hc => h c (by simp [hc]))
theorem mk (k : Nat) (l : List PollCookie) : (l.map (fun x => if (x.cid == k) = true then { x with completed := true } else x)).map (fun c => c.cid) = l.map (fun c => c.cid) := by
  rw [List.map_map]; apply List.map_congr_left; intro a _; simp only [Function.comp]; split <;> rfl
--nohint v2
--nohint gu
--nohint ga
--nohint mk

set_option maxHeartbeats 0 in
theorem step_ok (s : RcuPollState) (op : RcuPollOp) (h : V2 s) : V2 (stepRcuPoll s op) := by
  have hv0 := h
  simp only [V2] at h
  cases op <;> (try simp only [stepRcuPoll]) <;> (repeat' split) <;> (first | exact h | ((try simp only [V2]); (repeat' apply And.intro)))
  · omega
  · grind []
  · grind []
  · grind [rcuSeqSnap]
  · grind []
  · omega
  · grind [hasReader, hasReader_ex_rid, hasReader_gx, hasReader_app_or]
  · grind [hasReader, hasReader_ex_rid, hasReader_gx, hasReader_app_or]
  · grind [rcuSeqSnap, hasReader, hasReader_ex_rid, hasReader_gx, hasReader_app_or]
  · grind [hasReader, hasReader_ex_rid, hasReader_gx, hasReader_app_or]
  · grind []
  · omega
  · grind []
  · grind [rcuSeqSnap]
  · grind []
  · grind [hasReader, anyBlockingActive, hasReader_ex_rid, hasReader_gx, hasReader_app_or]
  · grind [hasReader, anyBlockingActive, hasReader_ex_rid, hasReader_gx, hasReader_app_or]
  · grind [hasReader, anyBlockingActive, hasReader_ex_rid, hasReader_gx, hasReader_app_or]
  · (simp_all [Option.isSome] <;> grind [rcuSeqSnap, hasReader, anyBlockingActive, hasReader_ex_rid, hasReader_gx, hasReader_app_or])
  · grind [hasReader, anyBlockingActive, hasReader_ex_rid, hasReader_gx, hasReader_app_or]
  · omega
  · grind []
  · grind []
  · grind [rcuSeqSnap]
  · grind [rcuSeqSnap]
  · omega
  · grind [rcuSeqDone, getCookie, getCookie_mem, getCookie_none, getCookie_isNone, getCookie_gs, getCookie_gn, getCookie_pk]
  · grind [rcuSeqDone, getCookie, getCookie_mem, getCookie_none, getCookie_isNone, getCookie_gs, getCookie_gn, getCookie_pk]
  · intro x hx; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have w := h.2.2.2.1 y y1; split at y2
    · rename_i e; subst y2; refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, fun _ => ?_, w.2.2.2.2.2⟩
      rw [gu _ _ h.2.2.2.2 _ y (by assumption) y1 (by simpa using e)]; simpa [rcuSeqDone] using ‹rcuSeqDone _ _ = true›
    · subst y2; exact w
  · grind [rcuSeqDone, getCookie, getCookie_mem, getCookie_none, getCookie_isNone, getCookie_gs, getCookie_gn, getCookie_pk]
theorem run_ok (ops : List RcuPollOp) : ∀ s, V2 s → V2 (runRcuPoll s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : V2 (initRcuPoll ) := by
  first | (simp [V2, initRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]; done) | grind [V2, initRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk] | (simp [V2, initRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]; omega)
theorem reach_ok  (ops : List RcuPollOp) : V2 (runRcuPoll (initRcuPoll ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRcuPoll (initRcuPoll ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
       | cons op t ih =>
         simp only [runRcuPoll] at *
         have h1 := ih (stepRcuPoll s op)
         cases op <;> simp only [stepRcuPoll] at * <;> (repeat' split at *) <;> first | omega | grind [V2, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
       | cons op t ih =>
         simp only [runRcuPoll] at *
         have h1 := ih (stepRcuPoll s op)
         cases op <;> simp only [stepRcuPoll] at * <;> (repeat' split at *) <;> first | omega | grind [V2, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk])
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · grind [V2, stepRcuPoll, rcuSeqSnap, rcuSeqDone, hasReader, anyBlockingActive, getCookie, ValidRcuPoll, getCookie_mem, getCookie_none, getCookie_isNone, hasReader_ex_rid, hasReader_gx, getCookie_gs, getCookie_gn, hasReader_app_or, getCookie_pk]
  · rename_i s V M s1 s2
    have v := V.2.2.2
    have z : ∀ t : RcuPollState, (stepRcuPoll t .endGp).gpSeq ≤ t.gpSeq + 3 := by
      intro t; simp only [stepRcuPoll]; split
      · exact Nat.le_add_right _ _
      · exact Nat.le_refl _
    refine ⟨_, ga _ _ (fun c hc e => by have := (v c hc).1; omega) _ rfl, ?_, ?_⟩
    · simp only [rcuSeqSnap]; omega
    · show decide (rcuSeqSnap s.gpSeq ≤ (stepRcuPoll (stepRcuPoll s .startPoll) .endGp).gpSeq) = false
      have q := z (stepRcuPoll s .startPoll); have q2 : (stepRcuPoll s .startPoll).gpSeq = s.gpSeq := rfl
      rw [decide_eq_false_iff_not]; simp only [rcuSeqSnap]; omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
