/-
  AutoPrize (autoprize.org), problem linux-drivers-drm-sched-credit-reset-fsm
  Accepted 2026-12-31, proof id 59818, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumCredits_append (l m : List GpuJob) : sumCredits (l ++ m) = sumCredits l + sumCredits m := by
  induction l <;> first | grind [sumCredits] | grind (splits := 20) [sumCredits, Option.isSome]
theorem strictAscFences_so (a : GpuJob) (l : List GpuJob) : strictAscFences (a :: l) ↔ (∀ x ∈ l, a.fence < x.fence) ∧ strictAscFences l := by
  induction l generalizing a <;> first | grind [strictAscFences] | grind (splits := 20) [strictAscFences, Option.isSome]
theorem strictAscFences_st (a : GpuJob) (l : List GpuJob) (h : strictAscFences (a :: l)) : strictAscFences l := by
  induction l <;> first | grind [strictAscFences] | grind (splits := 20) [strictAscFences, Option.isSome]
theorem strictAscFences_sa (b : GpuJob) (l : List GpuJob) (h : strictAscFences l) (h2 : ∀ x ∈ l, x.fence < b.fence) : strictAscFences (l ++ [b]) := by
  induction l <;> first | grind [strictAscFences, strictAscFences_so] | grind (splits := 20) [strictAscFences, strictAscFences_so, Option.isSome]
theorem sumCredits_app_add  (l m : List GpuJob) : sumCredits  (l ++ m) = sumCredits  l + sumCredits  m := by
  induction l <;> first | grind [sumCredits] | grind (splits := 20) [sumCredits, Option.isSome]
--w122
theorem sp (l : List GpuJob) : strictAscFences l ↔ l.Pairwise (fun a b => a.fence < b.fence) := by
  induction l with
  | nil => simp [strictAscFences]
  | cons a t ih => cases t with
    | nil => simp [strictAscFences]
    | cons b r => simp only [strictAscFences, ih]; rw [List.pairwise_cons (a := a)]; constructor
                  · intro h; refine ⟨fun x hx => ?_, h.2⟩; rcases List.mem_cons.1 hx with g | g
                    · rw [g]; exact h.1
                    · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 h.2).1 x g)
                  · intro h; exact ⟨h.1 b (by simp), h.2⟩
theorem sa (l : List GpuJob) (j : GpuJob) (h : strictAscFences l) (h1 : ∀ x ∈ l, x.fence < j.fence) : strictAscFences (l ++ [j]) := by
  rw [sp] at *; rw [List.pairwise_append]; exact ⟨h, by simp, fun a ha b hb => by simp at hb; rw [hb]; exact h1 a ha⟩
theorem st (j : GpuJob) (l : List GpuJob) (h : strictAscFences (j :: l)) : strictAscFences l ∧ ∀ x ∈ l, j.fence < x.fence := by
  rw [sp] at h; have q := List.pairwise_cons.1 h; exact ⟨(sp _).2 q.2, q.1⟩
theorem sc (l : List GpuJob) (j : GpuJob) : sumCredits (l ++ [j]) = sumCredits l + j.credits := by
  induction l with
  | nil => simp [sumCredits]
  | cons a t ih => simp only [List.cons_append, sumCredits, ih]; omega
theorem rj (l : List GpuJob) : ∀ n, sumCredits (rearmJobs n l) = sumCredits l ∧ (rearmJobs n l).length = l.length ∧ strictAscFences (rearmJobs n l) ∧ ∀ x ∈ rearmJobs n l, n ≤ x.fence ∧ x.fence < n + l.length ∧ ∃ y ∈ l, x.credits = y.credits := by
  induction l with
  | nil => intro n; simp [rearmJobs, strictAscFences]
  | cons a t ih => intro n; obtain ⟨p, q, r, u⟩ := ih (n + 1); refine ⟨by simp [rearmJobs, sumCredits, p], by simp [rearmJobs, q], ?_, fun x hx => ?_⟩
                   · rw [sp] at *; simp only [rearmJobs]; exact List.pairwise_cons.2 ⟨fun x hx => by have := (u x hx).1; dsimp only; omega, r⟩
                   · simp only [rearmJobs] at hx; rcases List.mem_cons.1 hx with g | g
                     · rw [g]; exact ⟨Nat.le_refl _, by simp, a, by simp, rfl⟩
                     · obtain ⟨u1, u2, y, u3, u4⟩ := u x g; exact ⟨by omega, by simp only [List.length_cons]; omega, y, by simp [u3], u4⟩
theorem v1 (s : DrmSchedState) (en c : Nat) (h : ValidDrmSched s) (h1 : (!s.schedStopped && decide (0 < c) && decide (s.hwRqCount + c ≤ s.creditLimit)) = true) : ValidDrmSched { s with hwRqCount := s.hwRqCount + c, nextFence := s.nextFence + 1, pending := s.pending ++ [{ jobId := s.jobsDispatched + 1, entityId := en, credits := c, fence := s.nextFence }], jobsDispatched := s.jobsDispatched + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; simp at h1
  refine ⟨b1, by dsimp only; rw [sc, b2], h1.2, by dsimp only; omega, sa _ _ b5 (fun x hx => (b6 x hx).2.2), fun x hx => ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
  rcases List.mem_append.1 hx with g | g
  · have := b6 x g; exact ⟨this.1, this.2.1, by dsimp only; omega⟩
  · simp at g; subst g; exact ⟨h1.1.2, b4, Nat.lt_succ_self _⟩
theorem v2 (s : DrmSchedState) (j : GpuJob) (r : List GpuJob) (h : ValidDrmSched s) (e : s.pending = j :: r) : ValidDrmSched { s with hwRqCount := s.hwRqCount - j.credits, lastCompletedFence := j.fence, pending := r, jobsCompleted := s.jobsCompleted + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; rw [e] at b2 b5 b6 b7; have q := st _ _ b5; simp only [sumCredits, List.length_cons] at b2 b7
  exact ⟨b1, by dsimp only; omega, by dsimp only; omega, (b6 j (by simp)).2.2, q.1, fun x hx => ⟨(b6 x (by simp [hx])).1, q.2 x hx, (b6 x (by simp [hx])).2.2⟩, by dsimp only; omega⟩
theorem v3 (s : DrmSchedState) (a b : Nat) (h : ValidDrmSched s) : ValidDrmSched { s with pending := rearmJobs s.nextFence s.pending, nextFence := s.nextFence + s.pending.length, resetsDone := a, jobsResubmitted := b } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; obtain ⟨p, q, r, u⟩ := rj s.pending s.nextFence
  refine ⟨b1, by dsimp only; rw [p, b2], b3, by dsimp only; omega, r, fun x hx => ?_, by dsimp only; rw [q, b7]⟩
  obtain ⟨u1, u2, y, u3, u4⟩ := u x hx; exact ⟨by rw [u4]; exact (b6 y u3).1, by dsimp only; omega, u2⟩
--stepalt have q := v1 s _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2
--stepalt have q := v2 s _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2
--stepalt have q := v3 s _ _ hv0; first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2

--nohint sp
--nohint sa
--nohint st
--nohint sc
--nohint rj
--nohint v1
--nohint v2
--nohint v3
theorem rl (l : List GpuJob) : ∀ n, (rearmJobs n l).length = l.length := by
  induction l with
  | nil => intro n; rfl
  | cons a t ih => intro n; simp [rearmJobs, ih]
def Mo (s t : DrmSchedState) : Prop := t.creditLimit = s.creditLimit ∧ s.nextFence ≤ t.nextFence ∧ s.lastCompletedFence ≤ t.lastCompletedFence ∧ s.jobsDispatched ≤ t.jobsDispatched ∧ s.jobsCompleted ≤ t.jobsCompleted ∧ s.resetsDone ≤ t.resetsDone ∧ s.rejectCount ≤ t.rejectCount
theorem ms (s : DrmSchedState) (op : DrmSchedOp) (h : ValidDrmSched s) : Mo s (stepDrmSched s op) := by
  cases op with
  | completeHead => cases c : s.pending with
    | nil => simp [stepDrmSched, c, Mo]
    | cons j r => have := (h.2.2.2.2.2.1 j (by rw [c]; simp)).2.1; simp [stepDrmSched, c, Mo]; omega
  | _ => simp only [stepDrmSched]; split <;> simp [Mo]
--nohint rl
--nohint ms
--nohint Mo
--genstep
theorem step_ok (s : DrmSchedState) (op : DrmSchedOp) (h : ValidDrmSched s) : ValidDrmSched (stepDrmSched s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepDrmSched]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ hv0 (by assumption)) | (exact v2 s _ _ hv0 (by assumption)) | (exact v3 s _ _ hv0) | (simp only [ValidDrmSched] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [sumCredits, strictAscFences, rearmJobs] | simp_all [sumCredits, strictAscFences, rearmJobs] | skip)
--endgenstep


theorem run_ok (ops : List DrmSchedOp) : ∀ s, ValidDrmSched s → ValidDrmSched (runDrmSched s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limit : Nat) : ValidDrmSched (initDrmSched limit) := by
  first | (simp [ValidDrmSched, initDrmSched, sumCredits, strictAscFences, rearmJobs, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add]; done) | grind [ValidDrmSched, initDrmSched, sumCredits, strictAscFences, rearmJobs, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add] | (simp [ValidDrmSched, initDrmSched, sumCredits, strictAscFences, rearmJobs, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add]; omega)
theorem reach_ok (limit : Nat) (ops : List DrmSchedOp) : ValidDrmSched (runDrmSched (initDrmSched limit) ops) := run_ok ops _ (init_ok limit)
grind_pattern reach_ok => runDrmSched (initDrmSched limit) ops

theorem mr (ops : List DrmSchedOp) : ∀ s, ValidDrmSched s → Mo s (runDrmSched s ops) := by
  induction ops with
  | nil => intro s _; simp [runDrmSched, Mo]
  | cons o r ih => intro s h; have a := ms s o h; have b := ih _ (step_ok s o h); simp only [runDrmSched]; unfold Mo at a b ⊢; omega

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDrmSched, initDrmSched, sumCredits, strictAscFences, rearmJobs, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add]; done) | grind [ValidDrmSched, initDrmSched, sumCredits, strictAscFences, rearmJobs, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add] | (simp [ValidDrmSched, initDrmSched, sumCredits, strictAscFences, rearmJobs, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add]; omega))
  · rename_i s ops h
    exact (mr ops s h).1
  · rename_i s ops h
    exact (mr ops s h).2.1
  · rename_i s ops h
    exact (mr ops s h).2.2.1
  · rename_i s ops h
    exact (mr ops s h).2.2.2.1
  · rename_i s ops h
    exact (mr ops s h).2.2.2.2.1
  · rename_i s ops h
    exact (mr ops s h).2.2.2.2.2.1
  · rename_i s ops h
    exact (mr ops s h).2.2.2.2.2.2
  · grind [ValidDrmSched, stepDrmSched, sumCredits, strictAscFences, rearmJobs, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add]
  · grind [ValidDrmSched, stepDrmSched, sumCredits, strictAscFences, rearmJobs, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add]
  · (simp_all [sumCredits, strictAscFences, rearmJobs, initDrmSched, stepDrmSched, runDrmSched, ValidDrmSched, drmSchedWitnessTrace, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add]; done)
  · (simp_all [sumCredits, strictAscFences, rearmJobs, initDrmSched, stepDrmSched, runDrmSched, ValidDrmSched, drmSchedWitnessTrace, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add]; done)
  · (simp_all [sumCredits, strictAscFences, rearmJobs, initDrmSched, stepDrmSched, runDrmSched, ValidDrmSched, drmSchedWitnessTrace, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add]; done)
  · rename_i s h
    simp only [stepDrmSched, h, if_true]; exact rl _ _
  · (simp_all [sumCredits, strictAscFences, rearmJobs, initDrmSched, stepDrmSched, runDrmSched, ValidDrmSched, drmSchedWitnessTrace, sumCredits_append, strictAscFences_so, strictAscFences_st, strictAscFences_sa, sumCredits_app_add]; done)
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
