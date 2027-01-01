/-
  AutoPrize (autoprize.org), problem linux-fs-fuse-dev-request-queue-abort-safety
  Accepted 2026-12-31, proof id 59821, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFuseReq_mem (k : Nat) (l : List FuseReq) (e : FuseReq) (h : findFuseReq k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [findFuseReq] | grind (splits := 20) [findFuseReq, Option.isSome]
theorem findFuseReq_none (k : Nat) (l : List FuseReq) (h : findFuseReq k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [findFuseReq] | grind (splits := 20) [findFuseReq, Option.isSome]
theorem findFuseReq_isNone (k : Nat) (l : List FuseReq) (h : (findFuseReq k l).isSome = false) : findFuseReq k l = none := by
  induction l <;> first | grind [findFuseReq, Option.isSome] | grind (splits := 20) [findFuseReq, Option.isSome, Option.isSome]
theorem findFuseReq_uniq (l : List FuseReq) (e : FuseReq) (hn : NoDupFuseReqs l) (h : e ∈ l) : findFuseReq e.reqId l = some e := by
  induction l <;> first | grind [findFuseReq, NoDupFuseReqs] | grind (splits := 20) [findFuseReq, NoDupFuseReqs, Option.isSome]
theorem updFuseReq_mem (k : Nat) (fn : FuseReq → FuseReq) (l : List FuseReq) (x : FuseReq) (h : x ∈ updFuseReq k fn l) : x ∈ l ∨ ∃ e, findFuseReq k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFuseReq, updFuseReq] | grind (splits := 20) [findFuseReq, updFuseReq, Option.isSome]
theorem updFuseReq_same (k : Nat) (fn : FuseReq → FuseReq) (l : List FuseReq) (hf : ∀ e, (fn e).reqId = e.reqId) : findFuseReq k (updFuseReq k fn l) = (findFuseReq k l).map fn := by
  induction l <;> first | grind [findFuseReq, updFuseReq] | grind (splits := 20) [findFuseReq, updFuseReq, Option.isSome]
theorem updFuseReq_other (k j : Nat) (fn : FuseReq → FuseReq) (l : List FuseReq) (hf : ∀ e, (fn e).reqId = e.reqId) (h : j ≠ k) : findFuseReq j (updFuseReq k fn l) = findFuseReq j l := by
  induction l <;> first | grind [findFuseReq, updFuseReq] | grind (splits := 20) [findFuseReq, updFuseReq, Option.isSome]
theorem updFuseReq_memk (k : Nat) (fn : FuseReq → FuseReq) (l : List FuseReq) (x : FuseReq) (hf : ∀ e, (fn e).reqId = e.reqId) (hn : NoDupFuseReqs l) (h : x ∈ updFuseReq k fn l) : (x ∈ l ∧ x.reqId ≠ k) ∨ ∃ e, findFuseReq k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFuseReq, updFuseReq, NoDupFuseReqs, updFuseReq_mem, findFuseReq_mem] | grind (splits := 20) [findFuseReq, updFuseReq, NoDupFuseReqs, updFuseReq_mem, findFuseReq_mem, Option.isSome]
theorem updFuseReq_length (k : Nat) (fn : FuseReq → FuseReq) (l : List FuseReq) : (updFuseReq k fn l).length = l.length := by
  induction l <;> first | grind [updFuseReq] | grind (splits := 20) [updFuseReq, Option.isSome]
theorem NoDupFuseReqs_updFuseReq (k : Nat) (fn : FuseReq → FuseReq) (l : List FuseReq) (hf : ∀ e, (fn e).reqId = e.reqId) (h : NoDupFuseReqs l) : NoDupFuseReqs (updFuseReq k fn l) := by
  induction l <;> first | grind [updFuseReq, NoDupFuseReqs, findFuseReq_mem, updFuseReq_mem] | grind (splits := 20) [updFuseReq, NoDupFuseReqs, findFuseReq_mem, updFuseReq_mem, Option.isSome]
theorem NoDupFuseReqs_append (l : List FuseReq) (a : FuseReq) (h : NoDupFuseReqs l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupFuseReqs (l ++ [a]) := by
  induction l <;> first | grind [NoDupFuseReqs] | grind (splits := 20) [NoDupFuseReqs, Option.isSome]
theorem abortAllReqs_len_le  (l : List FuseReq) : (abortAllReqs  l).length ≤ l.length := by
  induction l <;> first | grind [abortAllReqs] | grind (splits := 20) [abortAllReqs, Option.isSome]
theorem abortAllReqs_len_eq  (l : List FuseReq) : (abortAllReqs  l).length = l.length := by
  induction l <;> first | grind [abortAllReqs] | grind (splits := 20) [abortAllReqs, Option.isSome]
theorem abortAllReqs_key  (l : List FuseReq) (x : FuseReq) (h : x ∈ abortAllReqs  l) : ∃ y ∈ l, y.reqId = x.reqId := by
  induction l <;> first | grind [abortAllReqs] | grind (splits := 20) [abortAllReqs, Option.isSome]
theorem NoDupFuseReqs_abortAllReqs_p  (l : List FuseReq) (h : NoDupFuseReqs l) : NoDupFuseReqs (abortAllReqs  l) := by
  induction l <;> first | grind [abortAllReqs, NoDupFuseReqs, abortAllReqs_key] | grind (splits := 20) [abortAllReqs, NoDupFuseReqs, abortAllReqs_key, Option.isSome]
theorem NoDupFuseReqs_cat_reqId (l m : List FuseReq) : NoDupFuseReqs (l ++ m) ↔ NoDupFuseReqs l ∧ NoDupFuseReqs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.reqId ≠ y.reqId := by
  induction l <;> first | grind [NoDupFuseReqs] | grind (splits := 20) [NoDupFuseReqs, Option.isSome]
theorem findFuseReq_gs (rid : Nat) (l : List FuseReq) (x : FuseReq) (h : findFuseReq rid l = some x) : x ∈ l ∧ (x.reqId == rid) := by
  induction l <;> first | grind [findFuseReq] | grind (splits := 20) [findFuseReq, Option.isSome]
theorem findFuseReq_gn (rid : Nat) (l : List FuseReq) (h : findFuseReq rid l = none) : ∀ x ∈ l, ¬(x.reqId == rid) := by
  induction l <;> first | grind [findFuseReq] | grind (splits := 20) [findFuseReq, Option.isSome]
theorem countFuseState_app_add (st : FuseReqState) (l m : List FuseReq) : countFuseState st (l ++ m) = countFuseState st l + countFuseState st m := by
  induction l <;> first | grind [countFuseState] | grind (splits := 20) [countFuseState, Option.isSome]
theorem countFuseState_updFuseReq (st : FuseReqState) (k : Nat) (fn : FuseReq → FuseReq) (l : List FuseReq) (e : FuseReq) (h : findFuseReq k l = some e) : countFuseState st (updFuseReq k fn l) + ((if e.state == st then 1 else 0)) = countFuseState st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findFuseReq, updFuseReq, countFuseState] | grind (splits := 20) [findFuseReq, updFuseReq, countFuseState, Option.isSome]
theorem countFuseState_findFuseReq_ge (st : FuseReqState) (k : Nat) (l : List FuseReq) (e : FuseReq) (h : findFuseReq k l = some e) : ((if e.state == st then 1 else 0)) ≤ countFuseState st l := by
  induction l <;> first | grind [findFuseReq, countFuseState] | grind (splits := 20) [findFuseReq, countFuseState, Option.isSome]
theorem NoDupFuseReqs_n_hh (l : List FuseReq) : (NoDupFuseReqs l) ↔ (l.map (·.reqId)).Nodup := by
  induction l with
  | nil => simp [NoDupFuseReqs]
  | cons a0 t ih => simp only [NoDupFuseReqs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupFuseReqs_ap_id (a : FuseReq) (l : List FuseReq) (h : NoDupFuseReqs l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupFuseReqs (l ++ [a]) := by
  rw [NoDupFuseReqs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updFuseReq_reqId_s_hh (rid : Nat) (fn : FuseReq → FuseReq) (l : List FuseReq) (hf_fn : ∀ x, (fn x).reqId = x.reqId) : ((updFuseReq rid fn l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [updFuseReq]
  | cons a0 t ih =>
    simp only [updFuseReq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFuseReqs_updFuseReq_id (rid : Nat) (fn : FuseReq → FuseReq) (l : List FuseReq) (hf_fn : ∀ x, (fn x).reqId = x.reqId) (h : NoDupFuseReqs l) : NoDupFuseReqs (updFuseReq rid fn l) := by
  rw [NoDupFuseReqs_n_hh] at h ⊢; exact h.sublist (updFuseReq_reqId_s_hh rid fn l hf_fn)
theorem abortAllReqs_reqId_s_hh  (l : List FuseReq) : ((abortAllReqs l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [abortAllReqs]
  | cons a0 t ih =>
    simp only [abortAllReqs, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFuseReqs_abortAllReqs_id  (l : List FuseReq) (h : NoDupFuseReqs l) : NoDupFuseReqs (abortAllReqs l) := by
  rw [NoDupFuseReqs_n_hh] at h ⊢; exact h.sublist (abortAllReqs_reqId_s_hh  l)
theorem countFuseState_findFuseReq_fle (st : FuseReqState) (k0 : Nat) (l0 : List FuseReq) (e0 : FuseReq) (h : findFuseReq k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countFuseState st l0 := by
  induction l0 with
  | nil => simp [findFuseReq] at h
  | cons a0 t0 ih =>
    simp only [findFuseReq] at h; split at h
    · cases h; simp only [countFuseState]; omega
    · have := ih h; simp only [countFuseState]; omega
--w131
def ct (a b : FuseReqState) : Nat := if a == b then 1 else 0
theorem ff (k : Nat) (l : List FuseReq) (r : FuseReq) (h : findFuseReq k l = some r) : r ∈ l ∧ r.reqId = k := by
  induction l with
  | nil => simp [findFuseReq] at h
  | cons a t ih => simp only [findFuseReq] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have q := ih h; exact ⟨by simp [q.1], q.2⟩
theorem uu (k : Nat) (f : FuseReq → FuseReq) (hf : ∀ x, (f x).reqId = x.reqId) (l : List FuseReq) (hn : NoDupFuseReqs l) (t : FuseReq) (ht : t ∈ l) (hk : t.reqId = k) : (updFuseReq k f l).length = l.length ∧ (∀ b, countFuseState b (updFuseReq k f l) + ct t.state b = countFuseState b l + ct (f t).state b) ∧ (∀ x ∈ updFuseReq k f l, x ∈ l ∨ x = f t) ∧ NoDupFuseReqs (updFuseReq k f l) := by
  induction l with
  | nil => simp at ht
  | cons a r ih => simp only [updFuseReq]; split
                   · rename_i c; simp at c; have e : t = a := by rcases List.mem_cons.1 ht with g | g
                                                                 · exact g
                                                                 · exact absurd (c.trans hk.symm) (hn.1 t g)
                     subst e; refine ⟨rfl, fun b => ?_, fun x hx => ?_, fun x hx => by rw [hf]; exact hn.1 x hx, hn.2⟩
                     · simp only [countFuseState, ct]; omega
                     · rcases List.mem_cons.1 hx with g | g <;> simp [g]
                   · rename_i c; simp at c; have ht2 := (List.mem_cons.1 ht).resolve_left (fun e => c (e ▸ hk))
                     obtain ⟨a1, a2, a3, a4⟩ := ih hn.2 ht2; refine ⟨by simp [a1], fun b => by have := a2 b; simp only [countFuseState]; omega, fun x hx => ?_, fun x hx => ?_, a4⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · rcases a3 x g with r | r <;> simp [r]
                     · rcases a3 x hx with r | r
                       · exact hn.1 x r
                       · rw [r, hf, hk]; exact c
theorem ab (l : List FuseReq) : (abortAllReqs l).length = l.length ∧ countFuseState .pending (abortAllReqs l) = 0 ∧ countFuseState .processing (abortAllReqs l) = 0 ∧ countFuseState .completed (abortAllReqs l) = countFuseState .completed l ∧ countFuseState .aborted (abortAllReqs l) = countFuseState .aborted l + countFuseState .pending l + countFuseState .processing l ∧ (∀ x ∈ abortAllReqs l, ∃ y ∈ l, x.reqId = y.reqId) ∧ (NoDupFuseReqs l → NoDupFuseReqs (abortAllReqs l)) := by
  induction l with
  | nil => simp [abortAllReqs, countFuseState]
  | cons a t ih => obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih
                   have e : (if a.state == .pending || a.state == .processing then { a with state := .aborted } else a).reqId = a.reqId := by split <;> rfl
                   refine ⟨by simp [abortAllReqs, a1], ?_, ?_, ?_, ?_, fun x hx => ?_, fun h => ⟨fun x hx => ?_, a7 h.2⟩⟩
                   · simp only [abortAllReqs, countFuseState, a2]; cases hs : a.state <;> simp [hs]
                   · simp only [abortAllReqs, countFuseState, a3]; cases hs : a.state <;> simp [hs]
                   · simp only [abortAllReqs, countFuseState, a4]; cases hs : a.state <;> simp [hs]
                   · simp only [abortAllReqs, countFuseState, a5]; cases hs : a.state <;> simp [hs] <;> omega
                   · rcases List.mem_cons.1 hx with g | g
                     · exact ⟨a, by simp, by rw [g]; exact e⟩
                     · obtain ⟨y, h1, h2⟩ := a6 x g; exact ⟨y, by simp [h1], h2⟩
                   · obtain ⟨y, h1, h2⟩ := a6 x hx; rw [e, h2]; exact h.1 y h1
theorem v1 (s : FuseState) (h : ValidFuse s) (e : ¬ s.aborted = true) (e1 : ¬ s.maxBackground ≤ s.pendingCount + s.processingCount) : ValidFuse { s with reqs := { reqId := s.nextReqId, state := .pending } :: s.reqs, nextReqId := s.nextReqId + 1, pendingCount := s.pendingCount + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h
  refine ⟨⟨fun x hx => Nat.ne_of_gt (b2 x hx), b1⟩, fun x hx => ?_, by dsimp only; omega, fun g => absurd g e, ?_, ?_, ?_, ?_, by simp only [List.length_cons]; omega⟩
  · rcases List.mem_cons.1 hx with g | g
    · rw [g]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (b2 x g)
  all_goals simp [countFuseState]; omega
theorem v2 (s : FuseState) (k : Nat) (r : FuseReq) (h : ValidFuse s) (e : ¬ s.aborted = true) (e1 : findFuseReq k s.reqs = some r) (e2 : ¬ (r.state != .pending) = true) : ValidFuse { s with reqs := updFuseReq k (fun x => { x with state := .processing }) s.reqs, pendingCount := s.pendingCount - 1, processingCount := s.processingCount + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; simp at e2; have q := ff _ _ _ e1; obtain ⟨a1, a2, a3, a4⟩ := uu k (fun x => { x with state := .processing }) (fun _ => rfl) _ b1 r q.1 q.2
  have c1 := a2 .pending; have c2 := a2 .processing; have c3 := a2 .completed; have c4 := a2 .aborted; simp [ct, e2] at c1 c2 c3 c4
  refine ⟨a4, fun x hx => ?_, by dsimp only; omega, fun g => absurd g e, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  rcases a3 x hx with g | g
  · exact b2 x g
  · rw [g]; exact b2 r q.1
theorem v3 (s : FuseState) (k : Nat) (r : FuseReq) (h : ValidFuse s) (e1 : findFuseReq k s.reqs = some r) (e2 : ¬ (r.state != .processing) = true) : ValidFuse { s with reqs := updFuseReq k (fun x => { x with state := .completed }) s.reqs, processingCount := s.processingCount - 1, completedCount := s.completedCount + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; simp at e2; have q := ff _ _ _ e1; obtain ⟨a1, a2, a3, a4⟩ := uu k (fun x => { x with state := .completed }) (fun _ => rfl) _ b1 r q.1 q.2
  have c1 := a2 .pending; have c2 := a2 .processing; have c3 := a2 .completed; have c4 := a2 .aborted; simp [ct, e2] at c1 c2 c3 c4
  refine ⟨a4, fun x hx => ?_, by dsimp only; omega, fun g => ⟨(b4 g).1, by have := (b4 g).2; dsimp only; omega⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  rcases a3 x hx with g | g
  · exact b2 x g
  · rw [g]; exact b2 r q.1
theorem v4 (s : FuseState) (h : ValidFuse s) : ValidFuse { s with reqs := abortAllReqs s.reqs, aborted := true, pendingCount := 0, processingCount := 0, abortedCount := s.abortedCount + s.pendingCount + s.processingCount } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ab s.reqs
  refine ⟨a7 b1, fun x hx => ?_, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩, a2.symm, a3.symm, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  obtain ⟨y, h1, h2⟩ := a6 x hx; rw [h2]; exact b2 y h1
--nohint ct
--stepalt have q := v1 s hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ _ hv0 (by assumption) (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v3 s _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v4 s hv0; first | exact q.1 | exact q.2

--nohint ff
--nohint uu
--nohint ab
--nohint v1
--nohint v2
--nohint v3
--nohint v4
theorem sa (s : FuseState) (op : FuseOp) (h : s.aborted = true) : (stepFuse s op).aborted = true := by
  cases op <;> simp only [stepFuse] <;> (repeat' split) <;> first | exact h | rfl
--nohint sa
--genstep
theorem step_ok (s : FuseState) (op : FuseOp) (h : ValidFuse s) : ValidFuse (stepFuse s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s hv0 (by assumption) (by assumption)) | (exact v2 s _ _ hv0 (by assumption) (by assumption) (by assumption)) | (exact v3 s _ _ hv0 (by assumption) (by assumption)) | (exact v4 s hv0) | (simp only [ValidFuse] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs] | simp_all [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs] | skip)
--endgenstep


theorem run_ok (ops : List FuseOp) : ∀ s, ValidFuse s → ValidFuse (runFuse s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxBg : Nat) : ValidFuse (initFuse maxBg) := by
  first | (simp [ValidFuse, initFuse, findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]; done) | grind [ValidFuse, initFuse, findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle] | (simp [ValidFuse, initFuse, findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]; omega)
theorem reach_ok (maxBg : Nat) (ops : List FuseOp) : ValidFuse (runFuse (initFuse maxBg) ops) := run_ok ops _ (init_ok maxBg)
grind_pattern reach_ok => runFuse (initFuse maxBg) ops

theorem ra (ops : List FuseOp) : ∀ s, ValidFuse s → s.aborted = true → (runFuse s ops).pendingCount = 0 ∧ (runFuse s ops).processingCount = 0 := by
  induction ops with
  | nil => intro s h g; exact h.2.2.2.1 g
  | cons o r ih => intro s h g; exact ih _ (step_ok s o h) (sa s o g)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFuse, initFuse, findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]; done) | grind [ValidFuse, initFuse, findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle] | (simp [ValidFuse, initFuse, findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]; omega))
  · (simp_all [findFuseReq, updFuseReq, countFuseState, abortAllReqs, initFuse, stepFuse, runFuse, NoDupFuseReqs, ValidFuse, fuseWitnessTrace, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]; done)
  · (simp_all [findFuseReq, updFuseReq, countFuseState, abortAllReqs, initFuse, stepFuse, runFuse, NoDupFuseReqs, ValidFuse, fuseWitnessTrace, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]; done)
  · (simp_all [findFuseReq, updFuseReq, countFuseState, abortAllReqs, initFuse, stepFuse, runFuse, NoDupFuseReqs, ValidFuse, fuseWitnessTrace, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]; done)
  · (simp_all [findFuseReq, updFuseReq, countFuseState, abortAllReqs, initFuse, stepFuse, runFuse, NoDupFuseReqs, ValidFuse, fuseWitnessTrace, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]; done)
  · (simp_all [findFuseReq, updFuseReq, countFuseState, abortAllReqs, initFuse, stepFuse, runFuse, NoDupFuseReqs, ValidFuse, fuseWitnessTrace, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]; done)
  · (simp_all [findFuseReq, updFuseReq, countFuseState, abortAllReqs, initFuse, stepFuse, runFuse, NoDupFuseReqs, ValidFuse, fuseWitnessTrace, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]; done)
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runFuse]; done)
       | cons op t ih =>
         simp only [runFuse] at *
         apply ih <;> (cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidFuse, Option.isSome, findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]))
  · rename_i s ops h g
    exact (ra ops s h g).1
  · rename_i s ops h g
    exact (ra ops s h g).2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | rfl | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | rfl | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | rfl | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | rfl | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFuse]) <;> (repeat' split) <;> first | rfl | grind [findFuseReq, updFuseReq, countFuseState, abortAllReqs, NoDupFuseReqs, findFuseReq_mem, findFuseReq_none, findFuseReq_isNone, findFuseReq_uniq, updFuseReq_mem, updFuseReq_same, updFuseReq_other, updFuseReq_memk, updFuseReq_length, NoDupFuseReqs_updFuseReq, NoDupFuseReqs_append, abortAllReqs_len_le, abortAllReqs_len_eq, abortAllReqs_key, NoDupFuseReqs_abortAllReqs_p, NoDupFuseReqs_cat_reqId, findFuseReq_gs, findFuseReq_gn, countFuseState_app_add, countFuseState_updFuseReq, countFuseState_findFuseReq_ge, NoDupFuseReqs_ap_id, NoDupFuseReqs_updFuseReq_id, NoDupFuseReqs_abortAllReqs_id, countFuseState_findFuseReq_fle]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
