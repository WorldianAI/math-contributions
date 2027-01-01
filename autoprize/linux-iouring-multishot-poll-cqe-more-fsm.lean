/-
  AutoPrize (autoprize.org), problem linux-iouring-multishot-poll-cqe-more-fsm
  Accepted 2026-12-31, proof id 59981, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPoll_mem (k : Nat) (l : List PollReq) (e : PollReq) (h : findPoll k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [findPoll] | grind (splits := 20) [findPoll, Option.isSome]
theorem findPoll_none (k : Nat) (l : List PollReq) (h : findPoll k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [findPoll] | grind (splits := 20) [findPoll, Option.isSome]
theorem findPoll_isNone (k : Nat) (l : List PollReq) (h : (findPoll k l).isSome = false) : findPoll k l = none := by
  induction l <;> first | grind [findPoll, Option.isSome] | grind (splits := 20) [findPoll, Option.isSome, Option.isSome]
theorem updatePoll_mem (k : Nat) (fn : PollReq → PollReq) (l : List PollReq) (x : PollReq) (h : x ∈ updatePoll k fn l) : x ∈ l ∨ ∃ e, findPoll k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPoll, updatePoll] | grind (splits := 20) [findPoll, updatePoll, Option.isSome]
theorem updatePoll_same (k : Nat) (fn : PollReq → PollReq) (l : List PollReq) (hf : ∀ e, (fn e).reqId = e.reqId) : findPoll k (updatePoll k fn l) = (findPoll k l).map fn := by
  induction l <;> first | grind [findPoll, updatePoll] | grind (splits := 20) [findPoll, updatePoll, Option.isSome]
theorem updatePoll_other (k j : Nat) (fn : PollReq → PollReq) (l : List PollReq) (hf : ∀ e, (fn e).reqId = e.reqId) (h : j ≠ k) : findPoll j (updatePoll k fn l) = findPoll j l := by
  induction l <;> first | grind [findPoll, updatePoll] | grind (splits := 20) [findPoll, updatePoll, Option.isSome]
theorem sumPollCqes_updatePoll (k : Nat) (fn : PollReq → PollReq) (l : List PollReq) (e : PollReq) (h : findPoll k l = some e) : sumPollCqes (updatePoll k fn l) + (e.cqeCount) = sumPollCqes l + ((fn e).cqeCount) := by
  induction l <;> first | grind [findPoll, updatePoll, sumPollCqes] | grind (splits := 20) [findPoll, updatePoll, sumPollCqes, Option.isSome]
theorem sumPollCqes_findPoll_le (k : Nat) (l : List PollReq) (e : PollReq) (h : findPoll k l = some e) : (e.cqeCount) ≤ sumPollCqes l := by
  induction l <;> first | grind [findPoll, sumPollCqes] | grind (splits := 20) [findPoll, sumPollCqes, Option.isSome]
theorem updatePoll_length (k : Nat) (fn : PollReq → PollReq) (l : List PollReq) : (updatePoll k fn l).length = l.length := by
  induction l <;> first | grind [updatePoll] | grind (splits := 20) [updatePoll, Option.isSome]
theorem sumPollCqes_append (l m : List PollReq) : sumPollCqes (l ++ m) = sumPollCqes l + sumPollCqes m := by
  induction l <;> first | grind [sumPollCqes] | grind (splits := 20) [sumPollCqes, Option.isSome]
theorem findPoll_gs (rid : Nat) (l : List PollReq) (x : PollReq) (h : findPoll rid l = some x) : x ∈ l ∧ (x.reqId == rid) := by
  induction l <;> first | grind [findPoll] | grind (splits := 20) [findPoll, Option.isSome]
theorem findPoll_gn (rid : Nat) (l : List PollReq) (h : findPoll rid l = none) : ∀ x ∈ l, ¬(x.reqId == rid) := by
  induction l <;> first | grind [findPoll] | grind (splits := 20) [findPoll, Option.isSome]
theorem countPollStatus_app_add (st : PollStatus) (l m : List PollReq) : countPollStatus st (l ++ m) = countPollStatus st l + countPollStatus st m := by
  induction l <;> first | grind [countPollStatus] | grind (splits := 20) [countPollStatus, Option.isSome]
theorem sumPollCqes_app_add  (l m : List PollReq) : sumPollCqes  (l ++ m) = sumPollCqes  l + sumPollCqes  m := by
  induction l <;> first | grind [sumPollCqes] | grind (splits := 20) [sumPollCqes, Option.isSome]
theorem countPollStatus_updatePoll (st : PollStatus) (k : Nat) (fn : PollReq → PollReq) (l : List PollReq) (e : PollReq) (h : findPoll k l = some e) : countPollStatus st (updatePoll k fn l) + ((if e.status == st then 1 else 0)) = countPollStatus st l + ((if (fn e).status == st then 1 else 0)) := by
  induction l <;> first | grind [findPoll, updatePoll, countPollStatus] | grind (splits := 20) [findPoll, updatePoll, countPollStatus, Option.isSome]
theorem countPollStatus_findPoll_ge (st : PollStatus) (k : Nat) (l : List PollReq) (e : PollReq) (h : findPoll k l = some e) : ((if e.status == st then 1 else 0)) ≤ countPollStatus st l := by
  induction l <;> first | grind [findPoll, countPollStatus] | grind (splits := 20) [findPoll, countPollStatus, Option.isSome]
theorem noDupPollReqs_n_hh (l : List PollReq) : (noDupPollReqs l) ↔ (l.map (·.reqId)).Nodup := by
  induction l with
  | nil => simp [noDupPollReqs]
  | cons a0 t ih => simp only [noDupPollReqs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupPollReqs_ap_id (a : PollReq) (l : List PollReq) (h : noDupPollReqs l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : noDupPollReqs (l ++ [a]) := by
  rw [noDupPollReqs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updatePoll_reqId_s_hh (rid : Nat) (f : PollReq → PollReq) (l : List PollReq) (hf_f : ∀ x, (f x).reqId = x.reqId) : ((updatePoll rid f l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [updatePoll]
  | cons a0 t ih =>
    simp only [updatePoll, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupPollReqs_updatePoll_id (rid : Nat) (f : PollReq → PollReq) (l : List PollReq) (hf_f : ∀ x, (f x).reqId = x.reqId) (h : noDupPollReqs l) : noDupPollReqs (updatePoll rid f l) := by
  rw [noDupPollReqs_n_hh] at h ⊢; exact h.sublist (updatePoll_reqId_s_hh rid f l hf_f)
theorem countPollStatus_findPoll_fle (st : PollStatus) (k0 : Nat) (l0 : List PollReq) (e0 : PollReq) (h : findPoll k0 l0 = some e0) : (if e0.status == st then 1 else 0) ≤ countPollStatus st l0 := by
  induction l0 with
  | nil => simp [findPoll] at h
  | cons a0 t0 ih =>
    simp only [findPoll] at h; split at h
    · cases h; simp only [countPollStatus]; omega
    · have := ih h; simp only [countPollStatus]; omega
theorem sumPollCqes_findPoll_fle  (k0 : Nat) (l0 : List PollReq) (e0 : PollReq) (h : findPoll k0 l0 = some e0) : e0.cqeCount ≤ sumPollCqes l0 := by
  induction l0 with
  | nil => simp [findPoll] at h
  | cons a0 t0 ih =>
    simp only [findPoll] at h; split at h
    · cases h; simp only [sumPollCqes]; omega
    · have := ih h; simp only [sumPollCqes]; omega
--w137
theorem fp (k : Nat) (l : List PollReq) : (findPoll k l = none → ∀ x ∈ l, x.reqId ≠ k) ∧ ∀ e, findPoll k l = some e → e ∈ l ∧ e.reqId = k := by
  induction l with
  | nil => simp [findPoll]
  | cons a t ih => simp only [findPoll]; split
                   · rename_i c; simp at c; exact ⟨by simp, fun e h => by cases h; exact ⟨by simp, c⟩⟩
                   · rename_i c; simp at c; exact ⟨fun h x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact c) (ih.1 h x), fun e h => ⟨by simp [(ih.2 e h).1], (ih.2 e h).2⟩⟩
def ct (c : PollReq) : Nat := if c.status == .armed then 1 else 0
theorem ap (x : PollReq) (l : List PollReq) : ((∀ y ∈ l, y.reqId ≠ x.reqId) → noDupPollReqs l → noDupPollReqs (l ++ [x])) ∧ countPollStatus .armed (l ++ [x]) = countPollStatus .armed l + ct x ∧ sumPollCqes (l ++ [x]) = sumPollCqes l + x.cqeCount := by
  induction l with
  | nil => simp [noDupPollReqs, countPollStatus, sumPollCqes, ct]
  | cons a t ih => obtain ⟨p, q, r⟩ := ih; refine ⟨fun h1 h2 => ⟨fun y hy => ?_, p (fun y hy => h1 y (by simp [hy])) h2.2⟩, by simp only [List.cons_append, countPollStatus]; omega, by simp only [List.cons_append, sumPollCqes]; omega⟩
                   rcases List.mem_append.1 hy with g | g
                   · exact h2.1 y g
                   · simp at g; subst g; exact fun e => h1 a (by simp) e.symm
theorem uu (k : Nat) (f : PollReq → PollReq) (hf : ∀ x, (f x).reqId = x.reqId ∧ (f x).multishot = x.multishot) (l : List PollReq) (hn : noDupPollReqs l) (t : PollReq) (ht : t ∈ l) (hk : t.reqId = k) : countPollStatus .armed (updatePoll k f l) + ct t = countPollStatus .armed l + ct (f t) ∧ sumPollCqes (updatePoll k f l) + t.cqeCount = sumPollCqes l + (f t).cqeCount ∧ (∀ x ∈ updatePoll k f l, x ∈ l ∨ x = f t) ∧ noDupPollReqs (updatePoll k f l) ∧ ∀ x ∈ l, ∃ y ∈ updatePoll k f l, y.reqId = x.reqId ∧ y.multishot = x.multishot := by
  induction l with
  | nil => simp at ht
  | cons a r ih => simp only [updatePoll]; split
                   · rename_i c; simp at c; have e : t = a := by rcases List.mem_cons.1 ht with g | g
                                                                 · exact g
                                                                 · exact absurd (hk.trans c.symm) (hn.1 t g)
                     subst e; refine ⟨?_, ?_, fun x hx => ?_, ⟨fun x hx => by rw [(hf t).1]; exact hn.1 x hx, hn.2⟩, fun x hx => ?_⟩
                     · simp only [countPollStatus, ct]; omega
                     · simp only [sumPollCqes]; omega
                     · rcases List.mem_cons.1 hx with g | g <;> simp [g]
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨f t, by simp, by rw [g]; exact hf t⟩
                       · exact ⟨x, by simp [g], rfl, rfl⟩
                   · rename_i c; simp at c; have ht2 := (List.mem_cons.1 ht).resolve_left (fun e => c (e ▸ hk))
                     obtain ⟨a1, a2, a3, a4, a5⟩ := ih hn.2 ht2; refine ⟨by simp only [countPollStatus]; omega, by simp only [sumPollCqes]; omega, fun x hx => ?_, ⟨fun x hx => ?_, a4⟩, fun x hx => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · rcases a3 x g with r | r <;> simp [r]
                     · rcases a3 x hx with r | r
                       · exact hn.1 x r
                       · rw [r, (hf t).1, hk]; exact fun e => c e.symm
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨a, by simp, by rw [g]; exact ⟨rfl, rfl⟩⟩
                       · obtain ⟨y, y1, y2⟩ := a5 x g; exact ⟨y, by simp [y1], y2⟩
def P (r : PollReq) : Prop := (r.status = .armed → r.terminalPosted = false ∧ (r.cqeCount = 0 ∨ (r.multishot = true ∧ r.lastMoreFlag = true))) ∧ (r.status ≠ .armed → r.terminalPosted = true ∧ r.lastMoreFlag = false ∧ 1 ≤ r.cqeCount) ∧ (r.multishot = false → r.cqeCount ≤ 1)
theorem v1 (s : PollState) (k d m : Nat) (b : Bool) (h : ValidPoll s) (e : (decide (0 < m) && findPoll k s.reqs == none) = true) : ValidPoll { s with reqs := s.reqs ++ [⟨k, d, m, b, .armed, 0, false, false⟩], armedCount := s.armedCount + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h; simp at e; have q := ap ⟨k, d, m, b, .armed, 0, false, false⟩ s.reqs
  refine ⟨q.1 ((fp _ _).1 e.2) b1, fun r hr => ?_, fun c hc g => ?_, by rw [q.2.1]; simp [ct, b4], by rw [q.2.2]; simpa using b5, b6⟩
  · rcases List.mem_append.1 hr with g | g
    · exact b2 r g
    · simp at g; rw [g]; simp
  · obtain ⟨r, r1, r2⟩ := b3 c hc g; exact ⟨r, by simp [r1], r2⟩
theorem v0 (s : PollState) (k : Nat) (f : PollReq → PollReq) (hf : ∀ x, (f x).reqId = x.reqId ∧ (f x).multishot = x.multishot) (r : PollReq) (q0 : PollCqe) (a b c d g : Nat) (h : ValidPoll s) (e : findPoll k s.reqs = some r) (hp : P r → P (f r)) (hc : (f r).cqeCount = r.cqeCount + 1) (hq : q0.moreFlag = true → q0.reqId = k ∧ r.multishot = true) (h1 : a + ct r = s.armedCount + ct (f r)) (h2 : b + c = s.totalMoreCqes + s.totalTerminalCqes + 1) : ValidPoll ⟨updatePoll k f s.reqs, q0 :: s.cqes, a, b, c, d, g⟩ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h; have w := (fp _ _).2 _ e; obtain ⟨a1, a2, a3, a4, a5⟩ := uu k f hf _ b1 r w.1 w.2
  refine ⟨a4, fun x hx => ?_, fun y hy z => ?_, by dsimp only; omega, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
  · rcases a3 x hx with g | g
    · exact b2 x g
    · rw [g]; exact hp (b2 r w.1)
  · rcases List.mem_cons.1 hy with g | g
    · rw [g] at z ⊢; have t := hq z; obtain ⟨u, u1, u2, u3⟩ := a5 r w.1; exact ⟨u, u1, by rw [u2, t.1, w.2], u3.trans t.2⟩
    · obtain ⟨u, u1, u2, u3⟩ := b3 y g z; obtain ⟨t, t1, t2, t3⟩ := a5 u u1; exact ⟨t, t1, t2.trans u2, t3.trans u3⟩
theorem v2 (s : PollState) (k v : Nat) (o : Bool) (r : PollReq) (h : ValidPoll s) (e : findPoll k s.reqs = some r) (e1 : (r.status == .armed && decide (0 < v)) = true) (e2 : (r.multishot && !o) = true) : ValidPoll { s with reqs := updatePoll k (fun x => { x with cqeCount := x.cqeCount + 1, lastMoreFlag := true }) s.reqs, cqes := ⟨k, v, true⟩ :: s.cqes, totalMoreCqes := s.totalMoreCqes + 1 } := by
  simp at e1 e2; refine v0 s k (fun x => { x with cqeCount := x.cqeCount + 1, lastMoreFlag := true }) (fun _ => ⟨rfl, rfl⟩) r _ _ _ _ _ _ h e (fun q => ?_) rfl (fun _ => ⟨rfl, e2.1⟩) rfl (by omega)
  unfold P at q ⊢; simp [e1.1, e2.1] at q ⊢; exact q.1
theorem pd (r : PollReq) (p : PollStatus) (hp : p ≠ .armed) (h1 : r.status = .armed) (h2 : r.multishot = false ∨ True) (q : P r) : P { r with status := p, cqeCount := r.cqeCount + 1, lastMoreFlag := false, terminalPosted := true } := by
  refine ⟨fun g => absurd g hp, fun _ => ⟨rfl, rfl, by dsimp only; omega⟩, fun g => ?_⟩
  dsimp only at g ⊢; rcases (q.1 h1).2 with z | z
  · omega
  · rw [g] at z; cases z.1
theorem v3 (s : PollState) (k v : Nat) (r : PollReq) (h : ValidPoll s) (e : findPoll k s.reqs = some r) (e1 : (r.status == .armed && decide (0 < v)) = true) : ValidPoll { s with reqs := updatePoll k (fun x => { x with status := .disarmed, cqeCount := x.cqeCount + 1, lastMoreFlag := false, terminalPosted := true }) s.reqs, cqes := ⟨k, v, false⟩ :: s.cqes, armedCount := s.armedCount - 1, totalTerminalCqes := s.totalTerminalCqes + 1 } := by
  simp at e1; have w := (fp _ _).2 _ e; have z := (uu k id (fun _ => ⟨rfl, rfl⟩) _ h.1 r w.1 w.2).1; have b4 := h.2.2.2.1
  have : 1 ≤ countPollStatus .armed s.reqs := by { have : ∀ l : List PollReq, r ∈ l → 1 ≤ countPollStatus .armed l := by { intro l; induction l with | nil => simp | cons a t ih => intro hm; simp only [countPollStatus]; rcases List.mem_cons.1 hm with g | g; · { rw [← g]; simp [e1.1] }; · { have := ih g; omega } }; exact this _ w.1 }
  exact v0 s k (fun x => { x with status := .disarmed, cqeCount := x.cqeCount + 1, lastMoreFlag := false, terminalPosted := true }) (fun _ => ⟨rfl, rfl⟩) r _ _ _ _ _ _ h e (pd r _ (by simp) e1.1 (Or.inr trivial)) rfl (fun g => by cases g) (by simp [ct, e1.1]; omega) (by omega)
theorem v4 (s : PollState) (k : Nat) (r : PollReq) (h : ValidPoll s) (e : findPoll k s.reqs = some r) (e1 : (r.status == .armed) = true) : ValidPoll { s with reqs := updatePoll k (fun x => { x with status := .removed, cqeCount := x.cqeCount + 1, lastMoreFlag := false, terminalPosted := true }) s.reqs, cqes := ⟨k, 0, false⟩ :: s.cqes, armedCount := s.armedCount - 1, totalTerminalCqes := s.totalTerminalCqes + 1, totalRemoved := s.totalRemoved + 1 } := by
  simp at e1; have w := (fp _ _).2 _ e; have b4 := h.2.2.2.1
  have : 1 ≤ countPollStatus .armed s.reqs := by { have : ∀ l : List PollReq, r ∈ l → 1 ≤ countPollStatus .armed l := by { intro l; induction l with | nil => simp | cons a t ih => intro hm; simp only [countPollStatus]; rcases List.mem_cons.1 hm with g | g; · { rw [← g]; simp [e1] }; · { have := ih g; omega } }; exact this _ w.1 }
  exact v0 s k (fun x => { x with status := .removed, cqeCount := x.cqeCount + 1, lastMoreFlag := false, terminalPosted := true }) (fun _ => ⟨rfl, rfl⟩) r _ _ _ _ _ _ h e (pd r _ (by simp) e1 (Or.inr trivial)) rfl (fun g => by cases g) (by simp [ct, e1]; omega) (by omega)
--nohint ct
--nohint P
--stepalt have q := v1 s _ _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ _ _ _ hv0 (by assumption) (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v3 s _ _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v4 s _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2

--nohint fp
--nohint ap
--nohint uu
--nohint v1
--nohint v0
--nohint v2
--nohint pd
--nohint v3
--nohint v4
theorem foz (j k : Nat) (f : PollReq → PollReq) (hf : ∀ x, (f x).reqId = x.reqId) (l : List PollReq) (h : j ≠ k) : findPoll j (updatePoll k f l) = findPoll j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updatePoll]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.reqId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findPoll, hf, if_neg z]
                   · simp only [findPoll, ih]
theorem fqz (k : Nat) (f : PollReq → PollReq) (hf : ∀ x, (f x).reqId = x.reqId) (l : List PollReq) (e : PollReq) (h : findPoll k l = some e) : findPoll k (updatePoll k f l) = some (f e) := by
  induction l with
  | nil => simp [findPoll] at h
  | cons a t ih => simp only [findPoll] at h; simp only [updatePoll]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findPoll, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findPoll, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fap (k : Nat) (a v : PollReq) (l : List PollReq) (h : findPoll k l = some v) : findPoll k (l ++ [a]) = some v := by
  induction l with
  | nil => simp [findPoll] at h
  | cons b t ih => simp only [List.cons_append, findPoll] at h ⊢; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
--nohint fap

theorem fzz (s : PollState) (op : PollOp) (k : Nat) (v : PollReq) (hp : v.status ≠ .armed) (h : findPoll k s.reqs = some v) : findPoll k (stepPoll s op).reqs = some v := by
  cases op <;> simp only [stepPoll] <;> (repeat' split) <;> first | exact h | exact fap _ _ _ _ h | (refine (foz _ _ _ (by intro _; rfl) _ ?_).trans h; intro e; subst e; simp_all; done) | (simp only [findPoll]; split <;> simp_all; done) | grind
theorem fzr (k : Nat) (v : PollReq) (hp : v.status ≠ .armed) (ops : List PollOp) : ∀ s : PollState, findPoll k s.reqs = some v → findPoll k (runPoll s ops).reqs = some v := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (fzz s o k v hp h)
--nohint fzz
--nohint fzr
--genstep
theorem step_ok (s : PollState) (op : PollOp) (h : ValidPoll s) : ValidPoll (stepPoll s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepPoll]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ _ hv0 (by assumption)) | (exact v2 s _ _ _ _ hv0 (by assumption) (by assumption) (by assumption)) | (exact v3 s _ _ _ hv0 (by assumption) (by assumption)) | (exact v4 s _ _ hv0 (by assumption) (by assumption)) | (simp only [ValidPoll] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes] | simp_all [findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes] | skip)
--endgenstep


theorem run_ok (ops : List PollOp) : ∀ s, ValidPoll s → ValidPoll (runPoll s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPoll (initPoll ) := by
  first | (simp [ValidPoll, initPoll, findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes, findPoll_mem, findPoll_none, findPoll_isNone, updatePoll_mem, updatePoll_same, updatePoll_other, sumPollCqes_updatePoll, sumPollCqes_findPoll_le, updatePoll_length, sumPollCqes_append, findPoll_gs, findPoll_gn, countPollStatus_app_add, sumPollCqes_app_add, countPollStatus_updatePoll, countPollStatus_findPoll_ge, noDupPollReqs_ap_id, noDupPollReqs_updatePoll_id, countPollStatus_findPoll_fle, sumPollCqes_findPoll_fle]; done) | grind [ValidPoll, initPoll, findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes, findPoll_mem, findPoll_none, findPoll_isNone, updatePoll_mem, updatePoll_same, updatePoll_other, sumPollCqes_updatePoll, sumPollCqes_findPoll_le, updatePoll_length, sumPollCqes_append, findPoll_gs, findPoll_gn, countPollStatus_app_add, sumPollCqes_app_add, countPollStatus_updatePoll, countPollStatus_findPoll_ge, noDupPollReqs_ap_id, noDupPollReqs_updatePoll_id, countPollStatus_findPoll_fle, sumPollCqes_findPoll_fle] | (simp [ValidPoll, initPoll, findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes, findPoll_mem, findPoll_none, findPoll_isNone, updatePoll_mem, updatePoll_same, updatePoll_other, sumPollCqes_updatePoll, sumPollCqes_findPoll_le, updatePoll_length, sumPollCqes_append, findPoll_gs, findPoll_gn, countPollStatus_app_add, sumPollCqes_app_add, countPollStatus_updatePoll, countPollStatus_findPoll_ge, noDupPollReqs_ap_id, noDupPollReqs_updatePoll_id, countPollStatus_findPoll_fle, sumPollCqes_findPoll_fle]; omega)
theorem reach_ok  (ops : List PollOp) : ValidPoll (runPoll (initPoll ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPoll (initPoll ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPoll, initPoll, findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes, findPoll_mem, findPoll_none, findPoll_isNone, updatePoll_mem, updatePoll_same, updatePoll_other, sumPollCqes_updatePoll, sumPollCqes_findPoll_le, updatePoll_length, sumPollCqes_append, findPoll_gs, findPoll_gn, countPollStatus_app_add, sumPollCqes_app_add, countPollStatus_updatePoll, countPollStatus_findPoll_ge, noDupPollReqs_ap_id, noDupPollReqs_updatePoll_id, countPollStatus_findPoll_fle, sumPollCqes_findPoll_fle]; done) | grind [ValidPoll, initPoll, findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes, findPoll_mem, findPoll_none, findPoll_isNone, updatePoll_mem, updatePoll_same, updatePoll_other, sumPollCqes_updatePoll, sumPollCqes_findPoll_le, updatePoll_length, sumPollCqes_append, findPoll_gs, findPoll_gn, countPollStatus_app_add, sumPollCqes_app_add, countPollStatus_updatePoll, countPollStatus_findPoll_ge, noDupPollReqs_ap_id, noDupPollReqs_updatePoll_id, countPollStatus_findPoll_fle, sumPollCqes_findPoll_fle] | (simp [ValidPoll, initPoll, findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes, findPoll_mem, findPoll_none, findPoll_isNone, updatePoll_mem, updatePoll_same, updatePoll_other, sumPollCqes_updatePoll, sumPollCqes_findPoll_le, updatePoll_length, sumPollCqes_append, findPoll_gs, findPoll_gn, countPollStatus_app_add, sumPollCqes_app_add, countPollStatus_updatePoll, countPollStatus_findPoll_ge, noDupPollReqs_ap_id, noDupPollReqs_updatePoll_id, countPollStatus_findPoll_fle, sumPollCqes_findPoll_fle]; omega))
  · grind [ValidPoll, stepPoll, findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes, findPoll_mem, findPoll_none, findPoll_isNone, updatePoll_mem, updatePoll_same, updatePoll_other, sumPollCqes_updatePoll, sumPollCqes_findPoll_le, updatePoll_length, sumPollCqes_append, findPoll_gs, findPoll_gn, countPollStatus_app_add, sumPollCqes_app_add, countPollStatus_updatePoll, countPollStatus_findPoll_ge, noDupPollReqs_ap_id, noDupPollReqs_updatePoll_id, countPollStatus_findPoll_fle, sumPollCqes_findPoll_fle]
  · (simp_all [findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes, initPoll, stepPoll, runPoll, ValidPoll, pollWitnessTrace, findPoll_mem, findPoll_none, findPoll_isNone, updatePoll_mem, updatePoll_same, updatePoll_other, sumPollCqes_updatePoll, sumPollCqes_findPoll_le, updatePoll_length, sumPollCqes_append, findPoll_gs, findPoll_gn, countPollStatus_app_add, sumPollCqes_app_add, countPollStatus_updatePoll, countPollStatus_findPoll_ge, noDupPollReqs_ap_id, noDupPollReqs_updatePoll_id, countPollStatus_findPoll_fle, sumPollCqes_findPoll_fle]; done)
  · (simp_all [findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes, initPoll, stepPoll, runPoll, ValidPoll, pollWitnessTrace, findPoll_mem, findPoll_none, findPoll_isNone, updatePoll_mem, updatePoll_same, updatePoll_other, sumPollCqes_updatePoll, sumPollCqes_findPoll_le, updatePoll_length, sumPollCqes_append, findPoll_gs, findPoll_gn, countPollStatus_app_add, sumPollCqes_app_add, countPollStatus_updatePoll, countPollStatus_findPoll_ge, noDupPollReqs_ap_id, noDupPollReqs_updatePoll_id, countPollStatus_findPoll_fle, sumPollCqes_findPoll_fle]; done)
  · (simp_all [findPoll, updatePoll, noDupPollReqs, countPollStatus, sumPollCqes, initPoll, stepPoll, runPoll, ValidPoll, pollWitnessTrace, findPoll_mem, findPoll_none, findPoll_isNone, updatePoll_mem, updatePoll_same, updatePoll_other, sumPollCqes_updatePoll, sumPollCqes_findPoll_le, updatePoll_length, sumPollCqes_append, findPoll_gs, findPoll_gn, countPollStatus_app_add, sumPollCqes_app_add, countPollStatus_updatePoll, countPollStatus_findPoll_ge, noDupPollReqs_ap_id, noDupPollReqs_updatePoll_id, countPollStatus_findPoll_fle, sumPollCqes_findPoll_fle]; done)
  · rename_i s ops k r h h1 h2
    refine ⟨{ r with status := .removed, cqeCount := r.cqeCount + 1, lastMoreFlag := false, terminalPosted := true }, fzr k _ (by simp) ops _ ?_, rfl, rfl, rfl, rfl⟩
    simp only [stepPoll, h1, h2, beq_self_eq_true, if_true]; exact fqz k (fun x => { x with status := .removed, cqeCount := x.cqeCount + 1, lastMoreFlag := false, terminalPosted := true }) (fun _ => rfl) _ _ h1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
