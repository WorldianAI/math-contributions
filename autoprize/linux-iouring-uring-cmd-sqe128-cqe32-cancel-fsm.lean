/-
  AutoPrize (autoprize.org), problem linux-iouring-uring-cmd-sqe128-cqe32-cancel-fsm
  Accepted 2026-12-31, proof id 59810, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findCmd_mem (k : Nat) (l : List UringCmd) (e : UringCmd) (h : findCmd k l = some e) : e ∈ l ∧ e.cmdId = k := by
  induction l <;> first | grind [findCmd] | grind (splits := 20) [findCmd, Option.isSome]
theorem findCmd_none (k : Nat) (l : List UringCmd) (h : findCmd k l = none) : ∀ e ∈ l, e.cmdId ≠ k := by
  induction l <;> first | grind [findCmd] | grind (splits := 20) [findCmd, Option.isSome]
theorem findCmd_isNone (k : Nat) (l : List UringCmd) (h : (findCmd k l).isSome = false) : findCmd k l = none := by
  induction l <;> first | grind [findCmd, Option.isSome] | grind (splits := 20) [findCmd, Option.isSome, Option.isSome]
theorem updateCmd_mem (k : Nat) (fn : UringCmd → UringCmd) (l : List UringCmd) (x : UringCmd) (h : x ∈ updateCmd k fn l) : x ∈ l ∨ ∃ e, findCmd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findCmd, updateCmd] | grind (splits := 20) [findCmd, updateCmd, Option.isSome]
theorem updateCmd_same (k : Nat) (fn : UringCmd → UringCmd) (l : List UringCmd) (hf : ∀ e, (fn e).cmdId = e.cmdId) : findCmd k (updateCmd k fn l) = (findCmd k l).map fn := by
  induction l <;> first | grind [findCmd, updateCmd] | grind (splits := 20) [findCmd, updateCmd, Option.isSome]
theorem updateCmd_other (k j : Nat) (fn : UringCmd → UringCmd) (l : List UringCmd) (hf : ∀ e, (fn e).cmdId = e.cmdId) (h : j ≠ k) : findCmd j (updateCmd k fn l) = findCmd j l := by
  induction l <;> first | grind [findCmd, updateCmd] | grind (splits := 20) [findCmd, updateCmd, Option.isSome]
theorem updateCmd_length (k : Nat) (fn : UringCmd → UringCmd) (l : List UringCmd) : (updateCmd k fn l).length = l.length := by
  induction l <;> first | grind [updateCmd] | grind (splits := 20) [updateCmd, Option.isSome]
theorem hasCqe_ex_cmdId (k : Nat) (l : List Cqe32Entry) : hasCqe k l = true ↔ ∃ e ∈ l, e.cmdId = k := by
  induction l <;> first | grind [hasCqe] | grind (splits := 20) [hasCqe, Option.isSome]
theorem findCmd_gs (cid : Nat) (l : List UringCmd) (x : UringCmd) (h : findCmd cid l = some x) : x ∈ l ∧ (x.cmdId == cid) := by
  induction l <;> first | grind [findCmd] | grind (splits := 20) [findCmd, Option.isSome]
theorem findCmd_gn (cid : Nat) (l : List UringCmd) (h : findCmd cid l = none) : ∀ x ∈ l, ¬(x.cmdId == cid) := by
  induction l <;> first | grind [findCmd] | grind (splits := 20) [findCmd, Option.isSome]
theorem hasCqe_gx (cid : Nat) (l : List Cqe32Entry) : hasCqe cid l = true ↔ ∃ x ∈ l, ((x.cmdId == cid)) := by
  induction l <;> first | grind [hasCqe] | grind (splits := 20) [hasCqe, Option.isSome]
theorem hasCqe_app_or (cid : Nat) (l m : List Cqe32Entry) : hasCqe cid (l ++ m) = (hasCqe cid l || hasCqe cid m) := by
  induction l <;> first | grind [hasCqe] | grind (splits := 20) [hasCqe, Option.isSome]
theorem countCmdPhase_app_add (p : CmdPhase) (l m : List UringCmd) : countCmdPhase p (l ++ m) = countCmdPhase p l + countCmdPhase p m := by
  induction l <;> first | grind [countCmdPhase] | grind (splits := 20) [countCmdPhase, Option.isSome]
theorem countCmdPhase_updateCmd (p : CmdPhase) (k : Nat) (fn : UringCmd → UringCmd) (l : List UringCmd) (e : UringCmd) (h : findCmd k l = some e) : countCmdPhase p (updateCmd k fn l) + ((if e.phase == p then 1 else 0)) = countCmdPhase p l + ((if (fn e).phase == p then 1 else 0)) := by
  induction l <;> first | grind [findCmd, updateCmd, countCmdPhase] | grind (splits := 20) [findCmd, updateCmd, countCmdPhase, Option.isSome]
theorem countCmdPhase_findCmd_ge (p : CmdPhase) (k : Nat) (l : List UringCmd) (e : UringCmd) (h : findCmd k l = some e) : ((if e.phase == p then 1 else 0)) ≤ countCmdPhase p l := by
  induction l <;> first | grind [findCmd, countCmdPhase] | grind (splits := 20) [findCmd, countCmdPhase, Option.isSome]
theorem noDupCmds_n_hh (l : List UringCmd) : (noDupCmds l) ↔ (l.map (·.cmdId)).Nodup := by
  induction l with
  | nil => simp [noDupCmds]
  | cons a0 t ih => simp only [noDupCmds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupCqeIds_n_hh (l : List Cqe32Entry) : (noDupCqeIds l) ↔ (l.map (·.cmdId)).Nodup := by
  induction l with
  | nil => simp [noDupCqeIds]
  | cons a0 t ih => simp only [noDupCqeIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupCmds_ap_id (a : UringCmd) (l : List UringCmd) (h : noDupCmds l) (h2 : ∀ x ∈ l, x.cmdId ≠ a.cmdId) : noDupCmds (l ++ [a]) := by
  rw [noDupCmds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateCmd_cmdId_s_hh (cid : Nat) (f : UringCmd → UringCmd) (l : List UringCmd) (hf_f : ∀ x, (f x).cmdId = x.cmdId) : ((updateCmd cid f l).map (·.cmdId)).Sublist (l.map (·.cmdId)) := by
  induction l with
  | nil => simp [updateCmd]
  | cons a0 t ih =>
    simp only [updateCmd, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupCmds_updateCmd_id (cid : Nat) (f : UringCmd → UringCmd) (l : List UringCmd) (hf_f : ∀ x, (f x).cmdId = x.cmdId) (h : noDupCmds l) : noDupCmds (updateCmd cid f l) := by
  rw [noDupCmds_n_hh] at h ⊢; exact h.sublist (updateCmd_cmdId_s_hh cid f l hf_f)
theorem noDupCqeIds_ap_id (a : Cqe32Entry) (l : List Cqe32Entry) (h : noDupCqeIds l) (h2 : ∀ x ∈ l, x.cmdId ≠ a.cmdId) : noDupCqeIds (l ++ [a]) := by
  rw [noDupCqeIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem countCmdPhase_findCmd_fle (p : CmdPhase) (k0 : Nat) (l0 : List UringCmd) (e0 : UringCmd) (h : findCmd k0 l0 = some e0) : (if e0.phase == p then 1 else 0) ≤ countCmdPhase p l0 := by
  induction l0 with
  | nil => simp [findCmd] at h
  | cons a0 t0 ih =>
    simp only [findCmd] at h; split at h
    · cases h; simp only [countCmdPhase]; omega
    · have := ih h; simp only [countCmdPhase]; omega
--w135
theorem fn (k : Nat) (l : List UringCmd) : (findCmd k l = none ↔ ∀ x ∈ l, x.cmdId ≠ k) ∧ ∀ c, findCmd k l = some c → c ∈ l ∧ c.cmdId = k := by
  induction l with
  | nil => simp [findCmd]
  | cons a t ih => simp only [findCmd]; split
                   · rename_i c; simp at c; exact ⟨by simp [c], fun x e => by cases e; exact ⟨by simp, c⟩⟩
                   · rename_i c; simp at c; exact ⟨by rw [ih.1]; simp [c], fun x e => ⟨by simp [(ih.2 x e).1], (ih.2 x e).2⟩⟩
theorem hc (k : Nat) (l : List Cqe32Entry) : hasCqe k l = true ↔ ∃ q ∈ l, q.cmdId = k := by
  induction l with
  | nil => simp [hasCqe]
  | cons a t ih => simp [hasCqe, ih]
theorem na (l : List Cqe32Entry) (x : Cqe32Entry) (h : noDupCqeIds l) (hx : ∀ y ∈ l, y.cmdId ≠ x.cmdId) : noDupCqeIds (l ++ [x]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih => refine ⟨fun y hy => ?_, ih h.2 (fun y hy => hx y (by simp [hy]))⟩; rcases List.mem_append.1 hy with q | q
                   · exact h.1 y q
                   · simp at q; subst q; exact fun e => hx a (by simp) e.symm
def ct (p : CmdPhase) (c : UringCmd) : Nat := if c.phase == p then 1 else 0
theorem uu (k : Nat) (f : UringCmd → UringCmd) (hf : ∀ x, (f x).cmdId = x.cmdId) (l : List UringCmd) (hn : noDupCmds l) (t : UringCmd) (ht : t ∈ l) (hk : t.cmdId = k) : (updateCmd k f l).length = l.length ∧ (∀ b, countCmdPhase b (updateCmd k f l) + ct b t = countCmdPhase b l + ct b (f t)) ∧ (∀ x ∈ updateCmd k f l, (x ∈ l ∧ x.cmdId ≠ k) ∨ x = f t) ∧ noDupCmds (updateCmd k f l) ∧ ∀ j, findCmd j (updateCmd k f l) = none ↔ findCmd j l = none := by
  induction l with
  | nil => simp at ht
  | cons a r ih => simp only [updateCmd]; split
                   · rename_i c; simp at c; have e : t = a := by rcases List.mem_cons.1 ht with g | g
                                                                 · exact g
                                                                 · exact absurd (hk.trans c.symm) (hn.1 t g)
                     subst e; refine ⟨rfl, fun b => ?_, fun x hx => ?_, ⟨fun x hx => by rw [hf]; exact hn.1 x hx, hn.2⟩, fun j => by simp only [findCmd, hf]; split <;> simp⟩
                     · simp only [countCmdPhase, ct]; omega
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · exact Or.inl ⟨by simp [g], by rw [← hk]; exact hn.1 x g⟩
                   · rename_i c; simp at c; have ht2 := (List.mem_cons.1 ht).resolve_left (fun e => c (e ▸ hk))
                     obtain ⟨a1, a2, a3, a4, a5⟩ := ih hn.2 ht2; refine ⟨by simp [a1], fun b => by have := a2 b; simp only [countCmdPhase]; omega, fun x hx => ?_, ⟨fun x hx => ?_, a4⟩, fun j => by simp only [findCmd]; split <;> simp [a5]⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · rw [g]; exact Or.inl ⟨by simp, c⟩
                       · rcases a3 x g with r | r
                         · exact Or.inl ⟨by simp [r.1], r.2⟩
                         · exact Or.inr r
                     · rcases a3 x hx with r | r
                       · exact hn.1 x r.1
                       · rw [r, hf, hk]; exact fun e => c e.symm
theorem v1 (s : UringCmdState) (k n : Nat) (h : ValidUringCmd s) (e : ¬ (findCmd k s.cmds != none) = true) (e1 : ¬ maxCmdPayload s.sqe128 < n) : ValidUringCmd { s with cmds := ⟨k, n, .submitted, false⟩ :: s.cmds, submittedCount := s.submittedCount + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h; simp at e; have q := (fn _ _).1.1 e
  have z : hasCqe k s.cqes = false := by cases w : hasCqe k s.cqes with
    | false => rfl
    | true => obtain ⟨y, y1, y2⟩ := (hc _ _).1 w; exact absurd (y2 ▸ e) (b6 y y1)
  refine ⟨⟨q, b1⟩, b2, fun c hx => ?_, fun c hx => ?_, fun c hx => ?_, fun y hy g => ?_, by simp only [List.length_cons]; omega, b8, by simp [countCmdPhase, b9], b10⟩
  · rcases List.mem_cons.1 hx with g | g
    · rw [g]; exact Nat.le_of_not_lt e1
    · exact b3 c g
  · rcases List.mem_cons.1 hx with g | g
    · rw [g]; simp
    · exact b4 c g
  · rcases List.mem_cons.1 hx with g | g
    · rw [g]; simp [z]
    · exact b5 c g
  · refine b6 y hy ((fn _ _).1.2 fun x hx => (fn _ _).1.1 g x (by simp [hx]))
theorem v2 (s : UringCmdState) (k : Nat) (p : CmdPhase) (c : UringCmd) (h : ValidUringCmd s) (e : findCmd k s.cmds = some c) (hp : p ≠ .completed) (hc1 : c.phase ≠ .completed) : ValidUringCmd { s with cmds := updateCmd k (fun x => { x with phase := p }) s.cmds } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h; have q := (fn _ _).2 _ e; obtain ⟨a1, a2, a3, a4, a5⟩ := uu k (fun x => { x with phase := p }) (fun _ => rfl) _ b1 c q.1 q.2
  have z := a2 .completed; simp [ct, hp, hc1] at z
  refine ⟨a4, b2, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun y hy g => b6 y hy ((a5 _).1 g), b7.trans a1.symm, b8, b9.trans z.symm, b10⟩ <;> rcases a3 x hx with g | g
  · exact b3 x g.1
  · rw [g]; exact b3 c q.1
  · exact b4 x g.1
  · rw [g]; have := b4 c q.1; exact ⟨fun y => absurd y hp, fun y => absurd (this.2 y) hc1⟩
  · exact b5 x g.1
  · rw [g]; exact b5 c q.1
theorem v3 (s : UringCmdState) (k n : Nat) (x0 : Cqe32Entry) (c : UringCmd) (h : ValidUringCmd s) (e : findCmd k s.cmds = some c) (e1 : (c.phase != .completed && !c.cqePosted) = true) (hx0 : x0.cmdId = k) (hn : n ≤ s.canceledCount + 1) : ValidUringCmd { s with cmds := updateCmd k (fun x => { x with phase := .completed, cqePosted := true }) s.cmds, cqes := s.cqes ++ [x0], completedCount := s.completedCount + 1, canceledCount := n } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h; simp at e1; have q := (fn _ _).2 _ e; obtain ⟨a1, a2, a3, a4, a5⟩ := uu k (fun x => { x with phase := .completed, cqePosted := true }) (fun _ => rfl) _ b1 c q.1 q.2
  have z := a2 .completed; simp [ct, e1.1] at z
  have w : ∀ y ∈ s.cqes, y.cmdId ≠ k := fun y hy g => by
    have := (b5 c q.1).2 ((hc _ _).2 ⟨y, hy, g.trans q.2.symm⟩); rw [e1.2] at this; cases this
  refine ⟨a4, na _ _ b2 (fun y hy => by rw [hx0]; exact w y hy), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun y hy g => ?_, b7.trans a1.symm, by simp only [List.length_append, List.length_singleton]; omega, by dsimp only; omega, by dsimp only; omega⟩
  · rcases a3 x hx with g | g
    · exact b3 x g.1
    · rw [g]; exact b3 c q.1
  · rcases a3 x hx with g | g
    · exact b4 x g.1
    · rw [g]; simp
  · rcases a3 x hx with g | g
    · rw [b5 x g.1, hc, hc]; constructor
      · rintro ⟨y, y1, y2⟩; exact ⟨y, by simp [y1], y2⟩
      · rintro ⟨y, y1, y2⟩; rcases List.mem_append.1 y1 with r | r
        · exact ⟨y, r, y2⟩
        · simp at r; rw [r, hx0] at y2; exact absurd y2.symm g.2
    · rw [g, hc]; exact ⟨fun _ => ⟨x0, by simp, hx0.trans q.2.symm⟩, fun _ => rfl⟩
  · have g2 := (a5 _).1 g; rcases List.mem_append.1 hy with r | r
    · exact b6 y r g2
    · simp at r; rw [r, hx0, e] at g2; cases g2
--nohint ct
--stepalt have q := v1 s _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ _ _ hv0 (by assumption) (by simp) (by simp_all); first | exact q.1 | exact q.2
--stepalt have q := v3 s _ _ _ _ hv0 (by assumption) (by assumption) rfl (by (repeat' split) <;> omega); first | exact q.1 | exact q.2

--nohint fn
--nohint hc
--nohint na
--nohint uu
--nohint v1
--nohint v2
--nohint v3
--genstep
theorem step_ok (s : UringCmdState) (op : UringCmdOp) (h : ValidUringCmd s) : ValidUringCmd (stepUringCmd s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepUringCmd]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ hv0 (by assumption) (by assumption)) | (exact v2 s _ _ _ hv0 (by assumption) (by simp) (by simp_all)) | (exact v3 s _ _ _ _ hv0 (by assumption) (by assumption) rfl (by (repeat' split) <;> omega)) | (simp only [ValidUringCmd] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase] | simp_all [maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase] | skip)
--endgenstep


theorem run_ok (ops : List UringCmdOp) : ∀ s, ValidUringCmd s → ValidUringCmd (runUringCmd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (sqe128 : Bool) : ValidUringCmd (initUringCmd sqe128) := by
  first | (simp [ValidUringCmd, initUringCmd, maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; done) | grind [ValidUringCmd, initUringCmd, maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle] | (simp [ValidUringCmd, initUringCmd, maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; omega)
theorem reach_ok (sqe128 : Bool) (ops : List UringCmdOp) : ValidUringCmd (runUringCmd (initUringCmd sqe128) ops) := run_ok ops _ (init_ok sqe128)
grind_pattern reach_ok => runUringCmd (initUringCmd sqe128) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidUringCmd, initUringCmd, maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; done) | grind [ValidUringCmd, initUringCmd, maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle] | (simp [ValidUringCmd, initUringCmd, maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; omega))
  · (simp_all [maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, initUringCmd, stepUringCmd, runUringCmd, ValidUringCmd, uringCmdWitnessTrace, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; done)
  · (simp_all [maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, initUringCmd, stepUringCmd, runUringCmd, ValidUringCmd, uringCmdWitnessTrace, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; done)
  · (simp_all [maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, initUringCmd, stepUringCmd, runUringCmd, ValidUringCmd, uringCmdWitnessTrace, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; done)
  · (simp_all [maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, initUringCmd, stepUringCmd, runUringCmd, ValidUringCmd, uringCmdWitnessTrace, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; done)
  · (simp_all [maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, initUringCmd, stepUringCmd, runUringCmd, ValidUringCmd, uringCmdWitnessTrace, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; done)
  · (simp_all [maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, initUringCmd, stepUringCmd, runUringCmd, ValidUringCmd, uringCmdWitnessTrace, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; done)
  · (simp_all [maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, initUringCmd, stepUringCmd, runUringCmd, ValidUringCmd, uringCmdWitnessTrace, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; done)
  · (simp_all [maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, initUringCmd, stepUringCmd, runUringCmd, ValidUringCmd, uringCmdWitnessTrace, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]; done)
  · grind [ValidUringCmd, stepUringCmd, maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]
  · grind [ValidUringCmd, stepUringCmd, maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]
  · grind [ValidUringCmd, stepUringCmd, maxCmdPayload, findCmd, updateCmd, hasCqe, noDupCmds, noDupCqeIds, countCmdPhase, findCmd_mem, findCmd_none, findCmd_isNone, updateCmd_mem, updateCmd_same, updateCmd_other, updateCmd_length, hasCqe_ex_cmdId, findCmd_gs, findCmd_gn, hasCqe_gx, hasCqe_app_or, countCmdPhase_app_add, countCmdPhase_updateCmd, countCmdPhase_findCmd_ge, noDupCmds_ap_id, noDupCmds_updateCmd_id, noDupCqeIds_ap_id, countCmdPhase_findCmd_fle]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
