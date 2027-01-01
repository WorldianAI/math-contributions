/-
  AutoPrize (autoprize.org), problem linux-bpf-trampoline-slot-refcnt-rcu-free-law
  Accepted 2026-12-31, proof id 59942, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findLink_mem (k : Nat) (l : List TrampLink) (e : TrampLink) (h : findLink k l = some e) : e ∈ l ∧ e.linkId = k := by
  induction l <;> first | grind [findLink] | grind (splits := 20) [findLink, Option.isSome]
theorem findLink_none (k : Nat) (l : List TrampLink) (h : findLink k l = none) : ∀ e ∈ l, e.linkId ≠ k := by
  induction l <;> first | grind [findLink] | grind (splits := 20) [findLink, Option.isSome]
theorem findLink_isNone (k : Nat) (l : List TrampLink) (h : (findLink k l).isSome = false) : findLink k l = none := by
  induction l <;> first | grind [findLink, Option.isSome] | grind (splits := 20) [findLink, Option.isSome, Option.isSome]
theorem removeLink_len (k : Nat) (l : List TrampLink) (e : TrampLink) (h : findLink k l = some e) : (removeLink k l).length + 1 = l.length := by
  induction l <;> first | grind [findLink, removeLink] | grind (splits := 20) [findLink, removeLink, Option.isSome]
theorem findImg_mem (k : Nat) (l : List TrampImage) (e : TrampImage) (h : findImg k l = some e) : e ∈ l ∧ e.imgId = k := by
  induction l <;> first | grind [findImg] | grind (splits := 20) [findImg, Option.isSome]
theorem findImg_none (k : Nat) (l : List TrampImage) (h : findImg k l = none) : ∀ e ∈ l, e.imgId ≠ k := by
  induction l <;> first | grind [findImg] | grind (splits := 20) [findImg, Option.isSome]
theorem findImg_isNone (k : Nat) (l : List TrampImage) (h : (findImg k l).isSome = false) : findImg k l = none := by
  induction l <;> first | grind [findImg, Option.isSome] | grind (splits := 20) [findImg, Option.isSome, Option.isSome]
theorem removeLink_mem (k : Nat) (l : List TrampLink) (x : TrampLink) (h : x ∈ removeLink k l) : x ∈ l := by
  induction l <;> first | grind [removeLink] | grind (splits := 20) [removeLink, Option.isSome]
theorem hasLinkId_ex_linkId (k : Nat) (l : List TrampLink) : hasLinkId k l = true ↔ ∃ e ∈ l, e.linkId = k := by
  induction l <;> first | grind [hasLinkId] | grind (splits := 20) [hasLinkId, Option.isSome]
theorem hasLinkId_gx (lid : Nat) (l : List TrampLink) : hasLinkId lid l = true ↔ ∃ x ∈ l, ((x.linkId == lid)) := by
  induction l <;> first | grind [hasLinkId] | grind (splits := 20) [hasLinkId, Option.isSome]
theorem findLink_gs (lid : Nat) (l : List TrampLink) (x : TrampLink) (h : findLink lid l = some x) : x ∈ l ∧ (x.linkId == lid) := by
  induction l <;> first | grind [findLink] | grind (splits := 20) [findLink, Option.isSome]
theorem findLink_gn (lid : Nat) (l : List TrampLink) (h : findLink lid l = none) : ∀ x ∈ l, ¬(x.linkId == lid) := by
  induction l <;> first | grind [findLink] | grind (splits := 20) [findLink, Option.isSome]
theorem removeLink_gm (lid : Nat) (l : List TrampLink) (x : TrampLink) (h : x ∈ removeLink lid l) : x ∈ l := by
  induction l <;> first | grind [removeLink] | grind (splits := 20) [removeLink, Option.isSome]
theorem removeLink_gk (lid : Nat) (l : List TrampLink) (x : TrampLink) (h : x ∈ l) (hc : ¬(x.linkId == lid)) : x ∈ removeLink lid l := by
  induction l <;> first | grind [removeLink] | grind (splits := 20) [removeLink, Option.isSome]
theorem removeLink_findLink_gl (lid : Nat) (l : List TrampLink) (h : (findLink lid l).isSome = true) : (removeLink lid l).length + 1 = l.length := by
  induction l <;> first | grind [removeLink, findLink, Option.isSome] | grind (splits := 20) [removeLink, findLink, Option.isSome, Option.isSome]
theorem findImg_gs (iid : Nat) (l : List TrampImage) (x : TrampImage) (h : findImg iid l = some x) : x ∈ l ∧ (x.imgId == iid) := by
  induction l <;> first | grind [findImg] | grind (splits := 20) [findImg, Option.isSome]
theorem findImg_gn (iid : Nat) (l : List TrampImage) (h : findImg iid l = none) : ∀ x ∈ l, ¬(x.imgId == iid) := by
  induction l <;> first | grind [findImg] | grind (splits := 20) [findImg, Option.isSome]
theorem hasLinkId_app_or (lid : Nat) (l m : List TrampLink) : hasLinkId lid (l ++ m) = (hasLinkId lid l || hasLinkId lid m) := by
  induction l <;> first | grind [hasLinkId] | grind (splits := 20) [hasLinkId, Option.isSome]
theorem countKind_app_add (k : TrampKind) (l m : List TrampLink) : countKind k (l ++ m) = countKind k l + countKind k m := by
  induction l <;> first | grind [countKind] | grind (splits := 20) [countKind, Option.isSome]
theorem hasLinkId_m_hh (k : Nat) (l : List TrampLink) : hasLinkId k l = false ↔ ∀ e ∈ l, e.linkId ≠ k := by
  induction l with
  | nil => simp [hasLinkId]
  | cons a0 t ih => simp only [hasLinkId]; first | grind | (split <;> grind)
theorem noDupLinkIds_n_hh (l : List TrampLink) : (noDupLinkIds l) ↔ (l.map (·.linkId)).Nodup := by
  induction l with
  | nil => simp [noDupLinkIds]
  | cons a0 t ih => simp only [noDupLinkIds, List.map_cons, List.nodup_cons, List.mem_map, ih, hasLinkId_m_hh]; first | done | grind
theorem noDupLinkIds_ap_id (a : TrampLink) (l : List TrampLink) (h : noDupLinkIds l) (h2 : ∀ x ∈ l, x.linkId ≠ a.linkId) : noDupLinkIds (l ++ [a]) := by
  rw [noDupLinkIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeLink_linkId_s_hh (lid : Nat) (l : List TrampLink) : ((removeLink lid l).map (·.linkId)).Sublist (l.map (·.linkId)) := by
  induction l with
  | nil => simp [removeLink]
  | cons a0 t ih =>
    simp only [removeLink, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupLinkIds_removeLink_id (lid : Nat) (l : List TrampLink) (h : noDupLinkIds l) : noDupLinkIds (removeLink lid l) := by
  rw [noDupLinkIds_n_hh] at h ⊢; exact h.sublist (removeLink_linkId_s_hh lid l)
theorem countKind_findLink_fle (k : TrampKind) (k0 : Nat) (l0 : List TrampLink) (e0 : TrampLink) (h : findLink k0 l0 = some e0) : (if e0.kind == k then 1 else 0) ≤ countKind k l0 := by
  induction l0 with
  | nil => simp [findLink] at h
  | cons a0 t0 ih =>
    simp only [findLink] at h; split at h
    · cases h; simp only [countKind]; omega
    · have := ih h; simp only [countKind]; omega
theorem countKind_removeLink_frm (k : TrampKind) (k0 : Nat) (l0 : List TrampLink) (e0 : TrampLink) (h : findLink k0 l0 = some e0) : countKind k (removeLink k0 l0) + (if e0.kind == k then 1 else 0) = countKind k l0 := by
  induction l0 with
  | nil => simp [findLink] at h
  | cons a0 t0 ih =>
    simp only [findLink] at h; simp only [removeLink]; split at h
    · rename_i c; cases h; simp only [c, if_true, countKind]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countKind]; omega
--w146
def ck (k : TrampKind) (l : TrampLink) : Nat := if l.kind == k then 1 else 0
theorem hl (k : Nat) (l : List TrampLink) : hasLinkId k l = false ↔ ∀ x ∈ l, x.linkId ≠ k := by
  induction l with
  | nil => simp [hasLinkId]
  | cons a t ih => simp [hasLinkId, ih]
theorem rl (k : Nat) (l : List TrampLink) (t : TrampLink) (h : findLink k l = some t) : (removeLink k l).Sublist l ∧ l.length = (removeLink k l).length + 1 ∧ (∀ b, countKind b (removeLink k l) + ck b t = countKind b l) ∧ (noDupLinkIds l → noDupLinkIds (removeLink k l)) := by
  induction l with
  | nil => simp [findLink] at h
  | cons a r ih => simp only [findLink] at h; simp only [removeLink]; split at h
                   · rename_i c; rw [if_pos c]; cases h; exact ⟨List.sublist_cons_self _ _, rfl, fun b => by simp only [countKind, ck]; omega, fun h => h.2⟩
                   · rename_i c; rw [if_neg c]; obtain ⟨p, q, r, u⟩ := ih h; exact ⟨p.cons_cons _, by simp [q], fun b => by have := r b; simp only [countKind]; omega, fun h => ⟨(hl _ _).2 fun x hx => (hl _ _).1 h.1 x (p.subset hx), u h.2⟩⟩
def I (c : Option Nat) (e n : Nat) (im : TrampImage) : Prop := im.imgId < n ∧ im.retireEpoch ≤ e ∧ (im.phase = .active ↔ c = some im.imgId) ∧ (im.phase = .freed → im.activeReaders = 0 ∧ im.retireEpoch < e ∧ c ≠ some im.imgId)
theorem rt (c : Option Nat) (e n : Nat) (l : List TrampImage) (h : ∀ im ∈ l, I c e n im) : ∀ im ∈ retireCurImg c e l, im.imgId < n ∧ im.retireEpoch ≤ e ∧ im.phase ≠ .active ∧ (im.phase = .freed → im.activeReaders = 0 ∧ im.retireEpoch < e) := by
  intro im hm; cases c with
  | none => have := h im hm; refine ⟨this.1, this.2.1, fun g => ?_, fun g => ⟨(this.2.2.2 g).1, (this.2.2.2 g).2.1⟩⟩; have := this.2.2.1.1 g; cases this
  | some k => simp only [retireCurImg] at hm; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hm; have := h y y1; subst y2; split
              · exact ⟨this.1, Nat.le_refl _, by simp, fun g => by cases g⟩
              · rename_i z; simp at z; exact ⟨this.1, this.2.1, fun g => by have := this.2.2.1.1 g; simp at this; exact z this.symm, fun g => ⟨(this.2.2.2 g).1, (this.2.2.2 g).2.1⟩⟩
theorem mpi (c : Option Nat) (e n : Nat) (l : List TrampImage) (h : ∀ im ∈ l, I c e n im) (f : TrampImage → TrampImage) (hf : ∀ im, I c e n im → I c e n (f im)) : ∀ im ∈ l.map f, I c e n im := by
  intro im hm; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hm; subst y2; exact hf y (h y y1)
theorem step_ok (s : TrampState) (op : TrampOp) (h : ValidTramp s) : ValidTramp (stepTramp s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; have B : ∀ im ∈ s.images, I s.curImgId s.rcuEpoch s.nextImgId im := b8; have R := rt _ _ _ _ B
  have nw : ∀ im ∈ ({ imgId := s.nextImgId, phase := .active, retireEpoch := 0, activeReaders := 0 } : TrampImage) :: retireCurImg s.curImgId s.rcuEpoch s.images, I (some s.nextImgId) s.rcuEpoch (s.nextImgId + 1) im := by
    intro im hm; rcases List.mem_cons.1 hm with g | g
    · subst g; exact ⟨Nat.lt_succ_self _, Nat.zero_le _, by simp, fun g => by cases g⟩
    · obtain ⟨r1, r2, r3, r4⟩ := R im g; have z : some s.nextImgId ≠ some im.imgId := by simp; omega
      exact ⟨by omega, r2, ⟨fun g => absurd g r3, fun g => absurd g z⟩, fun g => ⟨(r4 g).1, (r4 g).2, z⟩⟩
  cases op with
  | attach k t => simp only [stepTramp]; split
                  · exact hh
                  · rename_i c; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Bool.not_eq_true] at c
                    refine ⟨by simp only [List.length_cons]; omega, ⟨c.2, b2⟩, ?_, ?_, ?_, ?_, by simp only [List.length_cons]; omega, nw⟩
                    · simp only [countKind]; omega
                    · simp only [countKind]; omega
                    · simp only [countKind]; omega
                    · cases t <;> simp <;> omega
  | detach k => simp only [stepTramp]; split
                · exact hh
                · rename_i t e; obtain ⟨p, q, r, u⟩ := rl k _ t e; have r1 := r .fentry; have r2 := r .fexit; have r3 := r .fmodRet; simp only [ck] at r1 r2 r3
                  have z : (if t.kind == .fentry then 1 else 0) + (if t.kind == .fexit then 1 else 0) + (if t.kind == .fmodRet then 1 else 0) = 1 := by cases t.kind <;> rfl
                  by_cases c : (removeLink k s.links).isEmpty = true
                  · simp only [c, if_true]; refine ⟨by dsimp only; omega, u b2, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun im hm => ?_⟩
                    obtain ⟨r1, r2, r3, r4⟩ := R im hm; exact ⟨r1, r2, ⟨fun g => absurd g r3, fun g => by cases g⟩, fun g => ⟨(r4 g).1, (r4 g).2, by simp⟩⟩
                  · simp only [c, if_false]; exact ⟨by dsimp only; omega, u b2, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, nw⟩
  | readerEnter k => refine ⟨b1, b2, b3, b4, b5, b6, b7, mpi _ _ _ _ B _ (fun im h => ?_)⟩; split
                     · rename_i c; simp at c; exact ⟨h.1, h.2.1, h.2.2.1, fun g => by dsimp only at g; rw [c.2] at g; cases g⟩
                     · exact h
  | readerExit k => refine ⟨b1, b2, b3, b4, b5, b6, b7, mpi _ _ _ _ B _ (fun im h => ?_)⟩; split
                    · exact ⟨h.1, h.2.1, h.2.2.1, fun g => ⟨by have := (h.2.2.2 g).1; dsimp only; omega, (h.2.2.2 g).2⟩⟩
                    · exact h
  | rcuGracePeriod => exact ⟨b1, b2, b3, b4, b5, b6, b7, fun im hm => by have h := B im hm; exact ⟨h.1, Nat.le_succ_of_le h.2.1, h.2.2.1, fun g => ⟨(h.2.2.2 g).1, Nat.lt_succ_of_lt (h.2.2.2 g).2.1, (h.2.2.2 g).2.2⟩⟩⟩
  | freeImage k => refine ⟨b1, b2, b3, b4, b5, b6, b7, mpi _ _ _ _ B _ (fun im h => ?_)⟩; split
                   · rename_i c; simp at c; have z : s.curImgId ≠ some im.imgId := fun g => by have := h.2.2.1.2 g; rw [c.1.1.2] at this; cases this
                     exact ⟨h.1, h.2.1, ⟨fun g => (by cases g), fun g => absurd g z⟩, fun _ => ⟨c.2, c.1.2, z⟩⟩
                   · exact h

--nohint hl
--nohint rl
--nohint rt
--nohint mpi
--nohint step_ok
theorem fim (k : Nat) (g : TrampImage → TrampImage) (hg : ∀ x, (g x).imgId = x.imgId) (l : List TrampImage) : findImg k (l.map g) = (findImg k l).map g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, findImg, hg, ih]; split <;> rfl
--nohint fim


theorem run_ok (ops : List TrampOp) : ∀ s, ValidTramp s → ValidTramp (runTramp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTramp (initTramp ) := by
  first | (simp [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm]; done) | grind [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm] | (simp [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm]; omega)
theorem reach_ok  (ops : List TrampOp) : ValidTramp (runTramp (initTramp ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTramp (initTramp ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm]; done) | grind [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm] | (simp [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm]; omega))
  · (simp_all [BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, initTramp, stepTramp, runTramp, ValidTramp, wTrampOps, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm]; done)
  · rename_i s k m h h1 h2
    simp only [stepTramp]; rw [fim _ _ (fun x => by split <;> rfl), h1]; simp only [Option.map_some]; congr 1; rw [if_neg]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; rintro ⟨⟨⟨_, a⟩, b⟩, c⟩; rcases h2 with g | g | g
    · rw [a] at g; cases g
    · omega
    · omega
  · (with_reducible apply run_ok; first | (simp [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm]; done) | grind [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm] | (simp [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm]; omega))
  · (with_reducible apply run_ok; first | (simp [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm]; done) | grind [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm] | (simp [ValidTramp, initTramp, BPF_MAX_TRAMP_LINKS, hasLinkId, findLink, removeLink, countKind, noDupLinkIds, findImg, retireCurImg, findLink_mem, findLink_none, findLink_isNone, removeLink_len, findImg_mem, findImg_none, findImg_isNone, removeLink_mem, hasLinkId_ex_linkId, hasLinkId_gx, findLink_gs, findLink_gn, removeLink_gm, removeLink_gk, removeLink_findLink_gl, findImg_gs, findImg_gn, hasLinkId_app_or, countKind_app_add, noDupLinkIds_ap_id, noDupLinkIds_removeLink_id, countKind_findLink_fle, countKind_removeLink_frm]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
