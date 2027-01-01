/-
  AutoPrize (autoprize.org), problem linux-security-ipe-policy-active-version-fsm
  Accepted 2026-12-31, proof id 59802, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPol_mem (k : Nat) (l : List IpePolicy) (e : IpePolicy) (h : findPol k l = some e) : e ∈ l ∧ e.polId = k := by
  induction l <;> first | grind [findPol] | grind (splits := 20) [findPol, Option.isSome]
theorem findPol_none (k : Nat) (l : List IpePolicy) (h : findPol k l = none) : ∀ e ∈ l, e.polId ≠ k := by
  induction l <;> first | grind [findPol] | grind (splits := 20) [findPol, Option.isSome]
theorem findPol_isNone (k : Nat) (l : List IpePolicy) (h : (findPol k l).isSome = false) : findPol k l = none := by
  induction l <;> first | grind [findPol, Option.isSome] | grind (splits := 20) [findPol, Option.isSome, Option.isSome]
theorem AllVerifiedPos_findPol (k : Nat) (l : List IpePolicy) (e : IpePolicy) (hl : AllVerifiedPos l) (h : findPol k l = some e) : 0 < e.polId ∧ 0 < e.version ∧ e.verified = true := by
  induction l <;> first | grind [findPol, AllVerifiedPos] | grind (splits := 20) [findPol, AllVerifiedPos, Option.isSome]
theorem removePol_len (k : Nat) (l : List IpePolicy) (e : IpePolicy) (h : findPol k l = some e) : (removePol k l).length + 1 = l.length := by
  induction l <;> first | grind [findPol, removePol] | grind (splits := 20) [findPol, removePol, Option.isSome]
theorem removePol_mem (k : Nat) (l : List IpePolicy) (x : IpePolicy) (h : x ∈ removePol k l) : x ∈ l := by
  induction l <;> first | grind [removePol] | grind (splits := 20) [removePol, Option.isSome]
theorem AllVerifiedPos_removePol (k : Nat) (l : List IpePolicy) (h : AllVerifiedPos l) : AllVerifiedPos (removePol k l) := by
  induction l <;> first | grind [removePol, AllVerifiedPos] | grind (splits := 20) [removePol, AllVerifiedPos, Option.isSome]
theorem AllVerifiedPos_mem (l : List IpePolicy) (e : IpePolicy) (h : AllVerifiedPos l) (hm : e ∈ l) : 0 < e.polId ∧ 0 < e.version ∧ e.verified = true := by
  induction l <;> first | grind [AllVerifiedPos] | grind (splits := 20) [AllVerifiedPos, Option.isSome]
theorem AllVerifiedPos_append (l m : List IpePolicy) : AllVerifiedPos (l ++ m) ↔ AllVerifiedPos l ∧ AllVerifiedPos m := by
  induction l <;> first | grind [AllVerifiedPos] | grind (splits := 20) [AllVerifiedPos, Option.isSome]
theorem updatePolVer_len_le (pid newVer : Nat) (l : List IpePolicy) : (updatePolVer pid newVer l).length ≤ l.length := by
  induction l <;> first | grind [updatePolVer] | grind (splits := 20) [updatePolVer, Option.isSome]
theorem updatePolVer_len_eq (pid newVer : Nat) (l : List IpePolicy) : (updatePolVer pid newVer l).length = l.length := by
  induction l <;> first | grind [updatePolVer] | grind (splits := 20) [updatePolVer, Option.isSome]
theorem AllVerifiedPos_cat (l m : List IpePolicy) : AllVerifiedPos (l ++ m) ↔ AllVerifiedPos l ∧ AllVerifiedPos m := by
  induction l <;> first | grind [AllVerifiedPos] | grind (splits := 20) [AllVerifiedPos, Option.isSome]
theorem findPol_gs (pid : Nat) (l : List IpePolicy) (x : IpePolicy) (h : findPol pid l = some x) : x ∈ l ∧ (x.polId == pid) := by
  induction l <;> first | grind [findPol] | grind (splits := 20) [findPol, Option.isSome]
theorem findPol_gn (pid : Nat) (l : List IpePolicy) (h : findPol pid l = none) : ∀ x ∈ l, ¬(x.polId == pid) := by
  induction l <;> first | grind [findPol] | grind (splits := 20) [findPol, Option.isSome]
theorem removePol_gm (pid : Nat) (l : List IpePolicy) (x : IpePolicy) (h : x ∈ removePol pid l) : x ∈ l := by
  induction l <;> first | grind [removePol] | grind (splits := 20) [removePol, Option.isSome]
theorem removePol_gk (pid : Nat) (l : List IpePolicy) (x : IpePolicy) (h : x ∈ l) (hc : ¬(x.polId == pid)) : x ∈ removePol pid l := by
  induction l <;> first | grind [removePol] | grind (splits := 20) [removePol, Option.isSome]
theorem removePol_findPol_gl (pid : Nat) (l : List IpePolicy) (h : (findPol pid l).isSome = true) : (removePol pid l).length + 1 = l.length := by
  induction l <;> first | grind [removePol, findPol, Option.isSome] | grind (splits := 20) [removePol, findPol, Option.isSome, Option.isSome]
theorem AllVerifiedPos_gp  (l : List IpePolicy) (x : IpePolicy) (h : AllVerifiedPos l) (hm : x ∈ l) : (0 < x.polId ∧ 0 < x.version ∧ x.verified = true) := by
  induction l <;> first | grind [AllVerifiedPos] | grind (splits := 20) [AllVerifiedPos, Option.isSome]
theorem findPol_m_hh (k : Nat) (l : List IpePolicy) : findPol k l = none ↔ ∀ e ∈ l, e.polId ≠ k := by
  induction l with
  | nil => simp [findPol]
  | cons a0 t ih => simp only [findPol]; first | grind | (split <;> grind)
theorem UniquePolIds_n_hh (l : List IpePolicy) : (UniquePolIds l) ↔ (l.map (·.polId)).Nodup := by
  induction l with
  | nil => simp [UniquePolIds]
  | cons a0 t ih => simp only [UniquePolIds, List.map_cons, List.nodup_cons, List.mem_map, ih, findPol_m_hh]; first | done | grind
theorem UniquePolIds_ap_id (a : IpePolicy) (l : List IpePolicy) (h : UniquePolIds l) (h2 : ∀ x ∈ l, x.polId ≠ a.polId) : UniquePolIds (l ++ [a]) := by
  rw [UniquePolIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removePol_polId_s_hh (pid : Nat) (l : List IpePolicy) : ((removePol pid l).map (·.polId)).Sublist (l.map (·.polId)) := by
  induction l with
  | nil => simp [removePol]
  | cons a0 t ih =>
    simp only [removePol, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniquePolIds_removePol_id (pid : Nat) (l : List IpePolicy) (h : UniquePolIds l) : UniquePolIds (removePol pid l) := by
  rw [UniquePolIds_n_hh] at h ⊢; exact h.sublist (removePol_polId_s_hh pid l)
theorem updatePolVer_polId_s_hh (pid newVer : Nat) (l : List IpePolicy) : ((updatePolVer pid newVer l).map (·.polId)).Sublist (l.map (·.polId)) := by
  induction l with
  | nil => simp [updatePolVer]
  | cons a0 t ih =>
    simp only [updatePolVer, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniquePolIds_updatePolVer_id (pid newVer : Nat) (l : List IpePolicy) (h : UniquePolIds l) : UniquePolIds (updatePolVer pid newVer l) := by
  rw [UniquePolIds_n_hh] at h ⊢; exact h.sublist (updatePolVer_polId_s_hh pid newVer l)
--w131
theorem fn (k : Nat) (l : List IpePolicy) : findPol k l = none ↔ ∀ p ∈ l, p.polId ≠ k := by
  induction l with
  | nil => simp [findPol]
  | cons a t ih => simp only [findPol, List.forall_mem_cons]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, c]
theorem aw (l : List IpePolicy) : AllVerifiedPos l ↔ ∀ p ∈ l, 0 < p.polId ∧ 0 < p.version ∧ p.verified = true := by
  induction l with
  | nil => simp [AllVerifiedPos]
  | cons a t ih => simp only [AllVerifiedPos, ih, List.forall_mem_cons, and_assoc]
theorem up (k v : Nat) (l : List IpePolicy) (hv : 0 < v) : (updatePolVer k v l).length = l.length ∧ (∀ j, findPol j (updatePolVer k v l) = none ↔ findPol j l = none) ∧ (UniquePolIds l → UniquePolIds (updatePolVer k v l)) ∧ (AllVerifiedPos l → AllVerifiedPos (updatePolVer k v l)) := by
  induction l with
  | nil => simp [updatePolVer]
  | cons a t ih => obtain ⟨p, q, r, u⟩ := ih; simp only [updatePolVer]; split
                   · exact ⟨rfl, fun j => by simp only [findPol]; split <;> simp, fun h => h, fun h => ⟨h.1, hv, h.2.2⟩⟩
                   · exact ⟨by simp [p], fun j => by simp only [findPol]; split <;> simp [q], fun h => ⟨(q _).2 h.1, r h.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, u h.2.2.2⟩⟩
theorem rm (k : Nat) (l : List IpePolicy) (h : UniquePolIds l) : (∀ p ∈ removePol k l, p ∈ l) ∧ UniquePolIds (removePol k l) ∧ (findPol k l ≠ none → l.length = (removePol k l).length + 1) ∧ ∀ j, j ≠ k → findPol j l ≠ none → findPol j (removePol k l) ≠ none := by
  induction l with
  | nil => simp [removePol, UniquePolIds, findPol]
  | cons a t ih => obtain ⟨p, q, r, u⟩ := ih h.2; simp only [removePol]; split
                   · rename_i c; refine ⟨fun x hx => by simp [hx], h.2, fun _ => rfl, fun j hj e => ?_⟩
                     simp at c; simp only [findPol] at e; rw [if_neg (by simp; omega)] at e; exact e
                   · rename_i c; refine ⟨fun x hx => ?_, ⟨(fn _ _).2 fun x hx => (fn _ _).1 h.1 x (p x hx), q⟩, fun e => ?_, fun j hj e => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · simp [p x g]
                     · simp only [findPol, if_neg c] at e; simp [r e]
                     · simp only [findPol] at e ⊢; split
                       · simp
                       · rename_i d; rw [if_neg d] at e; exact u j hj e
theorem v1 (s : IpeState) (k v : Nat) (b : Bool) (h : ValidIpe s) (e : (decide (0 < k) && decide (0 < v) && b && findPol k s.policies == none && decide (s.policies.length < s.maxPolicies)) = true) : ValidIpe { s with policies := { polId := k, version := v, verified := true } :: s.policies, policiesLoaded := s.policiesLoaded + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; simp at e
  refine ⟨b1, by simp only [List.length_cons]; omega, ⟨e.1.2, b3⟩, ⟨e.1.1.1.1, e.1.1.1.2, rfl, b4⟩, ?_, b6, by simp only [List.length_cons]; omega⟩
  dsimp only; cases w : s.activePolId with
  | none => trivial
  | some j => rw [w] at b5; show findPol j _ ≠ none; simp only [findPol]; split
              · simp
              · exact b5
theorem v2 (s : IpeState) (k v : Nat) (p : IpePolicy) (b : Bool) (h : ValidIpe s) (e : (b && decide (p.version < v)) = true) : ValidIpe { s with policies := updatePolVer k v s.policies, policyUpdates := s.policyUpdates + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; simp at e; have q := up k v s.policies (by omega)
  exact ⟨b1, by dsimp only; rw [q.1]; exact b2, q.2.2.1 b3, q.2.2.2 b4, (by dsimp only; cases w : s.activePolId with | none => trivial | some j => (rw [w] at b5; exact fun z => b5 ((q.2.1 j).1 z))), b6, by dsimp only; rw [q.1]; exact b7⟩
theorem v3 (s : IpeState) (k : Nat) (h : ValidIpe s) (e : (findPol k s.policies != none && s.activePolId != some k) = true) : ValidIpe { s with policies := removePol k s.policies, policiesDeleted := s.policiesDeleted + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; simp at e; obtain ⟨p, q, r, u⟩ := rm k _ b3; have z := r e.1
  exact ⟨b1, by dsimp only; omega, q, (aw _).2 fun x hx => (aw _).1 b4 x (p x hx), (by dsimp only; cases w : s.activePolId with | none => trivial | some j => (rw [w] at b5; exact u j (fun y => e.2 (y ▸ w)) b5)), b6, by dsimp only; omega⟩
theorem v4 (s : IpeState) (k : Nat) (h : ValidIpe s) (e : (findPol k s.policies != none && s.activePolId != some k) = true) : ValidIpe { s with activePolId := some k, activations := s.activations + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; simp at e; exact ⟨b1, b2, b3, b4, e.1, fun _ => by simp, b7⟩
--stepalt have q := v1 s _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v3 s _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v4 s _ hv0 (by assumption); first | exact q.1 | exact q.2

--nohint fn
--nohint aw
--nohint up
--nohint rm
--nohint v1
--nohint v2
--nohint v3
--nohint v4
--genstep
theorem step_ok (s : IpeState) (op : IpeOp) (h : ValidIpe s) : ValidIpe (stepIpe s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ hv0 (by assumption)) | (exact v2 s _ _ _ _ hv0 (by assumption)) | (exact v3 s _ hv0 (by assumption)) | (exact v4 s _ hv0 (by assumption)) | (simp only [ValidIpe] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos] | simp_all [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos] | skip)
--endgenstep


theorem run_ok (ops : List IpeOp) : ∀ s, ValidIpe s → ValidIpe (runIpe s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mp : Nat) : ValidIpe (initIpe mp) := by
  first | (simp [ValidIpe, initIpe, findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]; done) | grind [ValidIpe, initIpe, findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id] | (simp [ValidIpe, initIpe, findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]; omega)
theorem reach_ok (mp : Nat) (ops : List IpeOp) : ValidIpe (runIpe (initIpe mp) ops) := run_ok ops _ (init_ok mp)
grind_pattern reach_ok => runIpe (initIpe mp) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIpe, initIpe, findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]; done) | grind [ValidIpe, initIpe, findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id] | (simp [ValidIpe, initIpe, findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]))
  · (simp_all [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, initIpe, stepIpe, runIpe, ValidIpe, ipeWitnessTrace, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]; done)
  · (simp_all [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, initIpe, stepIpe, runIpe, ValidIpe, ipeWitnessTrace, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]; done)
  · grind [ValidIpe, stepIpe, findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]
  · grind [ValidIpe, stepIpe, findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]
  · (simp_all [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, initIpe, stepIpe, runIpe, ValidIpe, ipeWitnessTrace, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]; done)
  · (simp_all [findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, initIpe, stepIpe, runIpe, ValidIpe, ipeWitnessTrace, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]; done)
  · grind [ValidIpe, stepIpe, findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]
  · grind [ValidIpe, stepIpe, findPol, removePol, updatePolVer, UniquePolIds, AllVerifiedPos, findPol_mem, findPol_none, findPol_isNone, AllVerifiedPos_findPol, removePol_len, removePol_mem, AllVerifiedPos_removePol, AllVerifiedPos_mem, AllVerifiedPos_append, updatePolVer_len_le, updatePolVer_len_eq, AllVerifiedPos_cat, findPol_gs, findPol_gn, removePol_gm, removePol_gk, removePol_findPol_gl, AllVerifiedPos_gp, UniquePolIds_ap_id, UniquePolIds_removePol_id, UniquePolIds_updatePolVer_id]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
