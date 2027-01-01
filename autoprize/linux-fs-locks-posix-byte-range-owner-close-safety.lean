/-
  AutoPrize (autoprize.org), problem linux-fs-locks-posix-byte-range-owner-close-safety
  Accepted 2026-12-31, proof id 59738, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findLock_mem (k : Nat) (l : List PosixLock) (e : PosixLock) (h : findLock k l = some e) : e ∈ l ∧ e.lockId = k := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_none (k : Nat) (l : List PosixLock) (h : findLock k l = none) : ∀ e ∈ l, e.lockId ≠ k := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_isNone (k : Nat) (l : List PosixLock) (h : (findLock k l).isSome = false) : findLock k l = none := by
  induction l <;> first | grind [findLock, Option.isSome] | grind (splits := 20) [findLock, Option.isSome, Option.isSome]
theorem findLock_uniq (l : List PosixLock) (e : PosixLock) (hn : NoDupLockIds l) (h : e ∈ l) : findLock e.lockId l = some e := by
  induction l <;> first | grind [findLock, NoDupLockIds] | grind (splits := 20) [findLock, NoDupLockIds, Option.isSome]
theorem removeLock_len (k : Nat) (l : List PosixLock) (e : PosixLock) (h : findLock k l = some e) : (removeLock k l).length + 1 = l.length := by
  induction l <;> first | grind [findLock, removeLock] | grind (splits := 20) [findLock, removeLock, Option.isSome]
theorem removeLock_mem (k : Nat) (l : List PosixLock) (x : PosixLock) (h : x ∈ removeLock k l) : x ∈ l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem NoDupLockIds_removeLock (k : Nat) (l : List PosixLock) (h : NoDupLockIds l) : NoDupLockIds (removeLock k l) := by
  induction l <;> first | grind [removeLock, NoDupLockIds, removeLock_mem] | grind (splits := 20) [removeLock, NoDupLockIds, removeLock_mem, Option.isSome]
theorem removeLock_ne (k : Nat) (l : List PosixLock) (x : PosixLock) (hn : NoDupLockIds l) (h : x ∈ removeLock k l) : x.lockId ≠ k := by
  induction l <;> first | grind [removeLock, NoDupLockIds, removeLock_mem] | grind (splits := 20) [removeLock, NoDupLockIds, removeLock_mem, Option.isSome]
theorem removeOwnerLocks_mem (k : Nat) (l : List PosixLock) (x : PosixLock) (h : x ∈ removeOwnerLocks k l) : x ∈ l := by
  induction l <;> first | grind [removeOwnerLocks] | grind (splits := 20) [removeOwnerLocks, Option.isSome]
theorem NoDupLockIds_removeOwnerLocks (k : Nat) (l : List PosixLock) (h : NoDupLockIds l) : NoDupLockIds (removeOwnerLocks k l) := by
  induction l <;> first | grind [removeOwnerLocks, NoDupLockIds, removeOwnerLocks_mem] | grind (splits := 20) [removeOwnerLocks, NoDupLockIds, removeOwnerLocks_mem, Option.isSome]
theorem NoDupLockIds_append (l : List PosixLock) (a : PosixLock) (h : NoDupLockIds l) (h2 : ∀ x ∈ l, x.lockId ≠ a.lockId) : NoDupLockIds (l ++ [a]) := by
  induction l <;> first | grind [NoDupLockIds] | grind (splits := 20) [NoDupLockIds, Option.isSome]
theorem NoDupLockIds_cat_lockId (l m : List PosixLock) : NoDupLockIds (l ++ m) ↔ NoDupLockIds l ∧ NoDupLockIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.lockId ≠ y.lockId := by
  induction l <;> first | grind [NoDupLockIds] | grind (splits := 20) [NoDupLockIds, Option.isSome]
theorem compatibleWithAll_ga (lk : PosixLock) (l : List PosixLock) : compatibleWithAll lk l = true ↔ ∀ x ∈ l, (locksCompatibleBool lk x) := by
  induction l <;> first | grind [compatibleWithAll] | grind (splits := 20) [compatibleWithAll, Option.isSome]
theorem findLock_gs (lid : Nat) (l : List PosixLock) (x : PosixLock) (h : findLock lid l = some x) : x ∈ l ∧ (x.lockId == lid) := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_gn (lid : Nat) (l : List PosixLock) (h : findLock lid l = none) : ∀ x ∈ l, ¬(x.lockId == lid) := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem removeLock_gm (lid : Nat) (l : List PosixLock) (x : PosixLock) (h : x ∈ removeLock lid l) : x ∈ l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem removeLock_gk (lid : Nat) (l : List PosixLock) (x : PosixLock) (h : x ∈ l) (hc : ¬(x.lockId == lid)) : x ∈ removeLock lid l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem removeLock_findLock_gl (lid : Nat) (l : List PosixLock) (h : (findLock lid l).isSome = true) : (removeLock lid l).length + 1 = l.length := by
  induction l <;> first | grind [removeLock, findLock, Option.isSome] | grind (splits := 20) [removeLock, findLock, Option.isSome, Option.isSome]
theorem removeOwnerLocks_gm (ow : Nat) (l : List PosixLock) (x : PosixLock) (h : x ∈ removeOwnerLocks ow l) : x ∈ l := by
  induction l <;> first | grind [removeOwnerLocks] | grind (splits := 20) [removeOwnerLocks, Option.isSome]
theorem removeOwnerLocks_gi (ow : Nat) (l : List PosixLock) (x : PosixLock) : x ∈ removeOwnerLocks ow l ↔ x ∈ l ∧ ¬(x.owner == ow) := by
  induction l <;> first | grind [removeOwnerLocks] | grind (splits := 20) [removeOwnerLocks, Option.isSome]
theorem compatibleWithAll_app_and (lk : PosixLock) (l m : List PosixLock) : compatibleWithAll lk (l ++ m) = (compatibleWithAll lk l && compatibleWithAll lk m) := by
  induction l <;> first | grind [compatibleWithAll] | grind (splits := 20) [compatibleWithAll, Option.isSome]
theorem removeLock_idn (k : Nat) (l : List PosixLock) (h : ∀ e ∈ l, e.lockId ≠ k) : removeLock k l = l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem removeLock_findLock_l (k : Nat) (l : List PosixLock) (e : PosixLock) (h : NoDupLockIds l) (h2 : findLock k l = some e) : (removeLock k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupLockIds, removeLock, findLock, removeLock_idn] | grind (splits := 20) [NoDupLockIds, removeLock, findLock, removeLock_idn, Option.isSome]
theorem countLockMode_findLock_ge (m : LockMode) (k : Nat) (l : List PosixLock) (e : PosixLock) (h : findLock k l = some e) : ((if e.mode == m then 1 else 0)) ≤ countLockMode m l := by
  induction l <;> first | grind [findLock, countLockMode] | grind (splits := 20) [findLock, countLockMode, Option.isSome]
theorem NoDupLockIds_n_hh (l : List PosixLock) : (NoDupLockIds l) ↔ (l.map (·.lockId)).Nodup := by
  induction l with
  | nil => simp [NoDupLockIds]
  | cons a0 t ih => simp only [NoDupLockIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupLockIds_ap_id (a : PosixLock) (l : List PosixLock) (h : NoDupLockIds l) (h2 : ∀ x ∈ l, x.lockId ≠ a.lockId) : NoDupLockIds (l ++ [a]) := by
  rw [NoDupLockIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeLock_lockId_s_hh (lid : Nat) (l : List PosixLock) : ((removeLock lid l).map (·.lockId)).Sublist (l.map (·.lockId)) := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih =>
    simp only [removeLock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLockIds_removeLock_id (lid : Nat) (l : List PosixLock) (h : NoDupLockIds l) : NoDupLockIds (removeLock lid l) := by
  rw [NoDupLockIds_n_hh] at h ⊢; exact h.sublist (removeLock_lockId_s_hh lid l)
theorem removeOwnerLocks_lockId_s_hh (ow : Nat) (l : List PosixLock) : ((removeOwnerLocks ow l).map (·.lockId)).Sublist (l.map (·.lockId)) := by
  induction l with
  | nil => simp [removeOwnerLocks]
  | cons a0 t ih =>
    simp only [removeOwnerLocks, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLockIds_removeOwnerLocks_id (ow : Nat) (l : List PosixLock) (h : NoDupLockIds l) : NoDupLockIds (removeOwnerLocks ow l) := by
  rw [NoDupLockIds_n_hh] at h ⊢; exact h.sublist (removeOwnerLocks_lockId_s_hh ow l)
theorem countLockMode_findLock_fle (m : LockMode) (k0 : Nat) (l0 : List PosixLock) (e0 : PosixLock) (h : findLock k0 l0 = some e0) : (if e0.mode == m then 1 else 0) ≤ countLockMode m l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; split at h
    · cases h; simp only [countLockMode]; omega
    · have := ih h; simp only [countLockMode]; omega
theorem countLockMode_removeLock_frm (m : LockMode) (k0 : Nat) (l0 : List PosixLock) (e0 : PosixLock) (h : findLock k0 l0 = some e0) : countLockMode m (removeLock k0 l0) + (if e0.mode == m then 1 else 0) = countLockMode m l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; simp only [removeLock]; split at h
    · rename_i c; cases h; simp only [c, if_true, countLockMode]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countLockMode]; omega
theorem countOwnerMode_findLock_fle (ow : Nat) (m : LockMode) (k0 : Nat) (l0 : List PosixLock) (e0 : PosixLock) (h : findLock k0 l0 = some e0) : (if e0.owner == ow && e0.mode == m then 1 else 0) ≤ countOwnerMode ow m l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; split at h
    · cases h; simp only [countOwnerMode]; omega
    · have := ih h; simp only [countOwnerMode]; omega
theorem countOwnerMode_removeLock_frm (ow : Nat) (m : LockMode) (k0 : Nat) (l0 : List PosixLock) (e0 : PosixLock) (h : findLock k0 l0 = some e0) : countOwnerMode ow m (removeLock k0 l0) + (if e0.owner == ow && e0.mode == m then 1 else 0) = countOwnerMode ow m l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; simp only [removeLock]; split at h
    · rename_i c; cases h; simp only [c, if_true, countOwnerMode]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countOwnerMode]; omega
theorem r1 (k : Nat) (l : List PosixLock) : ∀ x ∈ removeLock k l, x ∈ l := by
  induction l with
  | nil => simp [removeLock]
  | cons a t ih => intro x hx; simp only [removeLock] at hx; split at hx <;> grind
theorem r2 (k : Nat) (l : List PosixLock) : ∀ x ∈ removeOwnerLocks k l, x ∈ l := by
  induction l with
  | nil => simp [removeOwnerLocks]
  | cons a t ih => intro x hx; simp only [removeOwnerLocks] at hx; split at hx <;> grind
theorem p1 (k : Nat) (l : List PosixLock) (h : PairwiseCompatibleLocks l) : PairwiseCompatibleLocks (removeLock k l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    simp only [removeLock]; split
    · exact h.2
    · exact ⟨fun x hx => h.1 x (r1 _ _ x hx), ih h.2⟩
theorem p2 (k : Nat) (l : List PosixLock) (h : PairwiseCompatibleLocks l) : PairwiseCompatibleLocks (removeOwnerLocks k l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    simp only [removeOwnerLocks]; split
    · exact ih h.2
    · exact ⟨fun x hx => h.1 x (r2 _ _ x hx), ih h.2⟩
theorem cc (k : Nat) (m : LockMode) (l : List PosixLock) : countLockMode m (removeOwnerLocks k l) + countOwnerMode k m l = countLockMode m l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [removeOwnerLocks]; split
    · rename_i c; simp only [countOwnerMode, countLockMode, c, Bool.true_and]; omega
    · rename_i c; simp only [countOwnerMode, countLockMode, c, Bool.false_and, Bool.false_eq_true, if_false]; omega
theorem ln (l : List PosixLock) : countLockMode .rdLck l + countLockMode .wrLck l = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countLockMode, List.length_cons]; cases a.mode <;> simp <;> omega

theorem lg (k : Nat) (l : List PosixLock) (e : PosixLock) (h : findLock k l = some e) : (removeLock k l).length + 1 = l.length := by
  induction l with
  | nil => simp [findLock] at h
  | cons a t ih =>
    simp only [findLock] at h; simp only [removeLock]; split at h
    · rename_i c; simp only [c, if_true, List.length_cons]
    · rename_i c; simp only [c, Bool.false_eq_true, if_false, List.length_cons, ih h]
theorem lw (m : LockMode) (h : ¬ (m == .rdLck) = true) (h2 : ¬ (m == .wrLck) = true) : False := by
  cases m <;> simp at h h2
theorem lx (e : PosixLock) : e.mode = .rdLck ∨ e.mode = .wrLck := by cases e.mode <;> simp
theorem lo (k : Nat) (l : List PosixLock) : (removeOwnerLocks k l).length + countOwnerMode k .rdLck l + countOwnerMode k .wrLck l = l.length := by
  have a := cc k .rdLck l; have b := cc k .wrLck l; have c := ln l; have d := ln (removeOwnerLocks k l); omega
theorem lp (k : Nat) (s : PosixLockState) (hv : ValidPosixLocks s) : s.rdCount - countOwnerMode k .rdLck s.locks + (s.wrCount - countOwnerMode k .wrLck s.locks) = (removeOwnerLocks k s.locks).length ∧ s.closeReleaseCount + s.unlockCount + (removeOwnerLocks k s.locks).length + countOwnerMode k .rdLck s.locks + countOwnerMode k .wrLck s.locks = s.grantCount := by
  have a := cc k .rdLck s.locks; have b := cc k .wrLck s.locks; have c := lo k s.locks
  have d := hv.2.2.2.1; have e := hv.2.2.2.2.1; have g := hv.2.2.2.2.2.1; have i := hv.2.2.2.2.2.2; omega
--nohint lw

theorem step_ok (s : PosixLockState) (op : PosixLockOp) (h : ValidPosixLocks s) : ValidPosixLocks (stepPosixLocks s op) := by
  have hv0 := h
  simp only [ValidPosixLocks] at h
  cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPosixLocks]); (repeat' apply And.intro) <;> first | omega | grind [ValidPosixLocks, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp] | grind (splits := 20) [ValidPosixLocks, Option.isSome, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp, cases LockMode] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPosixLocks, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp, cases LockMode]) | ((skip) <;> grind [ValidPosixLocks, Option.isSome, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp, cases LockMode]) | (simp_all [Option.isSome]; grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]) | grind (splits := 25) (ematch := 10) [ValidPosixLocks, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp, cases LockMode]))
theorem run_ok (ops : List PosixLockOp) : ∀ s, ValidPosixLocks s → ValidPosixLocks (runPosixLocks s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPosixLocks (initPosixLocks ) := by
  first | (simp [ValidPosixLocks, initPosixLocks, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]; done) | grind [ValidPosixLocks, initPosixLocks, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp] | (simp [ValidPosixLocks, initPosixLocks, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]; omega)
theorem reach_ok  (ops : List PosixLockOp) : ValidPosixLocks (runPosixLocks (initPosixLocks ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPosixLocks (initPosixLocks ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPosixLocks, initPosixLocks, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]; done) | grind [ValidPosixLocks, initPosixLocks, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp] | (simp [ValidPosixLocks, initPosixLocks, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]; omega))
  · rfl
  · rfl
  · grind [ValidPosixLocks, stepPosixLocks, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]
  · grind [ValidPosixLocks, stepPosixLocks, locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]
  · (simp_all [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, initPosixLocks, stepPosixLocks, runPosixLocks, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, ValidPosixLocks, posixLockWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]; done)
  · (simp_all [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, initPosixLocks, stepPosixLocks, runPosixLocks, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, ValidPosixLocks, posixLockWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]; done)
  · (simp_all [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, initPosixLocks, stepPosixLocks, runPosixLocks, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, ValidPosixLocks, posixLockWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | rfl | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | rfl | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | rfl | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | rfl | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | rfl | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixLocks]) <;> (repeat' split) <;> first | rfl | grind [locksCompatibleBool, compatibleWithAll, findLock, removeLock, removeOwnerLocks, countLockMode, countOwnerMode, LocksCompatible, PairwiseCompatibleLocks, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, removeOwnerLocks_mem, NoDupLockIds_removeOwnerLocks, NoDupLockIds_append, NoDupLockIds_cat_lockId, compatibleWithAll_ga, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeOwnerLocks_gm, removeOwnerLocks_gi, compatibleWithAll_app_and, removeLock_idn, removeLock_findLock_l, countLockMode_findLock_ge, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, NoDupLockIds_removeOwnerLocks_id, countLockMode_findLock_fle, countLockMode_removeLock_frm, countOwnerMode_findLock_fle, countOwnerMode_removeLock_frm, r1, r2, p1, p2, cc, ln, lg, lx, lo, lp]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
