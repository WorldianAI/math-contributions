/-
  AutoPrize (autoprize.org), problem linux-fs-locks-posix-byterange-excl-safety
  Accepted 2026-12-31, proof id 60139, first solver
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
theorem findLock_uniq (l : List PosixLock) (e : PosixLock) (hn : NoDupLocks l) (h : e ∈ l) : findLock e.lockId l = some e := by
  induction l <;> first | grind [findLock, NoDupLocks] | grind (splits := 20) [findLock, NoDupLocks, Option.isSome]
theorem removeLock_len (k : Nat) (l : List PosixLock) (e : PosixLock) (h : findLock k l = some e) : (removeLock k l).length + 1 = l.length := by
  induction l <;> first | grind [findLock, removeLock] | grind (splits := 20) [findLock, removeLock, Option.isSome]
theorem removeLock_mem (k : Nat) (l : List PosixLock) (x : PosixLock) (h : x ∈ removeLock k l) : x ∈ l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem NoDupLocks_removeLock (k : Nat) (l : List PosixLock) (h : NoDupLocks l) : NoDupLocks (removeLock k l) := by
  induction l <;> first | grind [removeLock, NoDupLocks, removeLock_mem] | grind (splits := 20) [removeLock, NoDupLocks, removeLock_mem, Option.isSome]
theorem removeLock_ne (k : Nat) (l : List PosixLock) (x : PosixLock) (hn : NoDupLocks l) (h : x ∈ removeLock k l) : x.lockId ≠ k := by
  induction l <;> first | grind [removeLock, NoDupLocks, removeLock_mem] | grind (splits := 20) [removeLock, NoDupLocks, removeLock_mem, Option.isSome]
theorem NoDupLocks_append (l : List PosixLock) (a : PosixLock) (h : NoDupLocks l) (h2 : ∀ x ∈ l, x.lockId ≠ a.lockId) : NoDupLocks (l ++ [a]) := by
  induction l <;> first | grind [NoDupLocks] | grind (splits := 20) [NoDupLocks, Option.isSome]
theorem NoDupLocks_cat_lockId (l m : List PosixLock) : NoDupLocks (l ++ m) ↔ NoDupLocks l ∧ NoDupLocks m ∧ ∀ x ∈ l, ∀ y ∈ m, x.lockId ≠ y.lockId := by
  induction l <;> first | grind [NoDupLocks] | grind (splits := 20) [NoDupLocks, Option.isSome]
theorem hasConflict_gx (cand : PosixLock) (l : List PosixLock) : hasConflict cand l = true ↔ ∃ x ∈ l, (locksConflict cand x) := by
  induction l <;> first | grind [hasConflict] | grind (splits := 20) [hasConflict, Option.isSome]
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
theorem hasConflict_app_or (cand : PosixLock) (l m : List PosixLock) : hasConflict cand (l ++ m) = (hasConflict cand l || hasConflict cand m) := by
  induction l <;> first | grind [hasConflict] | grind (splits := 20) [hasConflict, Option.isSome]
theorem countLocks_app_add (pred : PosixLock → Bool) (l m : List PosixLock) : countLocks pred (l ++ m) = countLocks pred l + countLocks pred m := by
  induction l <;> first | grind [countLocks] | grind (splits := 20) [countLocks, Option.isSome]
theorem removeLock_idn (k : Nat) (l : List PosixLock) (h : ∀ e ∈ l, e.lockId ≠ k) : removeLock k l = l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem removeLock_findLock_l (k : Nat) (l : List PosixLock) (e : PosixLock) (h : NoDupLocks l) (h2 : findLock k l = some e) : (removeLock k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupLocks, removeLock, findLock, removeLock_idn] | grind (splits := 20) [NoDupLocks, removeLock, findLock, removeLock_idn, Option.isSome]
theorem NoDupLocks_n_hh (l : List PosixLock) : (NoDupLocks l) ↔ (l.map (·.lockId)).Nodup := by
  induction l with
  | nil => simp [NoDupLocks]
  | cons a0 t ih => simp only [NoDupLocks, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupLocks_ap_id (a : PosixLock) (l : List PosixLock) (h : NoDupLocks l) (h2 : ∀ x ∈ l, x.lockId ≠ a.lockId) : NoDupLocks (l ++ [a]) := by
  rw [NoDupLocks_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeLock_lockId_s_hh (lid : Nat) (l : List PosixLock) : ((removeLock lid l).map (·.lockId)).Sublist (l.map (·.lockId)) := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih =>
    simp only [removeLock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLocks_removeLock_id (lid : Nat) (l : List PosixLock) (h : NoDupLocks l) : NoDupLocks (removeLock lid l) := by
  rw [NoDupLocks_n_hh] at h ⊢; exact h.sublist (removeLock_lockId_s_hh lid l)
theorem countLocks_findLock_fle (pred : PosixLock → Bool) (k0 : Nat) (l0 : List PosixLock) (e0 : PosixLock) (h : findLock k0 l0 = some e0) : (if pred e0 then 1 else 0) ≤ countLocks pred l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; split at h
    · cases h; simp only [countLocks]; omega
    · have := ih h; simp only [countLocks]; omega
theorem countLocks_removeLock_frm (pred : PosixLock → Bool) (k0 : Nat) (l0 : List PosixLock) (e0 : PosixLock) (h : findLock k0 l0 = some e0) : countLocks pred (removeLock k0 l0) + (if pred e0 then 1 else 0) = countLocks pred l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; simp only [removeLock]; split at h
    · rename_i c; cases h; simp only [c, if_true, countLocks]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countLocks]; omega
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
theorem NoDupLocks_PosixLock_lockId_uq_hh (l : List PosixLock) (hn : NoDupLocks l) (x y : PosixLock) (hx : x ∈ l) (hy : y ∈ l) (e : x.lockId = y.lockId) : x = y := by
  rw [NoDupLocks_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findLock_pk_hh (lid0 : Nat) (l : List PosixLock) (e : PosixLock) (h : findLock lid0 l = some e) : e ∈ l ∧ (e.lockId == lid0) := by
  induction l generalizing e with
  | nil => simp [findLock] at h
  | cons a0 t ih => first | grind [findLock] | (simp only [findLock] at h; (repeat' split at h) <;> grind)
grind_pattern findLock_pk_hh => findLock lid0 l, some e
theorem findLock_pk (lid0 : Nat) (l : List PosixLock) (e : PosixLock) (h : findLock lid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findLock] at h
  | cons a0 t ih => first | grind [findLock] | (simp only [findLock] at h; (repeat' split at h) <;> grind)
theorem countLocks_ml_hh (pred0 : PosixLock → Bool) (l : List PosixLock) (e : PosixLock) (h : e ∈ l) : countLocks pred0 [e] ≤ countLocks pred0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countLocks]; omega
                    · have := ih g; simp only [countLocks] at *; omega
grind_pattern countLocks_ml_hh => countLocks pred0 l, e ∈ l
theorem removeLock_rz_hh (lid0 : Nat) (l : List PosixLock) (h : ∀ y ∈ l, y.lockId ≠ lid0) : removeLock lid0 l = l := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeLock, *]
theorem removeLock_rk_hh (lid0 : Nat) (l : List PosixLock) (hn : (l.map (·.lockId)).Nodup) (x : PosixLock) : x ∈ removeLock lid0 l ↔ x ∈ l ∧ x.lockId ≠ lid0 := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeLock_rz_hh lid0 t; have hm : ∀ y ∈ t, y.lockId ≠ a0.lockId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.lockId = lid0
    · have w := hz (by rw [← c]; exact hm); simp [removeLock, c, w]; grind
    · simp [removeLock, c, i]; grind
theorem countLocks_removeLock_rm_hh (pred0 : PosixLock → Bool) (lid0 : Nat) (l : List PosixLock) (e : PosixLock) (hn : (l.map (·.lockId)).Nodup) (hm : e ∈ l) (hk : e.lockId = lid0) : countLocks pred0 (removeLock lid0 l) + countLocks pred0 [e] = countLocks pred0 l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeLock_rz_hh lid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeLock, countLocks, w, hk]; try omega
    · have := i g; have c : ¬ (a0.lockId = lid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeLock, countLocks, c] at *; omega
theorem List_length_removeLock_rm_hh  (lid0 : Nat) (l : List PosixLock) (e : PosixLock) (hn : (l.map (·.lockId)).Nodup) (hm : e ∈ l) (hk : e.lockId = lid0) : List.length  (removeLock lid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeLock_rz_hh lid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeLock, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.lockId = lid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeLock, List.length_cons, c] at *; omega
theorem removeLock_NoDupLocks_ri (lid0 : Nat) (l : List PosixLock) (hn : NoDupLocks l) (x : PosixLock) (h : x ∈ removeLock lid0 l) : x ∈ l ∧ x.lockId ≠ lid0 := by
  rw [NoDupLocks_n_hh] at hn; exact (removeLock_rk_hh _ l hn x).1 h
theorem countLocks_removeLock_NoDupLocks_rp_hh (pred0 : PosixLock → Bool) (lid0 : Nat) (l : List PosixLock) (e : PosixLock) (hn : NoDupLocks l) (hm : e ∈ l) (hk : e.lockId = lid0) : countLocks pred0 (removeLock lid0 l) + countLocks pred0 [e] = countLocks pred0 l := by
  rw [NoDupLocks_n_hh] at hn; exact countLocks_removeLock_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countLocks_removeLock_NoDupLocks_rp_hh => countLocks pred0 (removeLock lid0 l), e ∈ l
theorem List_length_removeLock_NoDupLocks_rp_hh  (lid0 : Nat) (l : List PosixLock) (e : PosixLock) (hn : NoDupLocks l) (hm : e ∈ l) (hk : e.lockId = lid0) : List.length  (removeLock lid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupLocks_n_hh] at hn; exact List_length_removeLock_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeLock_NoDupLocks_rp_hh => List.length  (removeLock lid0 l), e ∈ l
theorem countLocks_removeLock_lx_hh (pred1 : PosixLock → Bool) (lid0 : Nat) (l : List PosixLock) : countLocks pred1 (removeLock lid0 l) ≤ countLocks pred1 l := by
  induction l with
  | nil => simp [removeLock, countLocks]
  | cons a0 t ih => simp only [removeLock, countLocks]; (repeat' split) <;> simp_all [countLocks] <;> omega
grind_pattern countLocks_removeLock_lx_hh => countLocks pred1 (removeLock lid0 l)
theorem NoDupLocks_pw_hh (l : List PosixLock) : NoDupLocks l ↔ l.Pairwise (fun uu vv => uu.lockId ≠ vv.lockId) := by
  induction l with
  | nil => simp [NoDupLocks]
  | cons a t ih => first | (simp only [NoDupLocks, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupLocks]
    | cons c u =>
      simp only [NoDupLocks] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupLocks_sl_hh (l m : List PosixLock) (h : m.Sublist l) (h2 : NoDupLocks l) : NoDupLocks m := by
  rw [NoDupLocks_pw_hh] at *; exact h2.sublist h
theorem NoDupLocks_tail_sq (l : List PosixLock) (h : NoDupLocks l) : NoDupLocks l.tail := NoDupLocks_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupLocks_dropLast_sq (l : List PosixLock) (h : NoDupLocks l) : NoDupLocks l.dropLast := NoDupLocks_sl_hh _ _ (List.dropLast_sublist _) h
theorem NoPairwiseConflict_pw_hh (l : List PosixLock) : NoPairwiseConflict l ↔ l.Pairwise (fun uu vv => locksConflict uu vv = false) := by
  induction l with
  | nil => simp [NoPairwiseConflict]
  | cons a t ih => first | (simp only [NoPairwiseConflict, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoPairwiseConflict]
    | cons c u =>
      simp only [NoPairwiseConflict] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoPairwiseConflict_sl_hh (l m : List PosixLock) (h : m.Sublist l) (h2 : NoPairwiseConflict l) : NoPairwiseConflict m := by
  rw [NoPairwiseConflict_pw_hh] at *; exact h2.sublist h
theorem NoPairwiseConflict_tail_sq (l : List PosixLock) (h : NoPairwiseConflict l) : NoPairwiseConflict l.tail := NoPairwiseConflict_sl_hh _ _ (List.tail_sublist _) h
theorem NoPairwiseConflict_dropLast_sq (l : List PosixLock) (h : NoPairwiseConflict l) : NoPairwiseConflict l.dropLast := NoPairwiseConflict_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeLock_sb_hh (lid0 : Nat) (l : List PosixLock) : (removeLock lid0 l).Sublist l := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih => simp only [removeLock]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupLocks_removeLock_sq (lid0 : Nat) (l : List PosixLock) (h : NoDupLocks l) : NoDupLocks (removeLock lid0 l) := NoDupLocks_sl_hh _ _ (removeLock_sb_hh lid0 l) h
theorem NoPairwiseConflict_removeLock_sq (lid0 : Nat) (l : List PosixLock) (h : NoPairwiseConflict l) : NoPairwiseConflict (removeLock lid0 l) := NoPairwiseConflict_sl_hh _ _ (removeLock_sb_hh lid0 l) h
--auto
theorem nd (l : List PosixLock) : NoDupLocks l ↔ l.Pairwise (fun a b => a.lockId ≠ b.lockId) := by
  induction l with
  | nil => simp [NoDupLocks]
  | cons a t ih => simp only [NoDupLocks, List.pairwise_cons, ih]
theorem np (l : List PosixLock) : NoPairwiseConflict l ↔ l.Pairwise (fun a b => locksConflict a b = false) := by
  induction l with
  | nil => simp [NoPairwiseConflict]
  | cons a t ih => simp only [NoPairwiseConflict, List.pairwise_cons, ih]
theorem rs (k : Nat) (l : List PosixLock) : (removeLock k l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeLock]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons_cons a
theorem cf (o : Nat) (p : PosixLock → Bool) (l : List PosixLock) : countLocks (fun x => x.ownerId == o && p x) l + countLocks p (l.filter (fun x => x.ownerId != o)) = countLocks p l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases c : a.ownerId == o
    · have d : (a.ownerId != o) = true := by simp [bne, c]
      rw [List.filter_cons_of_pos (by exact d)]; simp only [countLocks, c, Bool.false_and]; simp; omega
    · have d : ¬(a.ownerId != o) = true := by simp [bne, c]
      rw [List.filter_cons_of_neg (by exact d)]; simp only [countLocks, c, Bool.true_and]; omega
theorem cl (l : List PosixLock) : countLocks (fun x => !x.isWrite) l + countLocks (fun x => x.isWrite) l = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => cases c : a.isWrite <;> simp [countLocks, c] <;> omega
--nohint nd
--nohint np
--nohint rs
--nohint cf
--nohint cl

set_option maxHeartbeats 0 in
theorem step_ok (s : PosixLockState) (op : PosixLockOp) (h : ValidPosixLocks s) : ValidPosixLocks (stepPosix s op) := by
  simp only [ValidPosixLocks] at h
  cases op <;> (try simp only [stepPosix]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPosixLocks]); (repeat' apply And.intro)))
  · grind [hasConflict, hasConflict_app_or]
  · grind [hasConflict, NoDupLocks, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_app_or, NoDupLocks_ap_id, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq]
  · grind [rangesOverlap, locksConflict, hasConflict, hasConflict_gx, hasConflict_app_or]
  · grind [hasConflict, NoPairwiseConflict, hasConflict_app_or, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq]
  · grind [hasConflict, hasConflict_app_or]
  · grind [hasConflict, countLocks, hasConflict_app_or, countLocks_app_add]
  · grind [hasConflict, countLocks, hasConflict_app_or, countLocks_app_add]
  · grind [hasConflict, hasConflict_app_or]
  · grind [hasConflict, hasConflict_app_or]
  · grind [hasConflict, NoDupLocks, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_app_or, NoDupLocks_ap_id, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq]
  · grind [rangesOverlap, locksConflict, hasConflict, hasConflict_gx, hasConflict_app_or]
  · grind [hasConflict, NoPairwiseConflict, hasConflict_app_or, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq]
  · grind [hasConflict, hasConflict_app_or]
  · grind [hasConflict, countLocks, hasConflict_app_or, countLocks_app_add]
  · grind [hasConflict, countLocks, hasConflict_app_or, countLocks_app_add]
  · grind [hasConflict, hasConflict_app_or]
  · grind [findLock, removeLock, NoDupLocks, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoDupLocks_removeLock_sq]
  · have q := h.2.1; rw [np] at q ⊢; exact q.sublist (rs _ _)
  · grind [findLock, removeLock, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeLock_idn, findLock_pk]
  · grind [findLock, removeLock, countLocks, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, countLocks_app_add, removeLock_idn, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk]
  · grind [findLock, removeLock, countLocks, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, countLocks_app_add, removeLock_idn, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk]
  · grind [findLock, removeLock, countLocks, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeLock_idn, findLock_pk]
  · grind [findLock, removeLock, NoDupLocks, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoDupLocks_removeLock_sq]
  · have q := h.2.1; rw [np] at q ⊢; exact q.sublist (rs _ _)
  · grind [findLock, removeLock, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeLock_idn, findLock_pk]
  · grind [findLock, removeLock, countLocks, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, countLocks_app_add, removeLock_idn, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk]
  · grind [findLock, removeLock, countLocks, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, countLocks_app_add, removeLock_idn, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk]
  · grind [findLock, removeLock, countLocks, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeLock_idn, findLock_pk]
  · have q := h.1; rw [nd] at q ⊢; exact q.sublist List.filter_sublist
  · have q := h.2.1; rw [np] at q ⊢; exact q.sublist List.filter_sublist
  · grind []
  · rename_i o; have q := cf o (fun l => !l.isWrite) s.locks; have r := h.2.2.2.1; omega
  · rename_i o; have q := cf o (fun l => l.isWrite) s.locks; have r := h.2.2.2.2.1; omega
  · rename_i o; have q := cf o (fun l => l.isWrite) s.locks; have r := h.2.2.2.2.1; have q2 := cf o (fun l => !l.isWrite) s.locks; have r2 := h.2.2.2.1
    rw [← cl]; omega
theorem run_ok (ops : List PosixLockOp) : ∀ s, ValidPosixLocks s → ValidPosixLocks (runPosix s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPosixLocks (initPosixLocks ) := by
  first | (simp [ValidPosixLocks, initPosixLocks, rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]; done) | grind [ValidPosixLocks, initPosixLocks, rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq] | (simp [ValidPosixLocks, initPosixLocks, rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]; omega)
theorem reach_ok  (ops : List PosixLockOp) : ValidPosixLocks (runPosix (initPosixLocks ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPosix (initPosixLocks ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPosixLocks, initPosixLocks, rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]; done) | grind [ValidPosixLocks, initPosixLocks, rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq] | (simp [ValidPosixLocks, initPosixLocks, rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]; omega))
  · grind [ValidPosixLocks, stepPosix, rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]
  · grind [ValidPosixLocks, stepPosix, rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]
  · grind [ValidPosixLocks, stepPosix, rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]
  · grind [ValidPosixLocks, stepPosix, rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]
  · (simp_all [rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, initPosixLocks, stepPosix, runPosix, NoDupLocks, NoPairwiseConflict, ValidPosixLocks, posixLockWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosix]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosix]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosix]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosix]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosix]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosix]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosix]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosix]) <;> (repeat' split) <;> first | rfl | grind [rangesOverlap, locksConflict, hasConflict, findLock, removeLock, countLocks, NoDupLocks, NoPairwiseConflict, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLocks_removeLock, removeLock_ne, NoDupLocks_append, NoDupLocks_cat_lockId, hasConflict_gx, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, hasConflict_app_or, countLocks_app_add, removeLock_idn, removeLock_findLock_l, NoDupLocks_ap_id, NoDupLocks_removeLock_id, countLocks_findLock_fle, countLocks_removeLock_frm, findLock_pk, removeLock_NoDupLocks_ri, NoDupLocks_tail_sq, NoDupLocks_dropLast_sq, NoPairwiseConflict_tail_sq, NoPairwiseConflict_dropLast_sq, NoDupLocks_removeLock_sq, NoPairwiseConflict_removeLock_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
