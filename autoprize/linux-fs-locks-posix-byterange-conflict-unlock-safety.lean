/-
  AutoPrize (autoprize.org), problem linux-fs-locks-posix-byterange-conflict-unlock-safety
  Accepted 2026-12-31, proof id 59853, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findLock_mem (k : Nat) (l : List FileLock) (e : FileLock) (h : findLock k l = some e) : e ∈ l ∧ e.lid = k := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_none (k : Nat) (l : List FileLock) (h : findLock k l = none) : ∀ e ∈ l, e.lid ≠ k := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_isNone (k : Nat) (l : List FileLock) (h : (findLock k l).isSome = false) : findLock k l = none := by
  induction l <;> first | grind [findLock, Option.isSome] | grind (splits := 20) [findLock, Option.isSome, Option.isSome]
theorem findLock_uniq (l : List FileLock) (e : FileLock) (hn : NoDupLids l) (h : e ∈ l) : findLock e.lid l = some e := by
  induction l <;> first | grind [findLock, NoDupLids] | grind (splits := 20) [findLock, NoDupLids, Option.isSome]
theorem updLock_mem (k : Nat) (fn : FileLock → FileLock) (l : List FileLock) (x : FileLock) (h : x ∈ updLock k fn l) : x ∈ l ∨ ∃ e, findLock k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findLock, updLock] | grind (splits := 20) [findLock, updLock, Option.isSome]
theorem updLock_same (k : Nat) (fn : FileLock → FileLock) (l : List FileLock) (hf : ∀ e, (fn e).lid = e.lid) : findLock k (updLock k fn l) = (findLock k l).map fn := by
  induction l <;> first | grind [findLock, updLock] | grind (splits := 20) [findLock, updLock, Option.isSome]
theorem updLock_other (k j : Nat) (fn : FileLock → FileLock) (l : List FileLock) (hf : ∀ e, (fn e).lid = e.lid) (h : j ≠ k) : findLock j (updLock k fn l) = findLock j l := by
  induction l <;> first | grind [findLock, updLock] | grind (splits := 20) [findLock, updLock, Option.isSome]
theorem updLock_memk (k : Nat) (fn : FileLock → FileLock) (l : List FileLock) (x : FileLock) (hf : ∀ e, (fn e).lid = e.lid) (hn : NoDupLids l) (h : x ∈ updLock k fn l) : (x ∈ l ∧ x.lid ≠ k) ∨ ∃ e, findLock k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findLock, updLock, NoDupLids, updLock_mem, findLock_mem] | grind (splits := 20) [findLock, updLock, NoDupLids, updLock_mem, findLock_mem, Option.isSome]
theorem countRd_updLock (k : Nat) (fn : FileLock → FileLock) (l : List FileLock) (e : FileLock) (h : findLock k l = some e) : countRd (updLock k fn l) + ((if e.kind == .rdlck then 1 else 0)) = countRd l + ((if (fn e).kind == .rdlck then 1 else 0)) := by
  induction l <;> first | grind [findLock, updLock, countRd] | grind (splits := 20) [findLock, updLock, countRd, Option.isSome]
theorem countWr_updLock (k : Nat) (fn : FileLock → FileLock) (l : List FileLock) (e : FileLock) (h : findLock k l = some e) : countWr (updLock k fn l) + ((if e.kind == .wrlck then 1 else 0)) = countWr l + ((if (fn e).kind == .wrlck then 1 else 0)) := by
  induction l <;> first | grind [findLock, updLock, countWr] | grind (splits := 20) [findLock, updLock, countWr, Option.isSome]
theorem countRd_findLock_le (k : Nat) (l : List FileLock) (e : FileLock) (h : findLock k l = some e) : ((if e.kind == .rdlck then 1 else 0)) ≤ countRd l := by
  induction l <;> first | grind [findLock, countRd] | grind (splits := 20) [findLock, countRd, Option.isSome]
theorem countWr_findLock_le (k : Nat) (l : List FileLock) (e : FileLock) (h : findLock k l = some e) : ((if e.kind == .wrlck then 1 else 0)) ≤ countWr l := by
  induction l <;> first | grind [findLock, countWr] | grind (splits := 20) [findLock, countWr, Option.isSome]
theorem countRd_rmLock (k : Nat) (l : List FileLock) (e : FileLock) (h : findLock k l = some e) : countRd (rmLock k l) + ((if e.kind == .rdlck then 1 else 0)) = countRd l := by
  induction l <;> first | grind [findLock, rmLock, countRd] | grind (splits := 20) [findLock, rmLock, countRd, Option.isSome]
theorem countWr_rmLock (k : Nat) (l : List FileLock) (e : FileLock) (h : findLock k l = some e) : countWr (rmLock k l) + ((if e.kind == .wrlck then 1 else 0)) = countWr l := by
  induction l <;> first | grind [findLock, rmLock, countWr] | grind (splits := 20) [findLock, rmLock, countWr, Option.isSome]
theorem rmLock_len (k : Nat) (l : List FileLock) (e : FileLock) (h : findLock k l = some e) : (rmLock k l).length + 1 = l.length := by
  induction l <;> first | grind [findLock, rmLock] | grind (splits := 20) [findLock, rmLock, Option.isSome]
theorem updLock_length (k : Nat) (fn : FileLock → FileLock) (l : List FileLock) : (updLock k fn l).length = l.length := by
  induction l <;> first | grind [updLock] | grind (splits := 20) [updLock, Option.isSome]
theorem NoDupLids_updLock (k : Nat) (fn : FileLock → FileLock) (l : List FileLock) (hf : ∀ e, (fn e).lid = e.lid) (h : NoDupLids l) : NoDupLids (updLock k fn l) := by
  induction l <;> first | grind [updLock, NoDupLids, findLock_mem, updLock_mem] | grind (splits := 20) [updLock, NoDupLids, findLock_mem, updLock_mem, Option.isSome]
theorem rmLock_mem (k : Nat) (l : List FileLock) (x : FileLock) (h : x ∈ rmLock k l) : x ∈ l := by
  induction l <;> first | grind [rmLock] | grind (splits := 20) [rmLock, Option.isSome]
theorem NoDupLids_rmLock (k : Nat) (l : List FileLock) (h : NoDupLids l) : NoDupLids (rmLock k l) := by
  induction l <;> first | grind [rmLock, NoDupLids, rmLock_mem] | grind (splits := 20) [rmLock, NoDupLids, rmLock_mem, Option.isSome]
theorem rmLock_ne (k : Nat) (l : List FileLock) (x : FileLock) (hn : NoDupLids l) (h : x ∈ rmLock k l) : x.lid ≠ k := by
  induction l <;> first | grind [rmLock, NoDupLids, rmLock_mem] | grind (splits := 20) [rmLock, NoDupLids, rmLock_mem, Option.isSome]
theorem rmOwnerLocks_mem (k : Nat) (l : List FileLock) (x : FileLock) (h : x ∈ rmOwnerLocks k l) : x ∈ l := by
  induction l <;> first | grind [rmOwnerLocks] | grind (splits := 20) [rmOwnerLocks, Option.isSome]
theorem NoDupLids_rmOwnerLocks (k : Nat) (l : List FileLock) (h : NoDupLids l) : NoDupLids (rmOwnerLocks k l) := by
  induction l <;> first | grind [rmOwnerLocks, NoDupLids, rmOwnerLocks_mem] | grind (splits := 20) [rmOwnerLocks, NoDupLids, rmOwnerLocks_mem, Option.isSome]
theorem countRd_append (l m : List FileLock) : countRd (l ++ m) = countRd l + countRd m := by
  induction l <;> first | grind [countRd] | grind (splits := 20) [countRd, Option.isSome]
theorem countWr_append (l m : List FileLock) : countWr (l ++ m) = countWr l + countWr m := by
  induction l <;> first | grind [countWr] | grind (splits := 20) [countWr, Option.isSome]
theorem NoDupLids_append (l : List FileLock) (a : FileLock) (h : NoDupLids l) (h2 : ∀ x ∈ l, x.lid ≠ a.lid) : NoDupLids (l ++ [a]) := by
  induction l <;> first | grind [NoDupLids] | grind (splits := 20) [NoDupLids, Option.isSome]
theorem NoDupLids_cat_lid (l m : List FileLock) : NoDupLids (l ++ m) ↔ NoDupLids l ∧ NoDupLids m ∧ ∀ x ∈ l, ∀ y ∈ m, x.lid ≠ y.lid := by
  induction l <;> first | grind [NoDupLids] | grind (splits := 20) [NoDupLids, Option.isSome]
theorem findLock_gs (lid : Nat) (l : List FileLock) (x : FileLock) (h : findLock lid l = some x) : x ∈ l ∧ (x.lid == lid) := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_gn (lid : Nat) (l : List FileLock) (h : findLock lid l = none) : ∀ x ∈ l, ¬(x.lid == lid) := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem rmLock_gm (lid : Nat) (l : List FileLock) (x : FileLock) (h : x ∈ rmLock lid l) : x ∈ l := by
  induction l <;> first | grind [rmLock] | grind (splits := 20) [rmLock, Option.isSome]
theorem rmLock_gk (lid : Nat) (l : List FileLock) (x : FileLock) (h : x ∈ l) (hc : ¬(x.lid == lid)) : x ∈ rmLock lid l := by
  induction l <;> first | grind [rmLock] | grind (splits := 20) [rmLock, Option.isSome]
theorem rmLock_findLock_gl (lid : Nat) (l : List FileLock) (h : (findLock lid l).isSome = true) : (rmLock lid l).length + 1 = l.length := by
  induction l <;> first | grind [rmLock, findLock, Option.isSome] | grind (splits := 20) [rmLock, findLock, Option.isSome, Option.isSome]
theorem rmOwnerLocks_gm (owner : Nat) (l : List FileLock) (x : FileLock) (h : x ∈ rmOwnerLocks owner l) : x ∈ l := by
  induction l <;> first | grind [rmOwnerLocks] | grind (splits := 20) [rmOwnerLocks, Option.isSome]
theorem rmOwnerLocks_gi (owner : Nat) (l : List FileLock) (x : FileLock) : x ∈ rmOwnerLocks owner l ↔ x ∈ l ∧ ¬(x.owner == owner) := by
  induction l <;> first | grind [rmOwnerLocks] | grind (splits := 20) [rmOwnerLocks, Option.isSome]
theorem hasConflict_gx (cand : FileLock) (l : List FileLock) : hasConflict cand l = true ↔ ∃ x ∈ l, (locksConflict cand x) := by
  induction l <;> first | grind [hasConflict] | grind (splits := 20) [hasConflict, Option.isSome]
theorem hasOtherOverlap_gx (lid owner st en : Nat) (l : List FileLock) : hasOtherOverlap lid owner st en l = true ↔ ∃ x ∈ l, ((x.lid != lid && x.owner != owner && rangesOverlap st en x.startIdx x.endIdx)) := by
  induction l <;> first | grind [hasOtherOverlap] | grind (splits := 20) [hasOtherOverlap, Option.isSome]
theorem countRd_app_add  (l m : List FileLock) : countRd  (l ++ m) = countRd  l + countRd  m := by
  induction l <;> first | grind [countRd] | grind (splits := 20) [countRd, Option.isSome]
theorem countWr_app_add  (l m : List FileLock) : countWr  (l ++ m) = countWr  l + countWr  m := by
  induction l <;> first | grind [countWr] | grind (splits := 20) [countWr, Option.isSome]
theorem countOwnerLocks_app_add (owner : Nat) (l m : List FileLock) : countOwnerLocks owner (l ++ m) = countOwnerLocks owner l + countOwnerLocks owner m := by
  induction l <;> first | grind [countOwnerLocks] | grind (splits := 20) [countOwnerLocks, Option.isSome]
theorem hasConflict_app_or (cand : FileLock) (l m : List FileLock) : hasConflict cand (l ++ m) = (hasConflict cand l || hasConflict cand m) := by
  induction l <;> first | grind [hasConflict] | grind (splits := 20) [hasConflict, Option.isSome]
theorem hasOtherOverlap_app_or (lid owner st en : Nat) (l m : List FileLock) : hasOtherOverlap lid owner st en (l ++ m) = (hasOtherOverlap lid owner st en l || hasOtherOverlap lid owner st en m) := by
  induction l <;> first | grind [hasOtherOverlap] | grind (splits := 20) [hasOtherOverlap, Option.isSome]
theorem countOwnerLocks_updLock (owner : Nat) (k : Nat) (fn : FileLock → FileLock) (l : List FileLock) (e : FileLock) (h : findLock k l = some e) : countOwnerLocks owner (updLock k fn l) + ((if e.owner == owner then 1 else 0)) = countOwnerLocks owner l + ((if (fn e).owner == owner then 1 else 0)) := by
  induction l <;> first | grind [findLock, updLock, countOwnerLocks] | grind (splits := 20) [findLock, updLock, countOwnerLocks, Option.isSome]
theorem rmLock_idn (k : Nat) (l : List FileLock) (h : ∀ e ∈ l, e.lid ≠ k) : rmLock k l = l := by
  induction l <;> first | grind [rmLock] | grind (splits := 20) [rmLock, Option.isSome]
theorem rmLock_findLock_l (k : Nat) (l : List FileLock) (e : FileLock) (h : NoDupLids l) (h2 : findLock k l = some e) : (rmLock k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupLids, rmLock, findLock, rmLock_idn] | grind (splits := 20) [NoDupLids, rmLock, findLock, rmLock_idn, Option.isSome]
theorem countOwnerLocks_findLock_ge (owner : Nat) (k : Nat) (l : List FileLock) (e : FileLock) (h : findLock k l = some e) : ((if e.owner == owner then 1 else 0)) ≤ countOwnerLocks owner l := by
  induction l <;> first | grind [findLock, countOwnerLocks] | grind (splits := 20) [findLock, countOwnerLocks, Option.isSome]
theorem NoDupLids_n_hh (l : List FileLock) : (NoDupLids l) ↔ (l.map (·.lid)).Nodup := by
  induction l with
  | nil => simp [NoDupLids]
  | cons a0 t ih => simp only [NoDupLids, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupLids_ap_id (a : FileLock) (l : List FileLock) (h : NoDupLids l) (h2 : ∀ x ∈ l, x.lid ≠ a.lid) : NoDupLids (l ++ [a]) := by
  rw [NoDupLids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updLock_lid_s_hh (lid : Nat) (fn : FileLock → FileLock) (l : List FileLock) (hf_fn : ∀ x, (fn x).lid = x.lid) : ((updLock lid fn l).map (·.lid)).Sublist (l.map (·.lid)) := by
  induction l with
  | nil => simp [updLock]
  | cons a0 t ih =>
    simp only [updLock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLids_updLock_id (lid : Nat) (fn : FileLock → FileLock) (l : List FileLock) (hf_fn : ∀ x, (fn x).lid = x.lid) (h : NoDupLids l) : NoDupLids (updLock lid fn l) := by
  rw [NoDupLids_n_hh] at h ⊢; exact h.sublist (updLock_lid_s_hh lid fn l hf_fn)
theorem rmLock_lid_s_hh (lid : Nat) (l : List FileLock) : ((rmLock lid l).map (·.lid)).Sublist (l.map (·.lid)) := by
  induction l with
  | nil => simp [rmLock]
  | cons a0 t ih =>
    simp only [rmLock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLids_rmLock_id (lid : Nat) (l : List FileLock) (h : NoDupLids l) : NoDupLids (rmLock lid l) := by
  rw [NoDupLids_n_hh] at h ⊢; exact h.sublist (rmLock_lid_s_hh lid l)
theorem rmOwnerLocks_lid_s_hh (owner : Nat) (l : List FileLock) : ((rmOwnerLocks owner l).map (·.lid)).Sublist (l.map (·.lid)) := by
  induction l with
  | nil => simp [rmOwnerLocks]
  | cons a0 t ih =>
    simp only [rmOwnerLocks, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLids_rmOwnerLocks_id (owner : Nat) (l : List FileLock) (h : NoDupLids l) : NoDupLids (rmOwnerLocks owner l) := by
  rw [NoDupLids_n_hh] at h ⊢; exact h.sublist (rmOwnerLocks_lid_s_hh owner l)
theorem countRd_findLock_fle  (k0 : Nat) (l0 : List FileLock) (e0 : FileLock) (h : findLock k0 l0 = some e0) : (if e0.kind == .rdlck then 1 else 0) ≤ countRd l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; split at h
    · cases h; simp only [countRd]; omega
    · have := ih h; simp only [countRd]; omega
theorem countRd_rmLock_frm  (k0 : Nat) (l0 : List FileLock) (e0 : FileLock) (h : findLock k0 l0 = some e0) : countRd (rmLock k0 l0) + (if e0.kind == .rdlck then 1 else 0) = countRd l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; simp only [rmLock]; split at h
    · rename_i c; cases h; simp only [c, if_true, countRd]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countRd]; omega
theorem countWr_findLock_fle  (k0 : Nat) (l0 : List FileLock) (e0 : FileLock) (h : findLock k0 l0 = some e0) : (if e0.kind == .wrlck then 1 else 0) ≤ countWr l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; split at h
    · cases h; simp only [countWr]; omega
    · have := ih h; simp only [countWr]; omega
theorem countWr_rmLock_frm  (k0 : Nat) (l0 : List FileLock) (e0 : FileLock) (h : findLock k0 l0 = some e0) : countWr (rmLock k0 l0) + (if e0.kind == .wrlck then 1 else 0) = countWr l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; simp only [rmLock]; split at h
    · rename_i c; cases h; simp only [c, if_true, countWr]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countWr]; omega
theorem countOwnerLocks_findLock_fle (owner : Nat) (k0 : Nat) (l0 : List FileLock) (e0 : FileLock) (h : findLock k0 l0 = some e0) : (if e0.owner == owner then 1 else 0) ≤ countOwnerLocks owner l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; split at h
    · cases h; simp only [countOwnerLocks]; omega
    · have := ih h; simp only [countOwnerLocks]; omega
theorem countOwnerLocks_rmLock_frm (owner : Nat) (k0 : Nat) (l0 : List FileLock) (e0 : FileLock) (h : findLock k0 l0 = some e0) : countOwnerLocks owner (rmLock k0 l0) + (if e0.owner == owner then 1 else 0) = countOwnerLocks owner l0 := by
  induction l0 with
  | nil => simp [findLock] at h
  | cons a0 t0 ih =>
    simp only [findLock] at h; simp only [rmLock]; split at h
    · rename_i c; cases h; simp only [c, if_true, countOwnerLocks]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countOwnerLocks]; omega
--w145
theorem lc (a b : FileLock) : locksConflict a b = false ↔ (a.owner = b.owner ∨ ¬ (a.startIdx < b.endIdx ∧ b.startIdx < a.endIdx) ∨ (a.kind = .rdlck ∧ b.kind = .rdlck)) := by
  unfold locksConflict rangesOverlap; by_cases o : a.owner = b.owner
  · simp [o]
  · by_cases x : a.startIdx < b.endIdx <;> by_cases y : b.startIdx < a.endIdx <;> cases a.kind <;> cases b.kind <;> simp [o, x, y]
theorem ls (a b : FileLock) (h : locksConflict a b = false) : locksConflict b a = false := by
  rw [lc] at h ⊢; rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl (fun g => h ⟨g.2, g.1⟩))
  · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
theorem fl (k : Nat) (l : List FileLock) : ((findLock k l).isSome ≠ true → ∀ x ∈ l, k ≠ x.lid) ∧ ∀ t, findLock k l = some t → t ∈ l ∧ t.lid = k := by
  induction l with
  | nil => simp [findLock]
  | cons a t ih => simp only [findLock]; split
                   · rename_i c; simp at c; exact ⟨by simp, fun t e => by cases e; exact ⟨by simp, c⟩⟩
                   · rename_i c; simp at c; exact ⟨fun h x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact Ne.symm c) (ih.1 h x), fun t e => ⟨by simp [(ih.2 t e).1], (ih.2 t e).2⟩⟩
theorem hcf (c : FileLock) (l : List FileLock) (h : hasConflict c l ≠ true) : ∀ x ∈ l, locksConflict c x = false := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [hasConflict, ne_eq, Bool.or_eq_true, not_or] at h; intro x hx; rcases List.mem_cons.1 hx with g | g
                   · rw [g]; simpa using h.1
                   · exact ih h.2 x g
theorem oo (k o a b : Nat) (l : List FileLock) (h : hasOtherOverlap k o a b l ≠ true) : ∀ x ∈ l, x.lid = k ∨ o = x.owner ∨ ¬ (a < x.endIdx ∧ x.startIdx < b) := by
  induction l with
  | nil => simp
  | cons c t ih => simp only [hasOtherOverlap, ne_eq, Bool.or_eq_true, not_or] at h; intro x hx; rcases List.mem_cons.1 hx with g | g
                   · rw [g]; have := h.1; simp [rangesOverlap] at this; by_cases z : c.lid = k
                     · exact Or.inl z
                     · by_cases y : c.owner = o
                       · exact Or.inr (Or.inl y.symm)
                       · have := this z y; exact Or.inr (Or.inr (by omega))
                   · exact ih h.2 x g
theorem cn (l : List FileLock) : countRd l + countWr l = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countRd, countWr, List.length_cons]; cases a.kind <;> simp <;> omega
def rd (x : FileLock) : Nat := if x.kind == .rdlck then 1 else 0
theorem uu (k : Nat) (f : FileLock → FileLock) (hf : ∀ x, (f x).lid = x.lid) (l : List FileLock) (hn : NoDupLids l) (t : FileLock) (ht : t ∈ l) (hk : t.lid = k) : (updLock k f l).length = l.length ∧ countRd (updLock k f l) + rd t = countRd l + rd (f t) ∧ (∀ x ∈ updLock k f l, (x ∈ l ∧ x.lid ≠ k) ∨ x = f t) ∧ NoDupLids (updLock k f l) := by
  induction l with
  | nil => simp at ht
  | cons a r ih => simp only [updLock]; split
                   · rename_i c; simp at c; have e : t = a := by rcases List.mem_cons.1 ht with g | g
                                                                 · exact g
                                                                 · exact absurd (c.trans hk.symm) (hn.1 t g)
                     subst e; refine ⟨rfl, by simp only [countRd, rd]; omega, fun x hx => ?_, ⟨fun x hx => by rw [hf]; exact hn.1 x hx, hn.2⟩⟩
                     rcases List.mem_cons.1 hx with g | g
                     · simp [g]
                     · exact Or.inl ⟨by simp [g], fun z => hn.1 x g (hk.trans z.symm)⟩
                   · rename_i c; simp at c; obtain ⟨a1, a2, a3, a4⟩ := ih hn.2 ((List.mem_cons.1 ht).resolve_left (fun e => c (e ▸ hk))); refine ⟨by simp [a1], by simp only [countRd]; omega, fun x hx => ?_, ⟨fun x hx => ?_, a4⟩⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · rw [g]; exact Or.inl ⟨by simp, c⟩
                       · rcases a3 x g with q | q
                         · exact Or.inl ⟨by simp [q.1], q.2⟩
                         · exact Or.inr q
                     · rcases a3 x hx with q | q
                       · exact hn.1 x q.1
                       · rw [q, hf, hk]; exact c
theorem ro (o : Nat) (l : List FileLock) : (rmOwnerLocks o l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [rmOwnerLocks]; split
                   · exact ih.cons _
                   · exact ih.cons_cons _
theorem rl (k : Nat) (l : List FileLock) (t : FileLock) (h : findLock k l = some t) : (rmLock k l).Sublist l ∧ countRd (rmLock k l) + rd t = countRd l ∧ l.length = (rmLock k l).length + 1 := by
  induction l with
  | nil => simp [findLock] at h
  | cons a r ih => simp only [findLock] at h; simp only [rmLock]; split at h
                   · rename_i c; rw [if_pos c]; cases h; exact ⟨List.sublist_cons_self _ _, by simp only [countRd, rd]; omega, rfl⟩
                   · rename_i c; rw [if_neg c]; obtain ⟨p, q, r⟩ := ih h; exact ⟨p.cons_cons _, by simp only [countRd]; omega, by simp [r]⟩
theorem np (l : List FileLock) : NoDupLids l ↔ l.Pairwise (fun a b => a.lid ≠ b.lid) := by
  induction l with
  | nil => simp [NoDupLids]
  | cons a t ih => rw [List.pairwise_cons, ← ih]; exact Iff.rfl
theorem sbl (s : LocksState) (h : ValidLocks s) (l : List FileLock) (hl : l.Sublist s.locks) (a b c d e f g i : Nat) (h1 : a = countRd l) (h2 : b = countWr l) : ValidLocks ⟨l, a, b, c, d, e, f, g, i⟩ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h; exact ⟨(np _).2 (((np _).1 b1).sublist hl), h1, h2, by dsimp only; rw [h1, h2]; exact cn l, fun x hx => b5 x (hl.subset hx), fun x y hx hy => b6 x y (hl.subset hx) (hl.subset hy)⟩
theorem upl (s : LocksState) (h : ValidLocks s) (k : Nat) (n : LockKind) (t : FileLock) (e : findLock k s.locks = some t) (hc : ∀ x ∈ s.locks, x.lid ≠ k → locksConflict { t with kind := n } x = false) (a b c d g i j m : Nat) (h1 : a + rd t = s.rdCount + (if n == .rdlck then 1 else 0)) (h2 : a + b = s.rdCount + s.wrCount) : ValidLocks ⟨updLock k (fun x => { x with kind := n }) s.locks, a, b, c, d, g, i, j, m⟩ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h; have w := (fl _ _).2 _ e; obtain ⟨a1, a2, a3, a4⟩ := uu k (fun x => { x with kind := n }) (fun _ => rfl) _ b1 t w.1 w.2
  have z := cn (updLock k (fun x => { x with kind := n }) s.locks); have y : rd { t with kind := n } = (if n == .rdlck then 1 else 0) := rfl; rw [y] at a2
  have A : a = countRd (updLock k (fun x => { x with kind := n }) s.locks) := by omega
  refine ⟨a4, A, by dsimp only; omega, by dsimp only; omega, fun x hx => ?_, fun x y hx hy => ?_⟩
  · rcases a3 x hx with q | q
    · exact b5 x q.1
    · rw [q]; exact b5 t w.1
  · rcases a3 x hx with q | q <;> rcases a3 y hy with r | r
    · exact b6 x y q.1 r.1
    · rw [r]; exact ls _ _ (hc x q.1 q.2)
    · rw [q]; exact hc y r.1 r.2
    · rw [q, r, lc]; exact Or.inl rfl
theorem step_ok (s : LocksState) (op : LocksOp) (h : ValidLocks s) : ValidLocks (stepLocks s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h
  cases op with
  | acquireLock k o a b n => simp only [stepLocks]; split
                             · exact hh
                             · rename_i c; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at c; split
                               · exact hh
                               · rename_i d; have q := hcf _ _ d
                                 refine ⟨⟨(fl _ _).1 c.2, b1⟩, ?_, ?_, ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
                                 · cases n <;> simp [countRd, b2]; omega
                                 · cases n <;> simp [countWr, b3]; omega
                                 · cases n <;> simp <;> omega
                                 · rcases List.mem_cons.1 hx with g | g
                                   · rw [g]; dsimp only; omega
                                   · exact b5 x g
                                 · rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with r | r
                                   · rw [g, r, lc]; exact Or.inl rfl
                                   · rw [g]; exact q y r
                                   · rw [r]; exact ls _ _ (q x g)
                                   · exact b6 x y g r
  | upgradeLock k => simp only [stepLocks]; split
                     · exact hh
                     · rename_i t e; split
                       · exact hh
                       · rename_i c; simp at c; split
                         · exact hh
                         · rename_i d; have q := oo _ _ _ _ _ d; have w := (fl _ _).2 _ e; have p := rl k _ t e; simp [rd, c] at p
                           refine upl s hh k .wrlck t e (fun x hx hk => ?_) _ _ _ _ _ _ _ _ (by simp [rd, c]; omega) (by omega)
                           rw [lc]; rcases q x hx with g | g | g
                           · exact absurd g hk
                           · exact Or.inl g
                           · exact Or.inr (Or.inl g)
  | downgradeLock k => simp only [stepLocks]; split
                       · exact hh
                       · rename_i t e; split
                         · exact hh
                         · rename_i c; simp at c; have w := (fl _ _).2 _ e; have p := rl k _ t e; have p2 := cn (rmLock k s.locks); simp [rd, c] at p
                           refine upl s hh k .rdlck t e (fun x hx hk => ?_) _ _ _ _ _ _ _ _ (by simp [rd, c]) (by omega)
                           have := b6 t x w.1 hx; rw [lc] at this ⊢; rcases this with g | g | g
                           · exact Or.inl g
                           · exact Or.inr (Or.inl g)
                           · rw [c] at g; cases g.1
  | releaseLock k => simp only [stepLocks]; split
                     · exact hh
                     · rename_i t e; have p := rl k _ t e; have p2 := cn (rmLock k s.locks); have p3 := cn s.locks
                       refine sbl s hh _ p.1 _ _ _ _ _ _ _ _ ?_ ?_ <;> cases z : t.kind <;> simp [rd, z] at p ⊢ <;> omega
  | closeOwner o => exact sbl s hh _ (ro o _) _ _ _ _ _ _ _ _ rfl rfl

--nohint lc
--nohint ls
--nohint fl
--nohint hcf
--nohint oo
--nohint cn
--nohint uu
--nohint ro
--nohint rl
--nohint np
--nohint sbl
--nohint upl
--nohint step_ok
theorem oz (o : Nat) (l : List FileLock) : countOwnerLocks o (rmOwnerLocks o l) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [rmOwnerLocks]; split
                   · exact ih
                   · rename_i c; simp only [countOwnerLocks, ih, if_neg c]


theorem run_ok (ops : List LocksOp) : ∀ s, ValidLocks s → ValidLocks (runLocks s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidLocks (initLocks ) := by
  first | (simp [ValidLocks, initLocks, findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]; done) | grind [ValidLocks, initLocks, findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz] | (simp [ValidLocks, initLocks, findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]; omega)
theorem reach_ok  (ops : List LocksOp) : ValidLocks (runLocks (initLocks ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runLocks (initLocks ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLocks, initLocks, findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]; done) | grind [ValidLocks, initLocks, findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz] | (simp [ValidLocks, initLocks, findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]; omega))
  · grind [ValidLocks, stepLocks, findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]
  · grind [ValidLocks, stepLocks, findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]
  · (simp_all [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, initLocks, stepLocks, runLocks, NoDupLids, ValidLocks, locksWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]; done)
  · (simp_all [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, initLocks, stepLocks, runLocks, NoDupLids, ValidLocks, locksWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]; done)
  · (simp_all [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, initLocks, stepLocks, runLocks, NoDupLids, ValidLocks, locksWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]; done)
  · (simp_all [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, initLocks, stepLocks, runLocks, NoDupLids, ValidLocks, locksWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]; done)
  · (simp_all [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, initLocks, stepLocks, runLocks, NoDupLids, ValidLocks, locksWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]; done)
  · (simp_all [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, initLocks, stepLocks, runLocks, NoDupLids, ValidLocks, locksWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | rfl | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | rfl | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | rfl | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | rfl | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | rfl | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLocks]) <;> (repeat' split) <;> first | rfl | grind [findLock, updLock, rmLock, rmOwnerLocks, countRd, countWr, countOwnerLocks, rangesOverlap, locksConflict, hasConflict, hasOtherOverlap, NoDupLids, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, updLock_mem, updLock_same, updLock_other, updLock_memk, countRd_updLock, countWr_updLock, countRd_findLock_le, countWr_findLock_le, countRd_rmLock, countWr_rmLock, rmLock_len, updLock_length, NoDupLids_updLock, rmLock_mem, NoDupLids_rmLock, rmLock_ne, rmOwnerLocks_mem, NoDupLids_rmOwnerLocks, countRd_append, countWr_append, NoDupLids_append, NoDupLids_cat_lid, findLock_gs, findLock_gn, rmLock_gm, rmLock_gk, rmLock_findLock_gl, rmOwnerLocks_gm, rmOwnerLocks_gi, hasConflict_gx, hasOtherOverlap_gx, countRd_app_add, countWr_app_add, countOwnerLocks_app_add, hasConflict_app_or, hasOtherOverlap_app_or, countOwnerLocks_updLock, rmLock_idn, rmLock_findLock_l, countOwnerLocks_findLock_ge, NoDupLids_ap_id, NoDupLids_updLock_id, NoDupLids_rmLock_id, NoDupLids_rmOwnerLocks_id, countRd_findLock_fle, countRd_rmLock_frm, countWr_findLock_fle, countWr_rmLock_frm, countOwnerLocks_findLock_fle, countOwnerLocks_rmLock_frm, oz]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
