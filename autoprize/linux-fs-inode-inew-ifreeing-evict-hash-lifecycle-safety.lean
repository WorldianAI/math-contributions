/-
  AutoPrize (autoprize.org), problem linux-fs-inode-inew-ifreeing-evict-hash-lifecycle-safety
  Accepted 2026-12-31, proof id 59761, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findInode_mem (k : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_none (k : Nat) (l : List VfsInode) (h : findInode k l = none) : ∀ e ∈ l, e.ino ≠ k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_isNone (k : Nat) (l : List VfsInode) (h : (findInode k l).isSome = false) : findInode k l = none := by
  induction l <;> first | grind [findInode, Option.isSome] | grind (splits := 20) [findInode, Option.isSome, Option.isSome]
theorem findInode_uniq (l : List VfsInode) (e : VfsInode) (hn : NoDupInos l) (h : e ∈ l) : findInode e.ino l = some e := by
  induction l <;> first | grind [findInode, NoDupInos] | grind (splits := 20) [findInode, NoDupInos, Option.isSome]
theorem updInode_mem (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (x : VfsInode) (h : x ∈ updInode k fn l) : x ∈ l ∨ ∃ e, findInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_same (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ e, (fn e).ino = e.ino) : findInode k (updInode k fn l) = (findInode k l).map fn := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_other (k j : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ e, (fn e).ino = e.ino) (h : j ≠ k) : findInode j (updInode k fn l) = findInode j l := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_memk (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (x : VfsInode) (hf : ∀ e, (fn e).ino = e.ino) (hn : NoDupInos l) (h : x ∈ updInode k fn l) : (x ∈ l ∧ x.ino ≠ k) ∨ ∃ e, findInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findInode, updInode, NoDupInos, updInode_mem, findInode_mem] | grind (splits := 20) [findInode, updInode, NoDupInos, updInode_mem, findInode_mem, Option.isSome]
theorem countHashedInodes_updInode (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : countHashedInodes (updInode k fn l) + ((if e.hashed then 1 else 0)) = countHashedInodes l + ((if (fn e).hashed then 1 else 0)) := by
  induction l <;> first | grind [findInode, updInode, countHashedInodes] | grind (splits := 20) [findInode, updInode, countHashedInodes, Option.isSome]
theorem sumIcounts_updInode (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : sumIcounts (updInode k fn l) + (e.iCount) = sumIcounts l + ((fn e).iCount) := by
  induction l <;> first | grind [findInode, updInode, sumIcounts] | grind (splits := 20) [findInode, updInode, sumIcounts, Option.isSome]
theorem countHashedInodes_findInode_le (k : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : ((if e.hashed then 1 else 0)) ≤ countHashedInodes l := by
  induction l <;> first | grind [findInode, countHashedInodes] | grind (splits := 20) [findInode, countHashedInodes, Option.isSome]
theorem sumIcounts_findInode_le (k : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : (e.iCount) ≤ sumIcounts l := by
  induction l <;> first | grind [findInode, sumIcounts] | grind (splits := 20) [findInode, sumIcounts, Option.isSome]
theorem updInode_length (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) : (updInode k fn l).length = l.length := by
  induction l <;> first | grind [updInode] | grind (splits := 20) [updInode, Option.isSome]
theorem NoDupInos_updInode (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ e, (fn e).ino = e.ino) (h : NoDupInos l) : NoDupInos (updInode k fn l) := by
  induction l <;> first | grind [updInode, NoDupInos, findInode_mem, updInode_mem] | grind (splits := 20) [updInode, NoDupInos, findInode_mem, updInode_mem, Option.isSome]
theorem countHashedInodes_append (l m : List VfsInode) : countHashedInodes (l ++ m) = countHashedInodes l + countHashedInodes m := by
  induction l <;> first | grind [countHashedInodes] | grind (splits := 20) [countHashedInodes, Option.isSome]
theorem sumIcounts_append (l m : List VfsInode) : sumIcounts (l ++ m) = sumIcounts l + sumIcounts m := by
  induction l <;> first | grind [sumIcounts] | grind (splits := 20) [sumIcounts, Option.isSome]
theorem NoDupInos_append (l : List VfsInode) (a : VfsInode) (h : NoDupInos l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupInos (l ++ [a]) := by
  induction l <;> first | grind [NoDupInos] | grind (splits := 20) [NoDupInos, Option.isSome]
theorem NoDupInos_cat_ino (l m : List VfsInode) : NoDupInos (l ++ m) ↔ NoDupInos l ∧ NoDupInos m ∧ ∀ x ∈ l, ∀ y ∈ m, x.ino ≠ y.ino := by
  induction l <;> first | grind [NoDupInos] | grind (splits := 20) [NoDupInos, Option.isSome]
theorem findInode_gs (ino : Nat) (l : List VfsInode) (x : VfsInode) (h : findInode ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_gn (ino : Nat) (l : List VfsInode) (h : findInode ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem countPhase_app_add (ph : InodePhase) (l m : List VfsInode) : countPhase ph (l ++ m) = countPhase ph l + countPhase ph m := by
  induction l <;> first | grind [countPhase] | grind (splits := 20) [countPhase, Option.isSome]
theorem countHashedInodes_app_add  (l m : List VfsInode) : countHashedInodes  (l ++ m) = countHashedInodes  l + countHashedInodes  m := by
  induction l <;> first | grind [countHashedInodes] | grind (splits := 20) [countHashedInodes, Option.isSome]
theorem sumIcounts_app_add  (l m : List VfsInode) : sumIcounts  (l ++ m) = sumIcounts  l + sumIcounts  m := by
  induction l <;> first | grind [sumIcounts] | grind (splits := 20) [sumIcounts, Option.isSome]
theorem countPhase_updInode (ph : InodePhase) (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : countPhase ph (updInode k fn l) + ((if e.phase == ph then 1 else 0)) = countPhase ph l + ((if (fn e).phase == ph then 1 else 0)) := by
  induction l <;> first | grind [findInode, updInode, countPhase] | grind (splits := 20) [findInode, updInode, countPhase, Option.isSome]
theorem countPhase_findInode_ge (ph : InodePhase) (k : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : ((if e.phase == ph then 1 else 0)) ≤ countPhase ph l := by
  induction l <;> first | grind [findInode, countPhase] | grind (splits := 20) [findInode, countPhase, Option.isSome]
theorem NoDupInos_n_hh (l : List VfsInode) : (NoDupInos l) ↔ (l.map (·.ino)).Nodup := by
  induction l with
  | nil => simp [NoDupInos]
  | cons a0 t ih => simp only [NoDupInos, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupInos_ap_id (a : VfsInode) (l : List VfsInode) (h : NoDupInos l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupInos (l ++ [a]) := by
  rw [NoDupInos_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updInode_ino_s_hh (ino : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf_fn : ∀ x, (fn x).ino = x.ino) : ((updInode ino fn l).map (·.ino)).Sublist (l.map (·.ino)) := by
  induction l with
  | nil => simp [updInode]
  | cons a0 t ih =>
    simp only [updInode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupInos_updInode_id (ino : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf_fn : ∀ x, (fn x).ino = x.ino) (h : NoDupInos l) : NoDupInos (updInode ino fn l) := by
  rw [NoDupInos_n_hh] at h ⊢; exact h.sublist (updInode_ino_s_hh ino fn l hf_fn)
theorem countPhase_findInode_fle (ph : InodePhase) (k0 : Nat) (l0 : List VfsInode) (e0 : VfsInode) (h : findInode k0 l0 = some e0) : (if e0.phase == ph then 1 else 0) ≤ countPhase ph l0 := by
  induction l0 with
  | nil => simp [findInode] at h
  | cons a0 t0 ih =>
    simp only [findInode] at h; split at h
    · cases h; simp only [countPhase]; omega
    · have := ih h; simp only [countPhase]; omega
theorem countHashedInodes_findInode_fle  (k0 : Nat) (l0 : List VfsInode) (e0 : VfsInode) (h : findInode k0 l0 = some e0) : (if e0.hashed then 1 else 0) ≤ countHashedInodes l0 := by
  induction l0 with
  | nil => simp [findInode] at h
  | cons a0 t0 ih =>
    simp only [findInode] at h; split at h
    · cases h; simp only [countHashedInodes]; omega
    · have := ih h; simp only [countHashedInodes]; omega
theorem sumIcounts_findInode_fle  (k0 : Nat) (l0 : List VfsInode) (e0 : VfsInode) (h : findInode k0 l0 = some e0) : e0.iCount ≤ sumIcounts l0 := by
  induction l0 with
  | nil => simp [findInode] at h
  | cons a0 t0 ih =>
    simp only [findInode] at h; split at h
    · cases h; simp only [sumIcounts]; omega
    · have := ih h; simp only [sumIcounts]; omega
--w99

theorem step_ok (s : InodeCacheState) (op : InodeCacheOp) (h : ValidInodeCache s) : ValidInodeCache (stepInodeCache s op) := by
  simp only [ValidInodeCache] at h
  cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidInodeCache]); (repeat' apply And.intro) <;> first | omega | grind [ValidInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle] | ((try have q0 := countPhase_findInode_fle (h := by assumption) ..); (try have q1 := countHashedInodes_findInode_fle (h := by assumption) ..); (try have q2 := sumIcounts_findInode_fle (h := by assumption) ..); first | omega | grind [ValidInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]) | grind (splits := 20) [ValidInodeCache, Option.isSome, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle, cases InodePhase] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle, cases InodePhase]) | ((skip) <;> grind [ValidInodeCache, Option.isSome, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle, cases InodePhase]) | (simp_all [Option.isSome]; grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]) | grind (splits := 25) (ematch := 10) [ValidInodeCache, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle, cases InodePhase]))
theorem run_ok (ops : List InodeCacheOp) : ∀ s, ValidInodeCache s → ValidInodeCache (runInodeCache s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidInodeCache (initInodeCache ) := by
  first | (simp [ValidInodeCache, initInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]; done) | grind [ValidInodeCache, initInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle] | (simp [ValidInodeCache, initInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]; omega)
theorem reach_ok  (ops : List InodeCacheOp) : ValidInodeCache (runInodeCache (initInodeCache ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runInodeCache (initInodeCache ) ops


def VK (f e : VfsInode) : Prop := e = f ∧ f.phase = .iClear
theorem vmem (i : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode i l = some e) : e ∈ l ∧ e.ino = i := by
  induction l with
  | nil => simp [findInode] at h
  | cons a t ih => simp only [findInode] at h; split at h
                   · rename_i c; simp at c; cases h; exact ⟨by simp, c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem vapp (i : Nat) (l m : List VfsInode) (e : VfsInode) (h : findInode i l = some e) : findInode i (l ++ m) = some e := by
  induction l with
  | nil => simp [findInode] at h
  | cons a t ih => simp only [findInode] at h; simp only [List.cons_append, findInode]; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem vup (i j : Nat) (g : VfsInode → VfsInode) (hg : ∀ x, (g x).ino = x.ino) (l : List VfsInode) (f e : VfsInode) (h : findInode i l = some e) (hk : VK f e) (hc : i = j → VK f (g e)) : ∃ e', findInode i (updInode j g l) = some e' ∧ VK f e' := by
  induction l with
  | nil => simp [findInode] at h
  | cons a t ih =>
    simp only [findInode] at h; simp only [updInode]; split at h
    · rename_i c; cases h; split
      · rename_i d; simp at c d; exact ⟨g e, by simp [findInode, hg, c], hc (by omega)⟩
      · exact ⟨e, by simp only [findInode]; rw [if_pos c], hk⟩
    · rename_i c; split
      · refine ⟨e, ?_, hk⟩; simp only [findInode, hg]; rw [if_neg c]; exact h
      · simp only [findInode]; rw [if_neg c]; exact ih h
theorem vst (s : InodeCacheState) (op : InodeCacheOp) (hv : ValidInodeCache s) (k : Nat) (f : VfsInode) (h : ∃ e, findInode k s.inodes = some e ∧ VK f e) : ∃ e, findInode k (stepInodeCache s op).inodes = some e ∧ VK f e := by
  have h0 := h; obtain ⟨e, h, hk⟩ := h; have hm := vmem _ _ _ h
  cases op <;> simp only [stepInodeCache] <;> (repeat' split) <;> first
    | exact h0
    | (refine vup _ _ _ ?_ _ _ _ h hk ?_
       · intro x; rfl
       · intro q; first | exact hk | grind [VK])
    | exact ⟨e, vapp _ _ _ _ h, hk⟩
    | (refine ⟨e, ?_, hk⟩; simp only [findInode]; split
       · rename_i c; simp at c; first | grind | (have := hv.2.1 e hm.1; omega)
       · exact h)
theorem vrn (ops : List InodeCacheOp) (k : Nat) (f : VfsInode) : ∀ s, ValidInodeCache s → (∃ e, findInode k s.inodes = some e ∧ VK f e) → ∃ e, findInode k (runInodeCache s ops).inodes = some e ∧ VK f e := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o t ih => intro s hv h; exact ih _ (step_ok _ _ hv) (vst _ _ hv _ _ h)
--nohint vup
--nohint vst
--nohint vrn
--nohint vapp
--nohint vmem


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidInodeCache, initInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]; done) | grind [ValidInodeCache, initInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle] | (simp [ValidInodeCache, initInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]; omega))
  · grind [ValidInodeCache, stepInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]
  · grind [ValidInodeCache, stepInodeCache, findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]
  · (simp_all [findInode, updInode, countPhase, countHashedInodes, sumIcounts, initInodeCache, stepInodeCache, runInodeCache, NoDupInos, ValidInodeCache, inodeCacheWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]; done)
  · (simp_all [findInode, updInode, countPhase, countHashedInodes, sumIcounts, initInodeCache, stepInodeCache, runInodeCache, NoDupInos, ValidInodeCache, inodeCacheWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]; done)
  · rename_i s ops k f hv h h1
    obtain ⟨e, p, q, _⟩ := vrn ops k f s hv ⟨f, h, rfl, h1⟩
    rw [p, q]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | rfl | grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | rfl | grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | rfl | grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | rfl | grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | rfl | grind [findInode, updInode, countPhase, countHashedInodes, sumIcounts, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, countHashedInodes_updInode, sumIcounts_updInode, countHashedInodes_findInode_le, sumIcounts_findInode_le, updInode_length, NoDupInos_updInode, countHashedInodes_append, sumIcounts_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countPhase_app_add, countHashedInodes_app_add, sumIcounts_app_add, countPhase_updInode, countPhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countPhase_findInode_fle, countHashedInodes_findInode_fle, sumIcounts_findInode_fle]))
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
  · decide +kernel
  · decide +kernel
