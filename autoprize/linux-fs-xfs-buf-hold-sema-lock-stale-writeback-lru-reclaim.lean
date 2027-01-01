/-
  AutoPrize (autoprize.org), problem linux-fs-xfs-buf-hold-sema-lock-stale-writeback-lru-reclaim
  Accepted 2026-12-31, proof id 59756, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findBuf_mem (k : Nat) (l : List XfsBuf) (e : XfsBuf) (h : findBuf k l = some e) : e ∈ l ∧ e.blkno = k := by
  induction l <;> first | grind [findBuf] | grind (splits := 20) [findBuf, Option.isSome]
theorem findBuf_none (k : Nat) (l : List XfsBuf) (h : findBuf k l = none) : ∀ e ∈ l, e.blkno ≠ k := by
  induction l <;> first | grind [findBuf] | grind (splits := 20) [findBuf, Option.isSome]
theorem findBuf_isNone (k : Nat) (l : List XfsBuf) (h : (findBuf k l).isSome = false) : findBuf k l = none := by
  induction l <;> first | grind [findBuf, Option.isSome] | grind (splits := 20) [findBuf, Option.isSome, Option.isSome]
theorem findBuf_uniq (l : List XfsBuf) (e : XfsBuf) (hn : NoDupBufs l) (h : e ∈ l) : findBuf e.blkno l = some e := by
  induction l <;> first | grind [findBuf, NoDupBufs] | grind (splits := 20) [findBuf, NoDupBufs, Option.isSome]
theorem updBuf_mem (k : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) (x : XfsBuf) (h : x ∈ updBuf k fn l) : x ∈ l ∨ ∃ e, findBuf k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBuf, updBuf] | grind (splits := 20) [findBuf, updBuf, Option.isSome]
theorem updBuf_same (k : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) (hf : ∀ e, (fn e).blkno = e.blkno) : findBuf k (updBuf k fn l) = (findBuf k l).map fn := by
  induction l <;> first | grind [findBuf, updBuf] | grind (splits := 20) [findBuf, updBuf, Option.isSome]
theorem updBuf_other (k j : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) (hf : ∀ e, (fn e).blkno = e.blkno) (h : j ≠ k) : findBuf j (updBuf k fn l) = findBuf j l := by
  induction l <;> first | grind [findBuf, updBuf] | grind (splits := 20) [findBuf, updBuf, Option.isSome]
theorem updBuf_memk (k : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) (x : XfsBuf) (hf : ∀ e, (fn e).blkno = e.blkno) (hn : NoDupBufs l) (h : x ∈ updBuf k fn l) : (x ∈ l ∧ x.blkno ≠ k) ∨ ∃ e, findBuf k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBuf, updBuf, NoDupBufs, updBuf_mem, findBuf_mem] | grind (splits := 20) [findBuf, updBuf, NoDupBufs, updBuf_mem, findBuf_mem, Option.isSome]
theorem updBuf_length (k : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) : (updBuf k fn l).length = l.length := by
  induction l <;> first | grind [updBuf] | grind (splits := 20) [updBuf, Option.isSome]
theorem NoDupBufs_updBuf (k : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) (hf : ∀ e, (fn e).blkno = e.blkno) (h : NoDupBufs l) : NoDupBufs (updBuf k fn l) := by
  induction l <;> first | grind [updBuf, NoDupBufs, findBuf_mem, updBuf_mem] | grind (splits := 20) [updBuf, NoDupBufs, findBuf_mem, updBuf_mem, Option.isSome]
theorem remBuf_mem (k : Nat) (l : List XfsBuf) (x : XfsBuf) (h : x ∈ remBuf k l) : x ∈ l := by
  induction l <;> first | grind [remBuf] | grind (splits := 20) [remBuf, Option.isSome]
theorem NoDupBufs_remBuf (k : Nat) (l : List XfsBuf) (h : NoDupBufs l) : NoDupBufs (remBuf k l) := by
  induction l <;> first | grind [remBuf, NoDupBufs, remBuf_mem] | grind (splits := 20) [remBuf, NoDupBufs, remBuf_mem, Option.isSome]
theorem remBuf_ne (k : Nat) (l : List XfsBuf) (x : XfsBuf) (hn : NoDupBufs l) (h : x ∈ remBuf k l) : x.blkno ≠ k := by
  induction l <;> first | grind [remBuf, NoDupBufs, remBuf_mem] | grind (splits := 20) [remBuf, NoDupBufs, remBuf_mem, Option.isSome]
theorem NoDupBufs_append (l : List XfsBuf) (a : XfsBuf) (h : NoDupBufs l) (h2 : ∀ x ∈ l, x.blkno ≠ a.blkno) : NoDupBufs (l ++ [a]) := by
  induction l <;> first | grind [NoDupBufs] | grind (splits := 20) [NoDupBufs, Option.isSome]
theorem NoDupDisk_append (l : List DiskBlock) (a : DiskBlock) (h : NoDupDisk l) (h2 : ∀ x ∈ l, x.blkno ≠ a.blkno) : NoDupDisk (l ++ [a]) := by
  induction l <;> first | grind [NoDupDisk] | grind (splits := 20) [NoDupDisk, Option.isSome]
theorem NoDupBufs_cat_blkno (l m : List XfsBuf) : NoDupBufs (l ++ m) ↔ NoDupBufs l ∧ NoDupBufs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.blkno ≠ y.blkno := by
  induction l <;> first | grind [NoDupBufs] | grind (splits := 20) [NoDupBufs, Option.isSome]
theorem NoDupDisk_cat_blkno (l m : List DiskBlock) : NoDupDisk (l ++ m) ↔ NoDupDisk l ∧ NoDupDisk m ∧ ∀ x ∈ l, ∀ y ∈ m, x.blkno ≠ y.blkno := by
  induction l <;> first | grind [NoDupDisk] | grind (splits := 20) [NoDupDisk, Option.isSome]
theorem findBuf_gs (blk : Nat) (l : List XfsBuf) (x : XfsBuf) (h : findBuf blk l = some x) : x ∈ l ∧ (x.blkno == blk) := by
  induction l <;> first | grind [findBuf] | grind (splits := 20) [findBuf, Option.isSome]
theorem findBuf_gn (blk : Nat) (l : List XfsBuf) (h : findBuf blk l = none) : ∀ x ∈ l, ¬(x.blkno == blk) := by
  induction l <;> first | grind [findBuf] | grind (splits := 20) [findBuf, Option.isSome]
theorem remBuf_gm (blk : Nat) (l : List XfsBuf) (x : XfsBuf) (h : x ∈ remBuf blk l) : x ∈ l := by
  induction l <;> first | grind [remBuf] | grind (splits := 20) [remBuf, Option.isSome]
theorem remBuf_gi (blk : Nat) (l : List XfsBuf) (x : XfsBuf) : x ∈ remBuf blk l ↔ x ∈ l ∧ ¬(x.blkno == blk) := by
  induction l <;> first | grind [remBuf] | grind (splits := 20) [remBuf, Option.isSome]
theorem remBuf_idn (k : Nat) (l : List XfsBuf) (h : ∀ e ∈ l, e.blkno ≠ k) : remBuf k l = l := by
  induction l <;> first | grind [remBuf] | grind (splits := 20) [remBuf, Option.isSome]
theorem remBuf_findBuf_l (k : Nat) (l : List XfsBuf) (e : XfsBuf) (h : NoDupBufs l) (h2 : findBuf k l = some e) : (remBuf k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupBufs, remBuf, findBuf, remBuf_idn] | grind (splits := 20) [NoDupBufs, remBuf, findBuf, remBuf_idn, Option.isSome]
theorem NoDupBufs_n_hh (l : List XfsBuf) : (NoDupBufs l) ↔ (l.map (·.blkno)).Nodup := by
  induction l with
  | nil => simp [NoDupBufs]
  | cons a0 t ih => simp only [NoDupBufs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupDisk_n_hh (l : List DiskBlock) : (NoDupDisk l) ↔ (l.map (·.blkno)).Nodup := by
  induction l with
  | nil => simp [NoDupDisk]
  | cons a0 t ih => simp only [NoDupDisk, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupBufs_ap_id (a : XfsBuf) (l : List XfsBuf) (h : NoDupBufs l) (h2 : ∀ x ∈ l, x.blkno ≠ a.blkno) : NoDupBufs (l ++ [a]) := by
  rw [NoDupBufs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updBuf_blkno_s_hh (blk : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) (hf_fn : ∀ x, (fn x).blkno = x.blkno) : ((updBuf blk fn l).map (·.blkno)).Sublist (l.map (·.blkno)) := by
  induction l with
  | nil => simp [updBuf]
  | cons a0 t ih =>
    simp only [updBuf, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupBufs_updBuf_id (blk : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) (hf_fn : ∀ x, (fn x).blkno = x.blkno) (h : NoDupBufs l) : NoDupBufs (updBuf blk fn l) := by
  rw [NoDupBufs_n_hh] at h ⊢; exact h.sublist (updBuf_blkno_s_hh blk fn l hf_fn)
theorem remBuf_blkno_s_hh (blk : Nat) (l : List XfsBuf) : ((remBuf blk l).map (·.blkno)).Sublist (l.map (·.blkno)) := by
  induction l with
  | nil => simp [remBuf]
  | cons a0 t ih =>
    simp only [remBuf, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupBufs_remBuf_id (blk : Nat) (l : List XfsBuf) (h : NoDupBufs l) : NoDupBufs (remBuf blk l) := by
  rw [NoDupBufs_n_hh] at h ⊢; exact h.sublist (remBuf_blkno_s_hh blk l)
theorem NoDupDisk_ap_id (a : DiskBlock) (l : List DiskBlock) (h : NoDupDisk l) (h2 : ∀ x ∈ l, x.blkno ≠ a.blkno) : NoDupDisk (l ++ [a]) := by
  rw [NoDupDisk_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem writeDisk_blkno_up_hh (blk val : Nat) (l : List DiskBlock) (x : Nat) (h : x ∈ (writeDisk blk val l).map (·.blkno)) : x = blk ∨ x ∈ l.map (·.blkno) := by
  induction l with
  | nil => simpa [writeDisk] using h
  | cons a0 t ih => simp only [writeDisk] at h; (repeat' split at h) <;> simp only [List.map_cons, List.mem_cons] at h ⊢ <;> first | grind | (simp_all; done)
theorem writeDisk_blkno_un_hh (blk val : Nat) (l : List DiskBlock) (h : (l.map (·.blkno)).Nodup) : ((writeDisk blk val l).map (·.blkno)).Nodup := by
  induction l with
  | nil => simp [writeDisk]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at h; have i := ih h.2
    have u := writeDisk_blkno_up_hh blk val t
    simp only [writeDisk]; (repeat' split) <;> simp only [List.map_cons, List.nodup_cons] <;> grind
theorem NoDupDisk_writeDisk_id (blk val : Nat) (l : List DiskBlock) (h : NoDupDisk l) : NoDupDisk (writeDisk blk val l) := by
  rw [NoDupDisk_n_hh] at h ⊢; exact writeDisk_blkno_un_hh blk val l h
--w99
theorem frz (k : Nat) (l : List XfsBuf) : findBuf k (remBuf k l) = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [remBuf]; split
                   · exact ih
                   · rename_i c; simp only [findBuf]; rw [if_neg c]; exact ih
--nohint frz

theorem step_ok (s : XfsBufState) (op : XfsBufOp) (h : ValidXfsBuf s) : ValidXfsBuf (stepXfsBuf s op) := by
  simp only [ValidXfsBuf] at h
  cases op <;> (try simp only [stepXfsBuf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidXfsBuf]); (repeat' apply And.intro) <;> first | omega | grind [ValidXfsBuf, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id] | grind (splits := 20) [ValidXfsBuf, Option.isSome, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidXfsBuf, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]) | ((skip) <;> grind [ValidXfsBuf, Option.isSome, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]) | (simp_all [Option.isSome]; grind [findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]) | grind (splits := 25) (ematch := 10) [ValidXfsBuf, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]))
theorem run_ok (ops : List XfsBufOp) : ∀ s, ValidXfsBuf s → ValidXfsBuf (runXfsBuf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidXfsBuf (initXfsBuf ) := by
  first | (simp [ValidXfsBuf, initXfsBuf, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done) | grind [ValidXfsBuf, initXfsBuf, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id] | (simp [ValidXfsBuf, initXfsBuf, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; omega)
theorem reach_ok  (ops : List XfsBufOp) : ValidXfsBuf (runXfsBuf (initXfsBuf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runXfsBuf (initXfsBuf ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidXfsBuf, initXfsBuf, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done) | grind [ValidXfsBuf, initXfsBuf, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id] | (simp [ValidXfsBuf, initXfsBuf, findBuf, updBuf, remBuf, writeDisk, NoDupBufs, NoDupDisk, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; omega))
  · (simp_all [findBuf, updBuf, remBuf, writeDisk, initXfsBuf, stepXfsBuf, runXfsBuf, NoDupBufs, NoDupDisk, ValidXfsBuf, xfsBufWitnessTrace, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done)
  · (simp_all [findBuf, updBuf, remBuf, writeDisk, initXfsBuf, stepXfsBuf, runXfsBuf, NoDupBufs, NoDupDisk, ValidXfsBuf, xfsBufWitnessTrace, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done)
  · (simp_all [findBuf, updBuf, remBuf, writeDisk, initXfsBuf, stepXfsBuf, runXfsBuf, NoDupBufs, NoDupDisk, ValidXfsBuf, xfsBufWitnessTrace, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done)
  · (simp_all [findBuf, updBuf, remBuf, writeDisk, initXfsBuf, stepXfsBuf, runXfsBuf, NoDupBufs, NoDupDisk, ValidXfsBuf, xfsBufWitnessTrace, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done)
  · (simp_all [findBuf, updBuf, remBuf, writeDisk, initXfsBuf, stepXfsBuf, runXfsBuf, NoDupBufs, NoDupDisk, ValidXfsBuf, xfsBufWitnessTrace, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done)
  · (simp_all [findBuf, updBuf, remBuf, writeDisk, initXfsBuf, stepXfsBuf, runXfsBuf, NoDupBufs, NoDupDisk, ValidXfsBuf, xfsBufWitnessTrace, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done)
  · (simp_all [findBuf, updBuf, remBuf, writeDisk, initXfsBuf, stepXfsBuf, runXfsBuf, NoDupBufs, NoDupDisk, ValidXfsBuf, xfsBufWitnessTrace, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done)
  · (simp_all [findBuf, updBuf, remBuf, writeDisk, initXfsBuf, stepXfsBuf, runXfsBuf, NoDupBufs, NoDupDisk, ValidXfsBuf, xfsBufWitnessTrace, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done)
  · (simp_all [findBuf, updBuf, remBuf, writeDisk, initXfsBuf, stepXfsBuf, runXfsBuf, NoDupBufs, NoDupDisk, ValidXfsBuf, xfsBufWitnessTrace, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done)
  · rename_i s k b hv h h1 h2 h3
    simp [stepXfsBuf, h, h1, h2, h3, frz]
  · (simp_all [findBuf, updBuf, remBuf, writeDisk, initXfsBuf, stepXfsBuf, runXfsBuf, NoDupBufs, NoDupDisk, ValidXfsBuf, xfsBufWitnessTrace, findBuf_mem, findBuf_none, findBuf_isNone, findBuf_uniq, updBuf_mem, updBuf_same, updBuf_other, updBuf_memk, updBuf_length, NoDupBufs_updBuf, remBuf_mem, NoDupBufs_remBuf, remBuf_ne, NoDupBufs_append, NoDupDisk_append, NoDupBufs_cat_blkno, NoDupDisk_cat_blkno, findBuf_gs, findBuf_gn, remBuf_gm, remBuf_gi, remBuf_idn, remBuf_findBuf_l, NoDupBufs_ap_id, NoDupBufs_updBuf_id, NoDupBufs_remBuf_id, NoDupDisk_ap_id, NoDupDisk_writeDisk_id]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
