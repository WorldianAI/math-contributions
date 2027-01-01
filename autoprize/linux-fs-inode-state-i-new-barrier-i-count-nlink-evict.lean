/-
  AutoPrize (autoprize.org), problem linux-fs-inode-state-i-new-barrier-i-count-nlink-evict
  Accepted 2026-12-31, proof id 59685, first solver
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
theorem findInode_uniq (l : List VfsInode) (e : VfsInode) (hn : NoDupInodes l) (h : e ∈ l) : findInode e.ino l = some e := by
  induction l <;> first | grind [findInode, NoDupInodes] | grind (splits := 20) [findInode, NoDupInodes, Option.isSome]
theorem updInode_mem (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (x : VfsInode) (h : x ∈ updInode k fn l) : x ∈ l ∨ ∃ e, findInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_same (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ e, (fn e).ino = e.ino) : findInode k (updInode k fn l) = (findInode k l).map fn := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_other (k j : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ e, (fn e).ino = e.ino) (h : j ≠ k) : findInode j (updInode k fn l) = findInode j l := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_memk (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (x : VfsInode) (hf : ∀ e, (fn e).ino = e.ino) (hn : NoDupInodes l) (h : x ∈ updInode k fn l) : (x ∈ l ∧ x.ino ≠ k) ∨ ∃ e, findInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findInode, updInode, NoDupInodes, updInode_mem, findInode_mem] | grind (splits := 20) [findInode, updInode, NoDupInodes, updInode_mem, findInode_mem, Option.isSome]
theorem updInode_length (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) : (updInode k fn l).length = l.length := by
  induction l <;> first | grind [updInode] | grind (splits := 20) [updInode, Option.isSome]
theorem NoDupInodes_updInode (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ e, (fn e).ino = e.ino) (h : NoDupInodes l) : NoDupInodes (updInode k fn l) := by
  induction l <;> first | grind [updInode, NoDupInodes, findInode_mem, updInode_mem] | grind (splits := 20) [updInode, NoDupInodes, findInode_mem, updInode_mem, Option.isSome]
theorem remInode_mem (k : Nat) (l : List VfsInode) (x : VfsInode) (h : x ∈ remInode k l) : x ∈ l := by
  induction l <;> first | grind [remInode] | grind (splits := 20) [remInode, Option.isSome]
theorem NoDupInodes_remInode (k : Nat) (l : List VfsInode) (h : NoDupInodes l) : NoDupInodes (remInode k l) := by
  induction l <;> first | grind [remInode, NoDupInodes, remInode_mem] | grind (splits := 20) [remInode, NoDupInodes, remInode_mem, Option.isSome]
theorem remInode_ne (k : Nat) (l : List VfsInode) (x : VfsInode) (hn : NoDupInodes l) (h : x ∈ remInode k l) : x.ino ≠ k := by
  induction l <;> first | grind [remInode, NoDupInodes, remInode_mem] | grind (splits := 20) [remInode, NoDupInodes, remInode_mem, Option.isSome]
theorem NoDupInodes_append (l : List VfsInode) (a : VfsInode) (h : NoDupInodes l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupInodes (l ++ [a]) := by
  induction l <;> first | grind [NoDupInodes] | grind (splits := 20) [NoDupInodes, Option.isSome]
theorem NoDupInodes_cat_ino (l m : List VfsInode) : NoDupInodes (l ++ m) ↔ NoDupInodes l ∧ NoDupInodes m ∧ ∀ x ∈ l, ∀ y ∈ m, x.ino ≠ y.ino := by
  induction l <;> first | grind [NoDupInodes] | grind (splits := 20) [NoDupInodes, Option.isSome]
theorem findInode_gs (ino : Nat) (l : List VfsInode) (x : VfsInode) (h : findInode ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_gn (ino : Nat) (l : List VfsInode) (h : findInode ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem remInode_gm (ino : Nat) (l : List VfsInode) (x : VfsInode) (h : x ∈ remInode ino l) : x ∈ l := by
  induction l <;> first | grind [remInode] | grind (splits := 20) [remInode, Option.isSome]
theorem remInode_gi (ino : Nat) (l : List VfsInode) (x : VfsInode) : x ∈ remInode ino l ↔ x ∈ l ∧ ¬(x.ino == ino) := by
  induction l <;> first | grind [remInode] | grind (splits := 20) [remInode, Option.isSome]
theorem remInode_idn (k : Nat) (l : List VfsInode) (h : ∀ e ∈ l, e.ino ≠ k) : remInode k l = l := by
  induction l <;> first | grind [remInode] | grind (splits := 20) [remInode, Option.isSome]
theorem remInode_findInode_l (k : Nat) (l : List VfsInode) (e : VfsInode) (h : NoDupInodes l) (h2 : findInode k l = some e) : (remInode k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupInodes, remInode, findInode, remInode_idn] | grind (splits := 20) [NoDupInodes, remInode, findInode, remInode_idn, Option.isSome]
theorem ff (k j : Nat) (f : VfsInode → VfsInode) (hf : ∀ x, (f x).ino = x.ino) (l : List VfsInode) : findInode k (updInode j f l) = if k = j then (findInode k l).map f else findInode k l := by
  induction l with
  | nil => simp [findInode, updInode]
  | cons a t ih =>
    simp only [findInode, updInode]
    by_cases e : a.ino = j <;> by_cases q : a.ino = k <;> by_cases r : k = j <;> simp_all [findInode]
theorem fm (k : Nat) (l : List VfsInode) (x : VfsInode) (h : findInode k l = some x) : x ∈ l ∧ x.ino = k := by
  induction l with
  | nil => simp [findInode] at h
  | cons a t ih =>
    simp only [findInode] at h; split at h
    · rename_i e; simp at h; subst h; simp_all
    · have := ih h; simp [this]
--nohint ff
--nohint fm
theorem fr (k : Nat) (l : List VfsInode) : findInode k (remInode k l) = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [remInode]; split <;> simp_all [findInode]
--nohint fr

theorem step_ok (s : InodeCacheState) (op : InodeOp) (h : ValidInodeCache s) : ValidInodeCache (stepInode s op) := by
  simp only [ValidInodeCache] at h
  cases op <;> (try simp only [stepInode]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidInodeCache]); (repeat' apply And.intro) <;> first | omega | grind [ValidInodeCache, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l] | grind (splits := 20) [ValidInodeCache, Option.isSome, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l, cases IState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidInodeCache, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l, cases IState]) | ((skip) <;> grind [ValidInodeCache, Option.isSome, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l, cases IState]) | (simp_all [Option.isSome]; grind [findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]) | grind (splits := 25) (ematch := 10) [ValidInodeCache, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l, cases IState]))
theorem run_ok (ops : List InodeOp) : ∀ s, ValidInodeCache s → ValidInodeCache (runInode s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidInodeCache (initInodeCache ) := by
  first | (simp [ValidInodeCache, initInodeCache, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; done) | grind [ValidInodeCache, initInodeCache, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l] | (simp [ValidInodeCache, initInodeCache, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; omega)
theorem reach_ok  (ops : List InodeOp) : ValidInodeCache (runInode (initInodeCache ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runInode (initInodeCache ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidInodeCache, initInodeCache, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; done) | grind [ValidInodeCache, initInodeCache, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l] | (simp [ValidInodeCache, initInodeCache, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; omega))
  · (simp_all [findInode, updInode, remInode, initInodeCache, stepInode, runInode, NoDupInodes, ValidInodeCache, inodeWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; done)
  · (simp_all [findInode, updInode, remInode, initInodeCache, stepInode, runInode, NoDupInodes, ValidInodeCache, inodeWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; done)
  · (simp_all [findInode, updInode, remInode, initInodeCache, stepInode, runInode, NoDupInodes, ValidInodeCache, inodeWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; done)
  · (simp_all [findInode, updInode, remInode, initInodeCache, stepInode, runInode, NoDupInodes, ValidInodeCache, inodeWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; done)
  · grind [ValidInodeCache, stepInode, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]
  · grind [ValidInodeCache, stepInode, findInode, updInode, remInode, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]
  · (simp_all [findInode, updInode, remInode, initInodeCache, stepInode, runInode, NoDupInodes, ValidInodeCache, inodeWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; done)
  · (simp_all [findInode, updInode, remInode, initInodeCache, stepInode, runInode, NoDupInodes, ValidInodeCache, inodeWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; done)
  · rename_i s ino i h0 h1 h2 h3 h4
    have e1 : findInode ino (stepInode s (.iput ino)).inodes = some { i with iCount := 0, iState := .iFreeing, hashed := false } := by
      simp [stepInode, h1, h2, h3, h4, ff]
    generalize stepInode s (.iput ino) = s1 at *
    have e2 : findInode ino (stepInode s1 (.markWillFree ino)).inodes = some { i with iCount := 0, iState := .iWillFree, hashed := false } := by
      simp [stepInode, e1, h4, ff]
    generalize stepInode s1 (.markWillFree ino) = s2 at *
    simp [stepInode, e2, h4, fr]
  · (simp_all [findInode, updInode, remInode, initInodeCache, stepInode, runInode, NoDupInodes, ValidInodeCache, inodeWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, remInode_mem, NoDupInodes_remInode, remInode_ne, NoDupInodes_append, NoDupInodes_cat_ino, findInode_gs, findInode_gn, remInode_gm, remInode_gi, remInode_idn, remInode_findInode_l]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
