/-
  AutoPrize (autoprize.org), problem linux-fs-xfs-inode-iflushing-reclaim-nlink-inactive
  Accepted 2026-12-31, proof id 59686, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findXfsInode_mem (k : Nat) (l : List XfsInode) (e : XfsInode) (h : findXfsInode k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l <;> first | grind [findXfsInode] | grind (splits := 20) [findXfsInode, Option.isSome]
theorem findXfsInode_none (k : Nat) (l : List XfsInode) (h : findXfsInode k l = none) : ∀ e ∈ l, e.ino ≠ k := by
  induction l <;> first | grind [findXfsInode] | grind (splits := 20) [findXfsInode, Option.isSome]
theorem findXfsInode_isNone (k : Nat) (l : List XfsInode) (h : (findXfsInode k l).isSome = false) : findXfsInode k l = none := by
  induction l <;> first | grind [findXfsInode, Option.isSome] | grind (splits := 20) [findXfsInode, Option.isSome, Option.isSome]
theorem findXfsInode_uniq (l : List XfsInode) (e : XfsInode) (hn : NoDupXfsInodes l) (h : e ∈ l) : findXfsInode e.ino l = some e := by
  induction l <;> first | grind [findXfsInode, NoDupXfsInodes] | grind (splits := 20) [findXfsInode, NoDupXfsInodes, Option.isSome]
theorem updXfsInode_mem (k : Nat) (fn : XfsInode → XfsInode) (l : List XfsInode) (x : XfsInode) (h : x ∈ updXfsInode k fn l) : x ∈ l ∨ ∃ e, findXfsInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findXfsInode, updXfsInode] | grind (splits := 20) [findXfsInode, updXfsInode, Option.isSome]
theorem updXfsInode_same (k : Nat) (fn : XfsInode → XfsInode) (l : List XfsInode) (hf : ∀ e, (fn e).ino = e.ino) : findXfsInode k (updXfsInode k fn l) = (findXfsInode k l).map fn := by
  induction l <;> first | grind [findXfsInode, updXfsInode] | grind (splits := 20) [findXfsInode, updXfsInode, Option.isSome]
theorem updXfsInode_other (k j : Nat) (fn : XfsInode → XfsInode) (l : List XfsInode) (hf : ∀ e, (fn e).ino = e.ino) (h : j ≠ k) : findXfsInode j (updXfsInode k fn l) = findXfsInode j l := by
  induction l <;> first | grind [findXfsInode, updXfsInode] | grind (splits := 20) [findXfsInode, updXfsInode, Option.isSome]
theorem updXfsInode_memk (k : Nat) (fn : XfsInode → XfsInode) (l : List XfsInode) (x : XfsInode) (hf : ∀ e, (fn e).ino = e.ino) (hn : NoDupXfsInodes l) (h : x ∈ updXfsInode k fn l) : (x ∈ l ∧ x.ino ≠ k) ∨ ∃ e, findXfsInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findXfsInode, updXfsInode, NoDupXfsInodes, updXfsInode_mem, findXfsInode_mem] | grind (splits := 20) [findXfsInode, updXfsInode, NoDupXfsInodes, updXfsInode_mem, findXfsInode_mem, Option.isSome]
theorem updXfsInode_length (k : Nat) (fn : XfsInode → XfsInode) (l : List XfsInode) : (updXfsInode k fn l).length = l.length := by
  induction l <;> first | grind [updXfsInode] | grind (splits := 20) [updXfsInode, Option.isSome]
theorem NoDupXfsInodes_updXfsInode (k : Nat) (fn : XfsInode → XfsInode) (l : List XfsInode) (hf : ∀ e, (fn e).ino = e.ino) (h : NoDupXfsInodes l) : NoDupXfsInodes (updXfsInode k fn l) := by
  induction l <;> first | grind [updXfsInode, NoDupXfsInodes, findXfsInode_mem, updXfsInode_mem] | grind (splits := 20) [updXfsInode, NoDupXfsInodes, findXfsInode_mem, updXfsInode_mem, Option.isSome]
theorem NoDupXfsInodes_append (l : List XfsInode) (a : XfsInode) (h : NoDupXfsInodes l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupXfsInodes (l ++ [a]) := by
  induction l <;> first | grind [NoDupXfsInodes] | grind (splits := 20) [NoDupXfsInodes, Option.isSome]
theorem NoDupXfsInodes_cat_ino (l m : List XfsInode) : NoDupXfsInodes (l ++ m) ↔ NoDupXfsInodes l ∧ NoDupXfsInodes m ∧ ∀ x ∈ l, ∀ y ∈ m, x.ino ≠ y.ino := by
  induction l <;> first | grind [NoDupXfsInodes] | grind (splits := 20) [NoDupXfsInodes, Option.isSome]
theorem findXfsInode_gs (ino : Nat) (l : List XfsInode) (x : XfsInode) (h : findXfsInode ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findXfsInode] | grind (splits := 20) [findXfsInode, Option.isSome]
theorem findXfsInode_gn (ino : Nat) (l : List XfsInode) (h : findXfsInode ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findXfsInode] | grind (splits := 20) [findXfsInode, Option.isSome]
theorem ff (k j : Nat) (f : XfsInode → XfsInode) (hf : ∀ x, (f x).ino = x.ino) (l : List XfsInode) : findXfsInode k (updXfsInode j f l) = if k = j then (findXfsInode k l).map f else findXfsInode k l := by
  induction l with
  | nil => simp [findXfsInode, updXfsInode]
  | cons a t ih =>
    simp only [findXfsInode, updXfsInode]
    by_cases e : a.ino = j <;> by_cases q : a.ino = k <;> by_cases r : k = j <;> simp_all [findXfsInode]
theorem fm (k : Nat) (l : List XfsInode) (x : XfsInode) (h : findXfsInode k l = some x) : x ∈ l ∧ x.ino = k := by
  induction l with
  | nil => simp [findXfsInode] at h
  | cons a t ih =>
    simp only [findXfsInode] at h; split at h
    · rename_i e; simp at h; subst h; simp_all
    · have := ih h; simp [this]
--nohint ff
--nohint fm
theorem ps (k : Nat) (s : XfsInodeTable) (op : XfsInodeOp) (h : ∃ i, findXfsInode k s.inodes = some i ∧ i.state = .reclaimed ∧ i.dirty = false) : ∃ i, findXfsInode k (stepXfsTable s op).inodes = some i ∧ i.state = .reclaimed ∧ i.dirty = false := by
  obtain ⟨i, h1, h2, h3⟩ := h
  cases op with
  | createInode n a b =>
    simp only [stepXfsTable]; split
    · exact ⟨i, h1, h2, h3⟩
    · rename_i c
      refine ⟨i, ?_, h2, h3⟩
      simp only [findXfsInode]; split
      · rename_i e; simp at e; subst e; simp [h1] at c
      · exact h1
  | _ n =>
    simp only [stepXfsTable]; (repeat' split) <;> first
      | exact ⟨i, h1, h2, h3⟩
      | (dsimp only; rw [ff _ _ _ (by intro x; rfl)]; split
         · rename_i e; subst e; simp_all
         · exact ⟨i, h1, h2, h3⟩)
theorem pr (k : Nat) (ops : List XfsInodeOp) : ∀ s : XfsInodeTable, (∃ i, findXfsInode k s.inodes = some i ∧ i.state = .reclaimed ∧ i.dirty = false) → ∃ i, findXfsInode k (runXfsTable s ops).inodes = some i ∧ i.state = .reclaimed ∧ i.dirty = false := by
  induction ops with
  | nil => intro s h; exact h
  | cons o t ih => intro s h; exact ih _ (ps _ _ _ h)
--nohint ps
--nohint pr

theorem step_ok (s : XfsInodeTable) (op : XfsInodeOp) (h : ValidXfsTable s) : ValidXfsTable (stepXfsTable s op) := by
  simp only [ValidXfsTable] at h
  cases op <;> (try simp only [stepXfsTable]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidXfsTable]); (repeat' apply And.intro) <;> first | omega | grind [ValidXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn] | grind (splits := 20) [ValidXfsTable, Option.isSome, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn, cases XfsIState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn, cases XfsIState]) | ((skip) <;> grind [ValidXfsTable, Option.isSome, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn, cases XfsIState]) | (simp_all [Option.isSome]; grind [findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]) | grind (splits := 25) (ematch := 10) [ValidXfsTable, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn, cases XfsIState]))
theorem run_ok (ops : List XfsInodeOp) : ∀ s, ValidXfsTable s → ValidXfsTable (runXfsTable s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidXfsTable (initXfsTable ) := by
  first | (simp [ValidXfsTable, initXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]; done) | grind [ValidXfsTable, initXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn] | (simp [ValidXfsTable, initXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]; omega)
theorem reach_ok  (ops : List XfsInodeOp) : ValidXfsTable (runXfsTable (initXfsTable ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runXfsTable (initXfsTable ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidXfsTable, initXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]; done) | grind [ValidXfsTable, initXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn] | (simp [ValidXfsTable, initXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]; omega))
  · grind [ValidXfsTable, stepXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]
  · grind [ValidXfsTable, stepXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]
  · grind [ValidXfsTable, stepXfsTable, findXfsInode, updXfsInode, NoDupXfsInodes, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]
  · (simp_all [findXfsInode, updXfsInode, initXfsTable, stepXfsTable, runXfsTable, NoDupXfsInodes, ValidXfsTable, xfsWitnessTrace, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]; done)
  · (simp_all [findXfsInode, updXfsInode, initXfsTable, stepXfsTable, runXfsTable, NoDupXfsInodes, ValidXfsTable, xfsWitnessTrace, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]; done)
  · (simp_all [findXfsInode, updXfsInode, initXfsTable, stepXfsTable, runXfsTable, NoDupXfsInodes, ValidXfsTable, xfsWitnessTrace, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]; done)
  · (simp_all [findXfsInode, updXfsInode, initXfsTable, stepXfsTable, runXfsTable, NoDupXfsInodes, ValidXfsTable, xfsWitnessTrace, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]; done)
  · (simp_all [findXfsInode, updXfsInode, initXfsTable, stepXfsTable, runXfsTable, NoDupXfsInodes, ValidXfsTable, xfsWitnessTrace, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]; done)
  · (simp_all [findXfsInode, updXfsInode, initXfsTable, stepXfsTable, runXfsTable, NoDupXfsInodes, ValidXfsTable, xfsWitnessTrace, findXfsInode_mem, findXfsInode_none, findXfsInode_isNone, findXfsInode_uniq, updXfsInode_mem, updXfsInode_same, updXfsInode_other, updXfsInode_memk, updXfsInode_length, NoDupXfsInodes_updXfsInode, NoDupXfsInodes_append, NoDupXfsInodes_cat_ino, findXfsInode_gs, findXfsInode_gn]; done)
  · rename_i s ops k i h h1 h2
    exact pr k ops s ⟨i, h1, h2, ((h.2 i (fm _ _ _ h1).1).2.2.2 h2).1⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
