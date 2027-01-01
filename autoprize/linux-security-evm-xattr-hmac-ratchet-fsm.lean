/-
  AutoPrize (autoprize.org), problem linux-security-evm-xattr-hmac-ratchet-fsm
  Accepted 2026-12-31, proof id 59866, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findInode_mem (k : Nat) (l : List EvmInode) (e : EvmInode) (h : findInode k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_none (k : Nat) (l : List EvmInode) (h : findInode k l = none) : ∀ e ∈ l, e.ino ≠ k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_isNone (k : Nat) (l : List EvmInode) (h : (findInode k l).isSome = false) : findInode k l = none := by
  induction l <;> first | grind [findInode, Option.isSome] | grind (splits := 20) [findInode, Option.isSome, Option.isSome]
theorem updateInode_mem (k : Nat) (fn : EvmInode → EvmInode) (l : List EvmInode) (x : EvmInode) (h : x ∈ updateInode k fn l) : x ∈ l ∨ ∃ e, findInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findInode, updateInode] | grind (splits := 20) [findInode, updateInode, Option.isSome]
theorem updateInode_same (k : Nat) (fn : EvmInode → EvmInode) (l : List EvmInode) (hf : ∀ e, (fn e).ino = e.ino) : findInode k (updateInode k fn l) = (findInode k l).map fn := by
  induction l <;> first | grind [findInode, updateInode] | grind (splits := 20) [findInode, updateInode, Option.isSome]
theorem updateInode_other (k j : Nat) (fn : EvmInode → EvmInode) (l : List EvmInode) (hf : ∀ e, (fn e).ino = e.ino) (h : j ≠ k) : findInode j (updateInode k fn l) = findInode j l := by
  induction l <;> first | grind [findInode, updateInode] | grind (splits := 20) [findInode, updateInode, Option.isSome]
theorem updateInode_length (k : Nat) (fn : EvmInode → EvmInode) (l : List EvmInode) : (updateInode k fn l).length = l.length := by
  induction l <;> first | grind [updateInode] | grind (splits := 20) [updateInode, Option.isSome]
theorem findInode_gs (ino : Nat) (l : List EvmInode) (x : EvmInode) (h : findInode ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_gn (ino : Nat) (l : List EvmInode) (h : findInode ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem noDupIno_n_hh (l : List EvmInode) : (noDupIno l) ↔ (l.map (·.ino)).Nodup := by
  induction l with
  | nil => simp [noDupIno]
  | cons a0 t ih => simp only [noDupIno, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupIno_ap_id (a : EvmInode) (l : List EvmInode) (h : noDupIno l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : noDupIno (l ++ [a]) := by
  rw [noDupIno_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateInode_ino_s_hh (ino : Nat) (f : EvmInode → EvmInode) (l : List EvmInode) (hf_f : ∀ x, (f x).ino = x.ino) : ((updateInode ino f l).map (·.ino)).Sublist (l.map (·.ino)) := by
  induction l with
  | nil => simp [updateInode]
  | cons a0 t ih =>
    simp only [updateInode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupIno_updateInode_id (ino : Nat) (f : EvmInode → EvmInode) (l : List EvmInode) (hf_f : ∀ x, (f x).ino = x.ino) (h : noDupIno l) : noDupIno (updateInode ino f l) := by
  rw [noDupIno_n_hh] at h ⊢; exact h.sublist (updateInode_ino_s_hh ino f l hf_f)
--auto

theorem step_ok (s : EvmState) (op : EvmOp) (h : ValidEvm s) : ValidEvm (stepEvm s op) := by
  simp only [ValidEvm] at h
  cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEvm]); (repeat' apply And.intro) <;> first | omega | grind [ValidEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id] | grind (splits := 20) [ValidEvm, Option.isSome, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]) | ((skip) <;> grind [ValidEvm, Option.isSome, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]) | (simp_all [Option.isSome]; grind [computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]) | grind (splits := 25) (ematch := 10) [ValidEvm, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]))
theorem run_ok (ops : List EvmOp) : ∀ s, ValidEvm s → ValidEvm (runEvm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEvm (initEvm ) := by
  first | (simp [ValidEvm, initEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]; done) | grind [ValidEvm, initEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id] | (simp [ValidEvm, initEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]; omega)
theorem reach_ok  (ops : List EvmOp) : ValidEvm (runEvm (initEvm ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEvm (initEvm ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEvm, initEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]; done) | grind [ValidEvm, initEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id] | (simp [ValidEvm, initEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]
       | cons op t ih =>
         simp only [runEvm] at *
         have h1 := ih (stepEvm s op)
         cases op <;> simp only [stepEvm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]
       | cons op t ih =>
         simp only [runEvm] at *
         have h1 := ih (stepEvm s op)
         cases op <;> simp only [stepEvm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]
       | cons op t ih =>
         simp only [runEvm] at *
         have h1 := ih (stepEvm s op)
         cases op <;> simp only [stepEvm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]
       | cons op t ih =>
         simp only [runEvm] at *
         have h1 := ih (stepEvm s op)
         cases op <;> simp only [stepEvm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]
       | cons op t ih =>
         simp only [runEvm] at *
         have h1 := ih (stepEvm s op)
         cases op <;> simp only [stepEvm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id])
  · grind [ValidEvm, stepEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]
  · grind [ValidEvm, stepEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]
  · grind [ValidEvm, stepEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]
  · grind [ValidEvm, stepEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]
  · grind [ValidEvm, stepEvm, computeHmac, computeSig, findInode, updateInode, noDupIno, verifyInode, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupIno_ap_id, noDupIno_updateInode_id]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
