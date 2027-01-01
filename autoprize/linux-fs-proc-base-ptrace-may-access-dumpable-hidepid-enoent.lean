/-
  AutoPrize (autoprize.org), problem linux-fs-proc-base-ptrace-may-access-dumpable-hidepid-enoent
  Accepted 2026-12-31, proof id 59753, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findProcTask_mem (k : Nat) (l : List ProcTask) (e : ProcTask) (h : findProcTask k l = some e) : e ∈ l ∧ e.pid = k := by
  induction l <;> first | grind [findProcTask] | grind (splits := 20) [findProcTask, Option.isSome]
theorem findProcTask_none (k : Nat) (l : List ProcTask) (h : findProcTask k l = none) : ∀ e ∈ l, e.pid ≠ k := by
  induction l <;> first | grind [findProcTask] | grind (splits := 20) [findProcTask, Option.isSome]
theorem findProcTask_isNone (k : Nat) (l : List ProcTask) (h : (findProcTask k l).isSome = false) : findProcTask k l = none := by
  induction l <;> first | grind [findProcTask, Option.isSome] | grind (splits := 20) [findProcTask, Option.isSome, Option.isSome]
theorem findProcTask_uniq (l : List ProcTask) (e : ProcTask) (hn : NoDupProcPids l) (h : e ∈ l) : findProcTask e.pid l = some e := by
  induction l <;> first | grind [findProcTask, NoDupProcPids] | grind (splits := 20) [findProcTask, NoDupProcPids, Option.isSome]
theorem updProcTask_mem (k : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) (x : ProcTask) (h : x ∈ updProcTask k fn l) : x ∈ l ∨ ∃ e, findProcTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findProcTask, updProcTask] | grind (splits := 20) [findProcTask, updProcTask, Option.isSome]
theorem updProcTask_same (k : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) (hf : ∀ e, (fn e).pid = e.pid) : findProcTask k (updProcTask k fn l) = (findProcTask k l).map fn := by
  induction l <;> first | grind [findProcTask, updProcTask] | grind (splits := 20) [findProcTask, updProcTask, Option.isSome]
theorem updProcTask_other (k j : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) (hf : ∀ e, (fn e).pid = e.pid) (h : j ≠ k) : findProcTask j (updProcTask k fn l) = findProcTask j l := by
  induction l <;> first | grind [findProcTask, updProcTask] | grind (splits := 20) [findProcTask, updProcTask, Option.isSome]
theorem updProcTask_memk (k : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) (x : ProcTask) (hf : ∀ e, (fn e).pid = e.pid) (hn : NoDupProcPids l) (h : x ∈ updProcTask k fn l) : (x ∈ l ∧ x.pid ≠ k) ∨ ∃ e, findProcTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findProcTask, updProcTask, NoDupProcPids, updProcTask_mem, findProcTask_mem] | grind (splits := 20) [findProcTask, updProcTask, NoDupProcPids, updProcTask_mem, findProcTask_mem, Option.isSome]
theorem updProcTask_length (k : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) : (updProcTask k fn l).length = l.length := by
  induction l <;> first | grind [updProcTask] | grind (splits := 20) [updProcTask, Option.isSome]
theorem NoDupProcPids_updProcTask (k : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) (hf : ∀ e, (fn e).pid = e.pid) (h : NoDupProcPids l) : NoDupProcPids (updProcTask k fn l) := by
  induction l <;> first | grind [updProcTask, NoDupProcPids, findProcTask_mem, updProcTask_mem] | grind (splits := 20) [updProcTask, NoDupProcPids, findProcTask_mem, updProcTask_mem, Option.isSome]
theorem NoDupProcPids_append (l : List ProcTask) (a : ProcTask) (h : NoDupProcPids l) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupProcPids (l ++ [a]) := by
  induction l <;> first | grind [NoDupProcPids] | grind (splits := 20) [NoDupProcPids, Option.isSome]
theorem NoDupProcPids_cat_pid (l m : List ProcTask) : NoDupProcPids (l ++ m) ↔ NoDupProcPids l ∧ NoDupProcPids m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pid ≠ y.pid := by
  induction l <;> first | grind [NoDupProcPids] | grind (splits := 20) [NoDupProcPids, Option.isSome]
theorem findProcTask_gs (pid : Nat) (l : List ProcTask) (x : ProcTask) (h : findProcTask pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [findProcTask] | grind (splits := 20) [findProcTask, Option.isSome]
theorem findProcTask_gn (pid : Nat) (l : List ProcTask) (h : findProcTask pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [findProcTask] | grind (splits := 20) [findProcTask, Option.isSome]
theorem NoDupProcPids_n_hh (l : List ProcTask) : (NoDupProcPids l) ↔ (l.map (·.pid)).Nodup := by
  induction l with
  | nil => simp [NoDupProcPids]
  | cons a0 t ih => simp only [NoDupProcPids, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupProcPids_ap_id (a : ProcTask) (l : List ProcTask) (h : NoDupProcPids l) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupProcPids (l ++ [a]) := by
  rw [NoDupProcPids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updProcTask_pid_s_hh (pid : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) (hf_fn : ∀ x, (fn x).pid = x.pid) : ((updProcTask pid fn l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [updProcTask]
  | cons a0 t ih =>
    simp only [updProcTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupProcPids_updProcTask_id (pid : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) (hf_fn : ∀ x, (fn x).pid = x.pid) (h : NoDupProcPids l) : NoDupProcPids (updProcTask pid fn l) := by
  rw [NoDupProcPids_n_hh] at h ⊢; exact h.sublist (updProcTask_pid_s_hh pid fn l hf_fn)
--w100

theorem step_ok (s : ProcFsState) (op : ProcOp) (h : ValidProcFs s) : ValidProcFs (stepProcFs s op) := by
  simp only [ValidProcFs] at h
  cases op <;> (try simp only [stepProcFs]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidProcFs]); (repeat' apply And.intro) <;> first | omega | grind [ValidProcFs, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id] | grind (splits := 20) [ValidProcFs, Option.isSome, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id, cases Dumpable, cases HidePid, cases AccessResult] | (simp_all; done) | ((cases hq0 : s.hidepid <;> cases hq1 : s.hidepidGid) <;> simp_all [Option.isSome] <;> grind [ValidProcFs, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id, cases Dumpable, cases HidePid, cases AccessResult]) | ((cases hq0 : s.hidepid <;> cases hq1 : s.hidepidGid) <;> grind [ValidProcFs, Option.isSome, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id, cases Dumpable, cases HidePid, cases AccessResult]) | (simp_all [Option.isSome]; grind [findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id]) | grind (splits := 25) (ematch := 10) [ValidProcFs, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id, cases Dumpable, cases HidePid, cases AccessResult]))
theorem run_ok (ops : List ProcOp) : ∀ s, ValidProcFs s → ValidProcFs (runProcFs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (hp : HidePid) (hpGid : Option Nat) : ValidProcFs (initProcFs hp hpGid) := by
  first | (simp [ValidProcFs, initProcFs, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id]; done) | grind [ValidProcFs, initProcFs, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id] | (simp [ValidProcFs, initProcFs, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id]; omega)
theorem reach_ok (hp : HidePid) (hpGid : Option Nat) (ops : List ProcOp) : ValidProcFs (runProcFs (initProcFs hp hpGid) ops) := run_ok ops _ (init_ok hp hpGid)
grind_pattern reach_ok => runProcFs (initProcFs hp hpGid) ops

theorem fex (k : Nat) (l : List ProcTask) : findProcTask k (updProcTask k (fun t => { t with alive := false }) l) = none ∨ ∃ t, findProcTask k (updProcTask k (fun t => { t with alive := false }) l) = some t ∧ t.alive = false := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a t ih => simp only [updProcTask]; split
                   · rename_i c; refine Or.inr ⟨{ a with alive := false }, ?_, rfl⟩; simp only [findProcTask]; rw [if_pos c]
                   · rename_i c; simp only [findProcTask]; rw [if_neg c]; exact ih
theorem ev1 (s : ProcFsState) (k c : Nat) (u : Cred) : evalLookup (stepProcFs s (.exitTask k)) u c k = .enoent ∧ evalOpenMem (stepProcFs s (.exitTask k)) u c k = .enoent := by
  rcases fex k s.tasks with h | ⟨t, h, h1⟩ <;> simp [evalLookup, evalOpenMem, stepProcFs, h, *]
theorem ev2 (s : ProcFsState) (k c : Nat) (u : Cred) : (stepProcFs (stepProcFs s (.exitTask k)) (.openMem u c k)).enoentCount = (stepProcFs s (.exitTask k)).enoentCount + 1 := by
  have h := (ev1 s k c u).2; generalize stepProcFs s (.exitTask k) = m at *; simp only [stepProcFs, h, recordAccess]
theorem hpp (a : HidePid) (g : Option Nat) (u : Cred) (c : Nat) (t : ProcTask) (h : u.capSysPtrace = true ∨ c = t.pid) : hasPidPermissions a g u c t = true ∧ ptraceMayAccess u c t = true := by
  refine ⟨?_, ?_⟩
  · unfold hasPidPermissions; split <;> rcases h with h | h <;> simp [h]
  · unfold ptraceMayAccess; rcases h with h | h <;> simp [h]
theorem ev3 (s : ProcFsState) (u : Cred) (c k : Nat) (t : ProcTask) (h1 : findProcTask k s.tasks = some t) (h2 : t.alive = true) (h : u.capSysPtrace = true ∨ c = t.pid) : evalLookup s u c k = .ok ∧ evalOpenMem s u c k = .ok := by
  have q := hpp s.hidepid s.hidepidGid u c t h; simp [evalLookup, evalOpenMem, h1, h2, q.1, q.2]
--nohint fex
--nohint ev1
--nohint ev2
--nohint ev3
--nohint hpp

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidProcFs, initProcFs, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id]; done) | grind [ValidProcFs, initProcFs, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id] | (simp [ValidProcFs, initProcFs, findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, NoDupProcPids, aliceCred, bobCred, rootPtraceCred, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id]; omega))
  · (simp_all [findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, initProcFs, stepProcFs, runProcFs, NoDupProcPids, ValidProcFs, aliceCred, bobCred, rootPtraceCred, procWitnessTrace, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id]; done)
  · (simp_all [findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, initProcFs, stepProcFs, runProcFs, NoDupProcPids, ValidProcFs, aliceCred, bobCred, rootPtraceCred, procWitnessTrace, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id]; done)
  · (simp_all [findProcTask, updProcTask, credIdsMatch, ptraceMayAccess, hasPidPermissions, evalLookup, evalOpenMem, recordAccess, initProcFs, stepProcFs, runProcFs, NoDupProcPids, ValidProcFs, aliceCred, bobCred, rootPtraceCred, procWitnessTrace, findProcTask_mem, findProcTask_none, findProcTask_isNone, findProcTask_uniq, updProcTask_mem, updProcTask_same, updProcTask_other, updProcTask_memk, updProcTask_length, NoDupProcPids_updProcTask, NoDupProcPids_append, NoDupProcPids_cat_pid, findProcTask_gs, findProcTask_gn, NoDupProcPids_ap_id, NoDupProcPids_updProcTask_id]; done)
  · rename_i s k u c hv
    exact (ev1 s k c u).1
  · rename_i s k u c hv
    exact (ev1 s k c u).2
  · rename_i s k u c hv
    exact ev2 s k c u
  · rename_i s u c k t hv h1 h2 h
    exact (ev3 s u c k t h1 h2 h).1
  · rename_i s u c k t hv h1 h2 h
    exact (ev3 s u c k t h1 h2 h).2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
