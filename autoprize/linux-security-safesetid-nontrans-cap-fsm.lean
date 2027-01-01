/-
  AutoPrize (autoprize.org), problem linux-security-safesetid-nontrans-cap-fsm
  Accepted 2026-12-31, proof id 60083, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findTask_mem (k : Nat) (l : List TaskCred) (e : TaskCred) (h : findTask k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_none (k : Nat) (l : List TaskCred) (h : findTask k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_isNone (k : Nat) (l : List TaskCred) (h : (findTask k l).isSome = false) : findTask k l = none := by
  induction l <;> first | grind [findTask, Option.isSome] | grind (splits := 20) [findTask, Option.isSome, Option.isSome]
theorem updateTask_mem (k : Nat) (fn : TaskCred → TaskCred) (l : List TaskCred) (x : TaskCred) (h : x ∈ updateTask k fn l) : x ∈ l ∨ ∃ e, findTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findTask, updateTask] | grind (splits := 20) [findTask, updateTask, Option.isSome]
theorem updateTask_same (k : Nat) (fn : TaskCred → TaskCred) (l : List TaskCred) (hf : ∀ e, (fn e).tid = e.tid) : findTask k (updateTask k fn l) = (findTask k l).map fn := by
  induction l <;> first | grind [findTask, updateTask] | grind (splits := 20) [findTask, updateTask, Option.isSome]
theorem updateTask_other (k j : Nat) (fn : TaskCred → TaskCred) (l : List TaskCred) (hf : ∀ e, (fn e).tid = e.tid) (h : j ≠ k) : findTask j (updateTask k fn l) = findTask j l := by
  induction l <;> first | grind [findTask, updateTask] | grind (splits := 20) [findTask, updateTask, Option.isSome]
theorem updateTask_length (k : Nat) (fn : TaskCred → TaskCred) (l : List TaskCred) : (updateTask k fn l).length = l.length := by
  induction l <;> first | grind [updateTask] | grind (splits := 20) [updateTask, Option.isSome]
theorem findTask_gs (tid : Nat) (l : List TaskCred) (x : TaskCred) (h : findTask tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_gn (tid : Nat) (l : List TaskCred) (h : findTask tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem noDupTasks_n_hh (l : List TaskCred) : (noDupTasks l) ↔ (l.map (·.tid)).Nodup := by
  induction l with
  | nil => simp [noDupTasks]
  | cons a0 t ih => simp only [noDupTasks, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupTasks_ap_id (a : TaskCred) (l : List TaskCred) (h : noDupTasks l) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : noDupTasks (l ++ [a]) := by
  rw [noDupTasks_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateTask_tid_s_hh (tid : Nat) (f : TaskCred → TaskCred) (l : List TaskCred) (hf_f : ∀ x, (f x).tid = x.tid) : ((updateTask tid f l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [updateTask]
  | cons a0 t ih =>
    simp only [updateTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupTasks_updateTask_id (tid : Nat) (f : TaskCred → TaskCred) (l : List TaskCred) (hf_f : ∀ x, (f x).tid = x.tid) (h : noDupTasks l) : noDupTasks (updateTask tid f l) := by
  rw [noDupTasks_n_hh] at h ⊢; exact h.sublist (updateTask_tid_s_hh tid f l hf_f)
theorem um (k : Nat) (f : TaskCred → TaskCred) (hf : ∀ x, (f x).tid = x.tid) (l : List TaskCred) (x : TaskCred) (h : x ∈ updateTask k f l) : ∃ y ∈ l, x.tid = y.tid := by
  induction l with
  | nil => simp [updateTask] at h
  | cons a t ih =>
    simp only [updateTask] at h; split at h <;> rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, by simp, hf a⟩
    · exact ⟨x, by simp [h], rfl⟩
    · exact ⟨x, by simp, rfl⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, by simp [h1], h2⟩
--nohint um
theorem nu (k : Nat) (f : TaskCred → TaskCred) (l : List TaskCred) (hf : ∀ x, (f x).tid = x.tid) (h : noDupTasks l) : noDupTasks (updateTask k f l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    simp only [updateTask]; split
    · exact ⟨fun x hx => by rw [hf]; exact h.1 x hx, h.2⟩
    · exact ⟨fun x hx => by obtain ⟨y, h1, h2⟩ := um k f hf t x hx; rw [h2]; exact h.1 y h1, ih h.2⟩
theorem foz (j k : Nat) (f : TaskCred → TaskCred) (hf : ∀ x, (f x).tid = x.tid) (l : List TaskCred) (h : j ≠ k) : findTask j (updateTask k f l) = findTask j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateTask]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.tid == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findTask, hf, if_neg z]
                   · simp only [findTask, ih]
theorem fqz (k : Nat) (f : TaskCred → TaskCred) (hf : ∀ x, (f x).tid = x.tid) (l : List TaskCred) (e : TaskCred) (h : findTask k l = some e) : findTask k (updateTask k f l) = some (f e) := by
  induction l with
  | nil => simp [findTask] at h
  | cons a t ih => simp only [findTask] at h; simp only [updateTask]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findTask, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findTask, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem su (s : SafeSetIdState) (k n : Nat) (t : TaskCred) (h : findTask k s.tasks = some t) (hc : t.hasCapSetuid = true) (hr : s.uidRules.contains (t.uid, n) = true) : findTask k (stepSafeSetId s (.setUid k n)).tasks = some { t with uid := n } ∧ (stepSafeSetId s (.setUid k n)).uidRules = s.uidRules := by
  have z := fqz k (fun x => { x with uid := n }) (fun _ => rfl) _ _ h
  have w : (t.hasCapSetuid && s.uidRules.contains (t.uid, n)) = true := by rw [hc, hr]; rfl
  simp only [stepSafeSetId, h]; split
  · rename_i c; simp only [beq_iff_eq] at c; subst c; exact ⟨h, rfl⟩
  · (repeat' split) <;> first | exact ⟨z, rfl⟩ | (exfalso; simp_all; done)
--nohint su

theorem step_ok (s : SafeSetIdState) (op : SafeSetIdOp) (h : ValidSafeSetId s) : ValidSafeSetId (stepSafeSetId s op) := by
  simp only [ValidSafeSetId] at h
  cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSafeSetId]); (repeat' apply And.intro) <;> first | omega | grind [ValidSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu] | grind (splits := 20) [ValidSafeSetId, Option.isSome, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]) | ((skip) <;> grind [ValidSafeSetId, Option.isSome, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]) | (simp_all [Option.isSome]; grind [findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]) | grind (splits := 25) (ematch := 10) [ValidSafeSetId, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]))
theorem run_ok (ops : List SafeSetIdOp) : ∀ s, ValidSafeSetId s → ValidSafeSetId (runSafeSetId s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSafeSetId (initSafeSetId ) := by
  first | (simp [ValidSafeSetId, initSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]; done) | grind [ValidSafeSetId, initSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu] | (simp [ValidSafeSetId, initSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]; omega)
theorem reach_ok  (ops : List SafeSetIdOp) : ValidSafeSetId (runSafeSetId (initSafeSetId ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSafeSetId (initSafeSetId ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSafeSetId, initSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]; done) | grind [ValidSafeSetId, initSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu] | (simp [ValidSafeSetId, initSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]; omega))
  · (simp_all [findTask, updateTask, noDupTasks, noDupRules, idConstrained, initSafeSetId, stepSafeSetId, runSafeSetId, ValidSafeSetId, safesetidWitnessTrace, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]; done)
  · (simp_all [findTask, updateTask, noDupTasks, noDupRules, idConstrained, initSafeSetId, stepSafeSetId, runSafeSetId, ValidSafeSetId, safesetidWitnessTrace, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]; done)
  · (simp_all [findTask, updateTask, noDupTasks, noDupRules, idConstrained, initSafeSetId, stepSafeSetId, runSafeSetId, ValidSafeSetId, safesetidWitnessTrace, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]; done)
  · (simp_all [findTask, updateTask, noDupTasks, noDupRules, idConstrained, initSafeSetId, stepSafeSetId, runSafeSetId, ValidSafeSetId, safesetidWitnessTrace, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]; done)
  · grind [ValidSafeSetId, stepSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]
  · grind [ValidSafeSetId, stepSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]
  · rename_i s k t m d h h1 h2 h3 h4 h5 h6
    obtain ⟨a, b⟩ := su s k m t h1 h2 h3
    have q := su (stepSafeSetId s (.setUid k m)) k d _ a h2 (by rw [b]; exact h4)
    exact ⟨_, q.1, rfl⟩
  · (simp_all [findTask, updateTask, noDupTasks, noDupRules, idConstrained, initSafeSetId, stepSafeSetId, runSafeSetId, ValidSafeSetId, safesetidWitnessTrace, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]; done)
  · grind [ValidSafeSetId, stepSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]
  · grind [ValidSafeSetId, stepSafeSetId, findTask, updateTask, noDupTasks, noDupRules, idConstrained, findTask_mem, findTask_none, findTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, findTask_gs, findTask_gn, noDupTasks_ap_id, noDupTasks_updateTask_id, nu]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
