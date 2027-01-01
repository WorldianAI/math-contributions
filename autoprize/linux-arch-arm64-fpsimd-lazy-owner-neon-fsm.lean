/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-fpsimd-lazy-owner-neon-fsm
  Accepted 2026-12-31, proof id 59949, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findCpu_mem (k : Nat) (l : List CpuFp) (e : CpuFp) (h : findCpu k l = some e) : e ∈ l ∧ e.cpuId = k := by
  induction l <;> first | grind [findCpu] | grind (splits := 20) [findCpu, Option.isSome]
theorem findCpu_none (k : Nat) (l : List CpuFp) (h : findCpu k l = none) : ∀ e ∈ l, e.cpuId ≠ k := by
  induction l <;> first | grind [findCpu] | grind (splits := 20) [findCpu, Option.isSome]
theorem findCpu_isNone (k : Nat) (l : List CpuFp) (h : (findCpu k l).isSome = false) : findCpu k l = none := by
  induction l <;> first | grind [findCpu, Option.isSome] | grind (splits := 20) [findCpu, Option.isSome, Option.isSome]
theorem findCpu_uniq (l : List CpuFp) (e : CpuFp) (hn : NoDupCpuId l) (h : e ∈ l) : findCpu e.cpuId l = some e := by
  induction l <;> first | grind [findCpu, NoDupCpuId] | grind (splits := 20) [findCpu, NoDupCpuId, Option.isSome]
theorem updateCpu_mem (k : Nat) (fn : CpuFp → CpuFp) (l : List CpuFp) (x : CpuFp) (h : x ∈ updateCpu k fn l) : x ∈ l ∨ ∃ e, findCpu k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findCpu, updateCpu] | grind (splits := 20) [findCpu, updateCpu, Option.isSome]
theorem updateCpu_same (k : Nat) (fn : CpuFp → CpuFp) (l : List CpuFp) (hf : ∀ e, (fn e).cpuId = e.cpuId) : findCpu k (updateCpu k fn l) = (findCpu k l).map fn := by
  induction l <;> first | grind [findCpu, updateCpu] | grind (splits := 20) [findCpu, updateCpu, Option.isSome]
theorem updateCpu_other (k j : Nat) (fn : CpuFp → CpuFp) (l : List CpuFp) (hf : ∀ e, (fn e).cpuId = e.cpuId) (h : j ≠ k) : findCpu j (updateCpu k fn l) = findCpu j l := by
  induction l <;> first | grind [findCpu, updateCpu] | grind (splits := 20) [findCpu, updateCpu, Option.isSome]
theorem updateCpu_memk (k : Nat) (fn : CpuFp → CpuFp) (l : List CpuFp) (x : CpuFp) (hf : ∀ e, (fn e).cpuId = e.cpuId) (hn : NoDupCpuId l) (h : x ∈ updateCpu k fn l) : (x ∈ l ∧ x.cpuId ≠ k) ∨ ∃ e, findCpu k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findCpu, updateCpu, NoDupCpuId, updateCpu_mem, findCpu_mem] | grind (splits := 20) [findCpu, updateCpu, NoDupCpuId, updateCpu_mem, findCpu_mem, Option.isSome]
theorem countInKernelNeon_updateCpu (k : Nat) (fn : CpuFp → CpuFp) (l : List CpuFp) (e : CpuFp) (h : findCpu k l = some e) : countInKernelNeon (updateCpu k fn l) + ((if e.inKernelNeon then 1 else 0)) = countInKernelNeon l + ((if (fn e).inKernelNeon then 1 else 0)) := by
  induction l <;> first | grind [findCpu, updateCpu, countInKernelNeon] | grind (splits := 20) [findCpu, updateCpu, countInKernelNeon, Option.isSome]
theorem countInKernelNeon_findCpu_le (k : Nat) (l : List CpuFp) (e : CpuFp) (h : findCpu k l = some e) : ((if e.inKernelNeon then 1 else 0)) ≤ countInKernelNeon l := by
  induction l <;> first | grind [findCpu, countInKernelNeon] | grind (splits := 20) [findCpu, countInKernelNeon, Option.isSome]
theorem findTask_mem (k : Nat) (l : List TaskFp) (e : TaskFp) (h : findTask k l = some e) : e ∈ l ∧ e.taskId = k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_none (k : Nat) (l : List TaskFp) (h : findTask k l = none) : ∀ e ∈ l, e.taskId ≠ k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_isNone (k : Nat) (l : List TaskFp) (h : (findTask k l).isSome = false) : findTask k l = none := by
  induction l <;> first | grind [findTask, Option.isSome] | grind (splits := 20) [findTask, Option.isSome, Option.isSome]
theorem findTask_uniq (l : List TaskFp) (e : TaskFp) (hn : NoDupTaskId l) (h : e ∈ l) : findTask e.taskId l = some e := by
  induction l <;> first | grind [findTask, NoDupTaskId] | grind (splits := 20) [findTask, NoDupTaskId, Option.isSome]
theorem updateTask_mem (k : Nat) (fn : TaskFp → TaskFp) (l : List TaskFp) (x : TaskFp) (h : x ∈ updateTask k fn l) : x ∈ l ∨ ∃ e, findTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findTask, updateTask] | grind (splits := 20) [findTask, updateTask, Option.isSome]
theorem updateTask_same (k : Nat) (fn : TaskFp → TaskFp) (l : List TaskFp) (hf : ∀ e, (fn e).taskId = e.taskId) : findTask k (updateTask k fn l) = (findTask k l).map fn := by
  induction l <;> first | grind [findTask, updateTask] | grind (splits := 20) [findTask, updateTask, Option.isSome]
theorem updateTask_other (k j : Nat) (fn : TaskFp → TaskFp) (l : List TaskFp) (hf : ∀ e, (fn e).taskId = e.taskId) (h : j ≠ k) : findTask j (updateTask k fn l) = findTask j l := by
  induction l <;> first | grind [findTask, updateTask] | grind (splits := 20) [findTask, updateTask, Option.isSome]
theorem updateTask_memk (k : Nat) (fn : TaskFp → TaskFp) (l : List TaskFp) (x : TaskFp) (hf : ∀ e, (fn e).taskId = e.taskId) (hn : NoDupTaskId l) (h : x ∈ updateTask k fn l) : (x ∈ l ∧ x.taskId ≠ k) ∨ ∃ e, findTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findTask, updateTask, NoDupTaskId, updateTask_mem, findTask_mem] | grind (splits := 20) [findTask, updateTask, NoDupTaskId, updateTask_mem, findTask_mem, Option.isSome]
theorem updateCpu_length (k : Nat) (fn : CpuFp → CpuFp) (l : List CpuFp) : (updateCpu k fn l).length = l.length := by
  induction l <;> first | grind [updateCpu] | grind (splits := 20) [updateCpu, Option.isSome]
theorem NoDupCpuId_updateCpu (k : Nat) (fn : CpuFp → CpuFp) (l : List CpuFp) (hf : ∀ e, (fn e).cpuId = e.cpuId) (h : NoDupCpuId l) : NoDupCpuId (updateCpu k fn l) := by
  induction l <;> first | grind [updateCpu, NoDupCpuId, findCpu_mem, updateCpu_mem] | grind (splits := 20) [updateCpu, NoDupCpuId, findCpu_mem, updateCpu_mem, Option.isSome]
theorem updateTask_length (k : Nat) (fn : TaskFp → TaskFp) (l : List TaskFp) : (updateTask k fn l).length = l.length := by
  induction l <;> first | grind [updateTask] | grind (splits := 20) [updateTask, Option.isSome]
theorem NoDupTaskId_updateTask (k : Nat) (fn : TaskFp → TaskFp) (l : List TaskFp) (hf : ∀ e, (fn e).taskId = e.taskId) (h : NoDupTaskId l) : NoDupTaskId (updateTask k fn l) := by
  induction l <;> first | grind [updateTask, NoDupTaskId, findTask_mem, updateTask_mem] | grind (splits := 20) [updateTask, NoDupTaskId, findTask_mem, updateTask_mem, Option.isSome]
theorem countInKernelNeon_append (l m : List CpuFp) : countInKernelNeon (l ++ m) = countInKernelNeon l + countInKernelNeon m := by
  induction l <;> first | grind [countInKernelNeon] | grind (splits := 20) [countInKernelNeon, Option.isSome]
theorem NoDupCpuId_append (l : List CpuFp) (a : CpuFp) (h : NoDupCpuId l) (h2 : ∀ x ∈ l, x.cpuId ≠ a.cpuId) : NoDupCpuId (l ++ [a]) := by
  induction l <;> first | grind [NoDupCpuId] | grind (splits := 20) [NoDupCpuId, Option.isSome]
theorem NoDupTaskId_append (l : List TaskFp) (a : TaskFp) (h : NoDupTaskId l) (h2 : ∀ x ∈ l, x.taskId ≠ a.taskId) : NoDupTaskId (l ++ [a]) := by
  induction l <;> first | grind [NoDupTaskId] | grind (splits := 20) [NoDupTaskId, Option.isSome]
theorem clearTaskFromCpus_len_le (tid : Nat) (l : List CpuFp) : (clearTaskFromCpus tid l).length ≤ l.length := by
  induction l <;> first | grind [clearTaskFromCpus] | grind (splits := 20) [clearTaskFromCpus, Option.isSome]
theorem clearTaskFromCpus_len_eq (tid : Nat) (l : List CpuFp) : (clearTaskFromCpus tid l).length = l.length := by
  induction l <;> first | grind [clearTaskFromCpus] | grind (splits := 20) [clearTaskFromCpus, Option.isSome]
theorem countInKernelNeon_clearTaskFromCpus_eq (tid : Nat) (l : List CpuFp) : countInKernelNeon (clearTaskFromCpus tid l) = countInKernelNeon l := by
  induction l <;> first | grind [clearTaskFromCpus, countInKernelNeon] | grind (splits := 20) [clearTaskFromCpus, countInKernelNeon, Option.isSome]
theorem countInKernelNeon_clearTaskFromCpus_le (tid : Nat) (l : List CpuFp) : countInKernelNeon (clearTaskFromCpus tid l) ≤ countInKernelNeon l := by
  induction l <;> first | grind [clearTaskFromCpus, countInKernelNeon] | grind (splits := 20) [clearTaskFromCpus, countInKernelNeon, Option.isSome]
theorem clearTaskFromCpus_key (tid : Nat) (l : List CpuFp) (x : CpuFp) (h : x ∈ clearTaskFromCpus tid l) : ∃ y ∈ l, y.cpuId = x.cpuId := by
  induction l <;> first | grind [clearTaskFromCpus] | grind (splits := 20) [clearTaskFromCpus, Option.isSome]
theorem NoDupCpuId_clearTaskFromCpus_p (tid : Nat) (l : List CpuFp) (h : NoDupCpuId l) : NoDupCpuId (clearTaskFromCpus tid l) := by
  induction l <;> first | grind [clearTaskFromCpus, NoDupCpuId, clearTaskFromCpus_key] | grind (splits := 20) [clearTaskFromCpus, NoDupCpuId, clearTaskFromCpus_key, Option.isSome]
theorem NoDupCpuId_cat_cpuId (l m : List CpuFp) : NoDupCpuId (l ++ m) ↔ NoDupCpuId l ∧ NoDupCpuId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.cpuId ≠ y.cpuId := by
  induction l <;> first | grind [NoDupCpuId] | grind (splits := 20) [NoDupCpuId, Option.isSome]
theorem NoDupTaskId_cat_taskId (l m : List TaskFp) : NoDupTaskId (l ++ m) ↔ NoDupTaskId l ∧ NoDupTaskId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.taskId ≠ y.taskId := by
  induction l <;> first | grind [NoDupTaskId] | grind (splits := 20) [NoDupTaskId, Option.isSome]
theorem findCpu_gs (cid : Nat) (l : List CpuFp) (x : CpuFp) (h : findCpu cid l = some x) : x ∈ l ∧ (x.cpuId == cid) := by
  induction l <;> first | grind [findCpu] | grind (splits := 20) [findCpu, Option.isSome]
theorem findCpu_gn (cid : Nat) (l : List CpuFp) (h : findCpu cid l = none) : ∀ x ∈ l, ¬(x.cpuId == cid) := by
  induction l <;> first | grind [findCpu] | grind (splits := 20) [findCpu, Option.isSome]
theorem findTask_gs (tid : Nat) (l : List TaskFp) (x : TaskFp) (h : findTask tid l = some x) : x ∈ l ∧ (x.taskId == tid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_gn (tid : Nat) (l : List TaskFp) (h : findTask tid l = none) : ∀ x ∈ l, ¬(x.taskId == tid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem countInKernelNeon_app_add  (l m : List CpuFp) : countInKernelNeon  (l ++ m) = countInKernelNeon  l + countInKernelNeon  m := by
  induction l <;> first | grind [countInKernelNeon] | grind (splits := 20) [countInKernelNeon, Option.isSome]
theorem NoDupCpuId_n_hh (l : List CpuFp) : (NoDupCpuId l) ↔ (l.map (·.cpuId)).Nodup := by
  induction l with
  | nil => simp [NoDupCpuId]
  | cons a0 t ih => simp only [NoDupCpuId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupTaskId_n_hh (l : List TaskFp) : (NoDupTaskId l) ↔ (l.map (·.taskId)).Nodup := by
  induction l with
  | nil => simp [NoDupTaskId]
  | cons a0 t ih => simp only [NoDupTaskId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupCpuId_ap_id (a : CpuFp) (l : List CpuFp) (h : NoDupCpuId l) (h2 : ∀ x ∈ l, x.cpuId ≠ a.cpuId) : NoDupCpuId (l ++ [a]) := by
  rw [NoDupCpuId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateCpu_cpuId_s_hh (cid : Nat) (f : CpuFp → CpuFp) (l : List CpuFp) (hf_f : ∀ x, (f x).cpuId = x.cpuId) : ((updateCpu cid f l).map (·.cpuId)).Sublist (l.map (·.cpuId)) := by
  induction l with
  | nil => simp [updateCpu]
  | cons a0 t ih =>
    simp only [updateCpu, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupCpuId_updateCpu_id (cid : Nat) (f : CpuFp → CpuFp) (l : List CpuFp) (hf_f : ∀ x, (f x).cpuId = x.cpuId) (h : NoDupCpuId l) : NoDupCpuId (updateCpu cid f l) := by
  rw [NoDupCpuId_n_hh] at h ⊢; exact h.sublist (updateCpu_cpuId_s_hh cid f l hf_f)
theorem clearTaskFromCpus_cpuId_s_hh (tid : Nat) (l : List CpuFp) : ((clearTaskFromCpus tid l).map (·.cpuId)).Sublist (l.map (·.cpuId)) := by
  induction l with
  | nil => simp [clearTaskFromCpus]
  | cons a0 t ih =>
    simp only [clearTaskFromCpus, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupCpuId_clearTaskFromCpus_id (tid : Nat) (l : List CpuFp) (h : NoDupCpuId l) : NoDupCpuId (clearTaskFromCpus tid l) := by
  rw [NoDupCpuId_n_hh] at h ⊢; exact h.sublist (clearTaskFromCpus_cpuId_s_hh tid l)
theorem NoDupTaskId_ap_id (a : TaskFp) (l : List TaskFp) (h : NoDupTaskId l) (h2 : ∀ x ∈ l, x.taskId ≠ a.taskId) : NoDupTaskId (l ++ [a]) := by
  rw [NoDupTaskId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateTask_taskId_s_hh (tid : Nat) (f : TaskFp → TaskFp) (l : List TaskFp) (hf_f : ∀ x, (f x).taskId = x.taskId) : ((updateTask tid f l).map (·.taskId)).Sublist (l.map (·.taskId)) := by
  induction l with
  | nil => simp [updateTask]
  | cons a0 t ih =>
    simp only [updateTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupTaskId_updateTask_id (tid : Nat) (f : TaskFp → TaskFp) (l : List TaskFp) (hf_f : ∀ x, (f x).taskId = x.taskId) (h : NoDupTaskId l) : NoDupTaskId (updateTask tid f l) := by
  rw [NoDupTaskId_n_hh] at h ⊢; exact h.sublist (updateTask_taskId_s_hh tid f l hf_f)
theorem countInKernelNeon_findCpu_fle  (k0 : Nat) (l0 : List CpuFp) (e0 : CpuFp) (h : findCpu k0 l0 = some e0) : (if e0.inKernelNeon then 1 else 0) ≤ countInKernelNeon l0 := by
  induction l0 with
  | nil => simp [findCpu] at h
  | cons a0 t0 ih =>
    simp only [findCpu] at h; split at h
    · cases h; simp only [countInKernelNeon]; omega
    · have := ih h; simp only [countInKernelNeon]; omega
--w144
theorem fcp (k : Nat) (l : List CpuFp) (c : CpuFp) (h : findCpu k l = some c) : c ∈ l ∧ c.cpuId = k := by
  induction l with
  | nil => simp [findCpu] at h
  | cons a t ih => simp only [findCpu] at h; split at h
                   · rename_i d; simp at d; cases h; exact ⟨by simp, d⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem ftk (k : Nat) (l : List TaskFp) : ((findTask k l).isNone = true → ∀ x ∈ l, x.taskId ≠ k) ∧ ∀ c, findTask k l = some c → c ∈ l ∧ c.taskId = k := by
  induction l with
  | nil => simp [findTask]
  | cons a t ih => simp only [findTask]; split
                   · rename_i d; simp at d; exact ⟨by simp, fun c h => by cases h; exact ⟨by simp, d⟩⟩
                   · rename_i d; simp at d; exact ⟨fun h x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact d) (ih.1 h x), fun c h => ⟨by simp [(ih.2 c h).1], (ih.2 c h).2⟩⟩
theorem ucm (k : Nat) (f : CpuFp → CpuFp) (l : List CpuFp) (hn : NoDupCpuId l) : updateCpu k f l = l.map (fun x => if x.cpuId = k then f x else x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateCpu, List.map_cons]; split
                   · rename_i c; simp at c; rw [if_pos c]; congr 1; symm; rw [List.map_congr_left (g := id)]
                     · simp
                     · intro x hx; exact if_neg (fun e => hn.1 x hx (c.trans e.symm))
                   · rename_i c; simp at c; rw [if_neg c, ih hn.2]
theorem utm (k : Nat) (f : TaskFp → TaskFp) (l : List TaskFp) (hn : NoDupTaskId l) : updateTask k f l = l.map (fun x => if x.taskId = k then f x else x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateTask, List.map_cons]; split
                   · rename_i c; simp at c; rw [if_pos c]; congr 1; symm; rw [List.map_congr_left (g := id)]
                     · simp
                     · intro x hx; exact if_neg (fun e => hn.1 x hx (c.trans e.symm))
                   · rename_i c; simp at c; rw [if_neg c, ih hn.2]
theorem clm (k : Nat) (l : List CpuFp) : clearTaskFromCpus k l = l.map (fun x => if x.ownerTask = some k then { x with ownerTask := none } else x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [clearTaskFromCpus, ih]
theorem mom (o : Option Nat) (l : List TaskFp) (hn : NoDupTaskId l) : markOwnerForeign o l = l.map (fun x => if o = some x.taskId then { x with foreignFpState := true } else x) := by
  cases o with
  | none => simp [markOwnerForeign]
  | some k => simp only [markOwnerForeign]; rw [utm _ _ _ hn]; congr 1; funext x; simp [eq_comm]
theorem ncm (f : CpuFp → CpuFp) (hf : ∀ x, (f x).cpuId = x.cpuId) (l : List CpuFp) (h : NoDupCpuId l) : NoDupCpuId (l.map f) := by
  induction l with
  | nil => trivial
  | cons a t ih => refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; rw [← y2, hf, hf]; exact h.1 y y1
theorem ntm (f : TaskFp → TaskFp) (hf : ∀ x, (f x).taskId = x.taskId) (l : List TaskFp) (h : NoDupTaskId l) : NoDupTaskId (l.map f) := by
  induction l with
  | nil => trivial
  | cons a t ih => refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; rw [← y2, hf, hf]; exact h.1 y y1
theorem uqc (l : List CpuFp) (h : NoDupCpuId l) (x y : CpuFp) (hx : x ∈ l) (hy : y ∈ l) (e : x.cpuId = y.cpuId) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih => rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with r | r
                   · rw [g, r]
                   · rw [g] at e; exact absurd e (h.1 y r)
                   · rw [r] at e; exact absurd e.symm (h.1 x g)
                   · exact ih h.2 g r
def nk (x : CpuFp) : Nat := if x.inKernelNeon then 1 else 0
theorem cnm (f : CpuFp → CpuFp) (l : List CpuFp) (h : ∀ x ∈ l, nk (f x) = nk x) : countInKernelNeon (l.map f) = countInKernelNeon l := by
  induction l with
  | nil => rfl
  | cons a t ih => have := h a (by simp); simp only [nk] at this; simp only [List.map_cons, countInKernelNeon, this, ih (fun x hx => h x (by simp [hx]))]
theorem cnu (k : Nat) (f : CpuFp → CpuFp) (l : List CpuFp) (hn : NoDupCpuId l) (c : CpuFp) (hc : c ∈ l) (hk : c.cpuId = k) : countInKernelNeon (l.map (fun x => if x.cpuId = k then f x else x)) + nk c = countInKernelNeon l + nk (f c) := by
  induction l with
  | nil => simp at hc
  | cons a t ih => simp only [List.map_cons]; by_cases e : a.cpuId = k
                   · have : c = a := uqc _ hn _ _ hc (by simp) (hk.trans e.symm); subst this; rw [if_pos e]; simp only [countInKernelNeon]
                     rw [cnm _ t (fun x hx => by rw [if_neg (fun z => hn.1 x hx (e.trans z.symm))])]; simp only [nk]; omega
                   · rw [if_neg e]; simp only [countInKernelNeon]; have := ih hn.2 ((List.mem_cons.1 hc).resolve_left (fun z => e (z ▸ hk))); omega
theorem co (l : List CpuFp) (ts : List TaskFp) (nb ne : Nat) (s : FpsimdState) (h : ValidFpsimd s) (c : CpuFp) (hc : c ∈ s.cpus) (n : Bool) (h0 : c.inKernelNeon = true → n = true ∨ c.ownerTask = none) (hl : l = s.cpus.map (fun x => if x.cpuId = c.cpuId then { x with ownerTask := none, inKernelNeon := n } else x)) (ht : ts = s.tasks.map (fun x => if c.ownerTask = some x.taskId then { x with foreignFpState := true } else x)) (hb : nb = ne + countInKernelNeon l) (a b r : Nat) : ValidFpsimd ⟨l, ts, a, b, nb, ne, r⟩ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; have U := uqc _ b1; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hb⟩ <;> dsimp only <;> subst hl <;> subst ht
  · exact ncm _ (fun x => by split <;> rfl) _ b1
  · exact ntm _ (fun x => by split <;> rfl) _ b2
  · intro x hx e; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; subst y2; by_cases z : y.cpuId = c.cpuId
    · rw [if_pos z]
    · rw [if_neg z] at e ⊢; exact b3 y y1 e
  · intro t hx e; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; subst y2; split at e
    · cases e
    · rename_i z; obtain ⟨x, x1, x2, x3, x4⟩ := b4 y y1 e; rw [if_neg z]
      have w : x.cpuId ≠ c.cpuId := fun q => z (by rw [← U x c x1 hc q]; exact x3)
      exact ⟨x, List.mem_map.2 ⟨x, x1, if_neg w⟩, x2, x3, x4⟩
  · intro x k hx e; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; subst y2; split at e
    · cases e
    · rename_i z; obtain ⟨t, t1, t2, t3, t4⟩ := b5 y k y1 e; rw [if_neg z]
      exact ⟨t, List.mem_map.2 ⟨t, t1, if_neg (fun q => z (b6 y c k y1 hc e (by rw [q, t2])))⟩, t2, t3, t4⟩
  · intro x1 x2 k h1 h2 e1 e2; obtain ⟨y1, p1, q1⟩ := List.mem_map.1 h1; obtain ⟨y2, p2, q2⟩ := List.mem_map.1 h2; subst q1; subst q2
    split at e1
    · cases e1
    · split at e2
      · cases e2
      · rename_i z1 z2; rw [if_neg z1, if_neg z2]; exact b6 _ _ k p1 p2 e1 e2
theorem step_ok (s : FpsimdState) (op : FpsimdOp) (h : ValidFpsimd s) : ValidFpsimd (stepFpsimd s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; have U := uqc _ b1
  cases op with
  | addTask k => simp only [stepFpsimd]; split
                 · rename_i c; have q := (ftk _ _).1 c
                   have na : ∀ l : List TaskFp, NoDupTaskId l → (∀ x ∈ l, x.taskId ≠ k) → NoDupTaskId (l ++ [{ taskId := k, lastCpu := none, foreignFpState := true }]) := by
                     intro l; induction l with
                     | nil => intro _ _; exact ⟨by simp, trivial⟩
                     | cons a t ih => intro h1 h2; refine ⟨fun x hx => ?_, ih h1.2 (fun x hx => h2 x (by simp [hx]))⟩; rcases List.mem_append.1 hx with g | g
                                      · exact h1.1 x g
                                      · simp at g; rw [g]; exact h2 a (by simp)
                   refine ⟨b1, na _ b2 q, b3, fun t ht e => ?_, fun x j hx e => ?_, b6, b7⟩
                   · rcases List.mem_append.1 ht with g | g
                     · exact b4 t g e
                     · simp at g; rw [g] at e; cases e
                   · obtain ⟨t, t1, t2⟩ := b5 x j hx e; exact ⟨t, List.mem_append_left _ t1, t2⟩
                 · exact hh
  | flushCpu k => simp only [stepFpsimd]; split
                  · rename_i c e; obtain ⟨c1, c2⟩ := fcp _ _ _ e; subst c2
                    have E : updateCpu c.cpuId (fun x => { x with ownerTask := none }) s.cpus = s.cpus.map (fun x => if x.cpuId = c.cpuId then { x with ownerTask := none, inKernelNeon := c.inKernelNeon } else x) := by
                      rw [ucm _ _ _ b1]; refine List.map_congr_left fun x hx => ?_; split
                      · rename_i z; rw [U x c hx c1 z]
                      · rfl
                    refine co _ _ _ _ s hh c c1 c.inKernelNeon Or.inl E (mom _ _ b2) ?_ _ _ _
                    rw [E, cnm _ _ (fun x hx => ?_)]
                    · exact b7
                    · split
                      · rename_i z; rw [U x c hx c1 z]; rfl
                      · rfl
                  · exact hh
  | kernelNeonBegin k => simp only [stepFpsimd]; split
                         · rename_i c e; obtain ⟨c1, c2⟩ := fcp _ _ _ e; subst c2; split
                           · rename_i d; simp at d
                             have E := ucm c.cpuId (fun x => { x with ownerTask := none, inKernelNeon := true }) _ b1
                             refine co _ _ _ _ s hh c c1 true (fun _ => Or.inl rfl) E (mom _ _ b2) ?_ _ _ _
                             rw [E]; have := cnu c.cpuId (fun x => { x with ownerTask := none, inKernelNeon := true }) _ b1 c c1 rfl; simp [nk, d] at this; omega
                           · exact hh
                         · exact hh
  | kernelNeonEnd k => simp only [stepFpsimd]; split
                       · rename_i c e; obtain ⟨c1, c2⟩ := fcp _ _ _ e; subst c2; split
                         · rename_i d
                           have E : updateCpu c.cpuId (fun x => { x with inKernelNeon := false }) s.cpus = s.cpus.map (fun x => if x.cpuId = c.cpuId then { x with ownerTask := none, inKernelNeon := false } else x) := by
                             rw [ucm _ _ _ b1]; refine List.map_congr_left fun x hx => ?_; split
                             · rename_i z; rw [U x c hx c1 z, b3 c c1 d]
                             · rfl
                           refine co _ _ _ _ s hh c c1 false (fun _ => Or.inr (b3 c c1 d)) E (by simp [b3 c c1 d]) ?_ _ _ _
                           rw [E]; have := cnu c.cpuId (fun x => { x with ownerTask := none, inKernelNeon := false }) _ b1 c c1 rfl; simp [nk, d] at this; omega
                         · exact hh
                       · exact hh
  | bindTaskToCpu k j => simp only [stepFpsimd]; split
                         · rename_i c t0 e e'; obtain ⟨c1, c2⟩ := fcp _ _ _ e; subst c2; obtain ⟨t1, t2⟩ := (ftk _ _).2 _ e'; split
                           · rename_i d; simp at d
                             have M := mom c.ownerTask _ b2
                             have N1 : NoDupCpuId (clearTaskFromCpus k s.cpus) := by rw [clm]; exact ncm _ (fun x => by split <;> rfl) _ b1
                             have N2 : NoDupTaskId (markOwnerForeign c.ownerTask s.tasks) := by rw [M]; exact ntm _ (fun x => by split <;> rfl) _ b2
                             rw [ucm _ _ _ N1, utm _ _ _ N2, clm, M, List.map_map, List.map_map]
                             have F1 : ∀ x : CpuFp, x.cpuId = c.cpuId → ((fun x : CpuFp => if x.cpuId = c.cpuId then { x with ownerTask := some k } else x) ∘ (fun x : CpuFp => if x.ownerTask = some k then { x with ownerTask := none } else x)) x = { x with ownerTask := some k } := by
                               intro x z; simp only [Function.comp]; split <;> simp [z]
                             have F2 : ∀ x : CpuFp, x.cpuId ≠ c.cpuId → ((fun x : CpuFp => if x.cpuId = c.cpuId then { x with ownerTask := some k } else x) ∘ (fun x : CpuFp => if x.ownerTask = some k then { x with ownerTask := none } else x)) x = if x.ownerTask = some k then { x with ownerTask := none } else x := by
                               intro x z; simp only [Function.comp]; split <;> simp [z]
                             have G1 : ∀ x : TaskFp, x.taskId = k → ((fun x : TaskFp => if x.taskId = k then { x with lastCpu := some c.cpuId, foreignFpState := false } else x) ∘ (fun x : TaskFp => if c.ownerTask = some x.taskId then { x with foreignFpState := true } else x)) x = { x with lastCpu := some c.cpuId, foreignFpState := false } := by
                               intro x z; simp only [Function.comp]; split <;> simp [z]
                             have G2 : ∀ x : TaskFp, x.taskId ≠ k → ((fun x : TaskFp => if x.taskId = k then { x with lastCpu := some c.cpuId, foreignFpState := false } else x) ∘ (fun x : TaskFp => if c.ownerTask = some x.taskId then { x with foreignFpState := true } else x)) x = if c.ownerTask = some x.taskId then { x with foreignFpState := true } else x := by
                               intro x z; simp only [Function.comp]; split <;> simp [z]
                             generalize ((fun x : CpuFp => if x.cpuId = c.cpuId then { x with ownerTask := some k } else x) ∘ (fun x : CpuFp => if x.ownerTask = some k then { x with ownerTask := none } else x)) = F at F1 F2 ⊢
                             generalize ((fun x : TaskFp => if x.taskId = k then { x with lastCpu := some c.cpuId, foreignFpState := false } else x) ∘ (fun x : TaskFp => if c.ownerTask = some x.taskId then { x with foreignFpState := true } else x)) = G at G1 G2 ⊢
                             have Fi : ∀ x, (F x).cpuId = x.cpuId ∧ (F x).inKernelNeon = x.inKernelNeon := fun x => by
                               by_cases z : x.cpuId = c.cpuId
                               · rw [F1 x z]; exact ⟨rfl, rfl⟩
                               · rw [F2 x z]; split <;> exact ⟨rfl, rfl⟩
                             have Gi : ∀ x, (G x).taskId = x.taskId := fun x => by
                               by_cases z : x.taskId = k
                               · rw [G1 x z]
                               · rw [G2 x z]; split <;> rfl
                             refine ⟨ncm _ (fun x => (Fi x).1) _ b1, ntm _ Gi _ b2, ?_, ?_, ?_, ?_, ?_⟩
                             · intro x hx q; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; subst y2; rw [(Fi y).2] at q; by_cases z : y.cpuId = c.cpuId
                               · rw [U y c y1 c1 z, d] at q; cases q
                               · rw [F2 y z, b3 y y1 q]; simp [b3 y y1 q]
                             · intro t ht q; obtain ⟨y, y1, y2⟩ := List.mem_map.1 ht; subst y2; by_cases z : y.taskId = k
                               · rw [G1 y z]; exact ⟨F c, List.mem_map.2 ⟨c, c1, rfl⟩, by rw [(Fi c).1], by rw [F1 c rfl]; simp [z], by rw [(Fi c).2]; exact d⟩
                               · rw [G2 y z] at q ⊢; split at q
                                 · cases q
                                 · rename_i v; rw [if_neg v]; obtain ⟨x, x1, x2, x3, x4⟩ := b4 y y1 q
                                   have w : x.cpuId ≠ c.cpuId := fun q => v (by rw [← U x c x1 c1 q]; exact x3)
                                   exact ⟨F x, List.mem_map.2 ⟨x, x1, rfl⟩, by rw [(Fi x).1]; exact x2, by rw [F2 x w, if_neg (by rw [x3]; simpa using z)]; exact x3, by rw [(Fi x).2]; exact x4⟩
                             · intro x i hx q; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; subst y2; by_cases z : y.cpuId = c.cpuId
                               · rw [F1 y z] at q; cases q; exact ⟨G t0, List.mem_map.2 ⟨t0, t1, rfl⟩, by rw [Gi]; exact t2, by rw [G1 _ t2, (Fi y).1, z], by rw [G1 _ t2]⟩
                               · rw [F2 y z] at q; split at q
                                 · cases q
                                 · rename_i v; obtain ⟨t, s1, s2, s3, s4⟩ := b5 y i y1 q; have w : t.taskId ≠ k := fun e => v (by rw [q, ← s2, e])
                                   have u : ¬ c.ownerTask = some t.taskId := fun e => z (b6 y c i y1 c1 q (by rw [e, s2]))
                                   exact ⟨G t, List.mem_map.2 ⟨t, s1, rfl⟩, by rw [Gi]; exact s2, by rw [G2 _ w, if_neg u, (Fi y).1]; exact s3, by rw [G2 _ w, if_neg u]; exact s4⟩
                             · intro x1 x2 i h1 h2 e1 e2; obtain ⟨y1, p1, q1⟩ := List.mem_map.1 h1; obtain ⟨y2, p2, q2⟩ := List.mem_map.1 h2; subst q1; subst q2; rw [(Fi _).1, (Fi _).1]
                               by_cases z1 : y1.cpuId = c.cpuId <;> by_cases z2 : y2.cpuId = c.cpuId
                               · rw [z1, z2]
                               · rw [F1 _ z1] at e1; cases e1; rw [F2 _ z2] at e2; split at e2
                                 · cases e2
                                 · rename_i v; exact absurd e2 v
                               · rw [F1 _ z2] at e2; cases e2; rw [F2 _ z1] at e1; split at e1
                                 · cases e1
                                 · rename_i v; exact absurd e1 v
                               · rw [F2 _ z1] at e1; rw [F2 _ z2] at e2; split at e1
                                 · cases e1
                                 · split at e2
                                   · cases e2
                                   · exact b6 _ _ i p1 p2 e1 e2
                             · dsimp only; rw [cnm F _ (fun x _ => by simp only [nk, (Fi x).2])]; exact b7
                           · exact hh
                         · exact hh

--nohint fcp
--nohint ftk
--nohint ucm
--nohint utm
--nohint clm
--nohint mom
--nohint ncm
--nohint ntm
--nohint uqc
--nohint cnm
--nohint cnu
--nohint co
--nohint step_ok
theorem mkz : ∀ n, (∀ c ∈ mkCpus n, c.cpuId < n ∧ c.ownerTask = none ∧ c.inKernelNeon = false) ∧ NoDupCpuId (mkCpus n) ∧ countInKernelNeon (mkCpus n) = 0 := by
  have ap : ∀ (l : List CpuFp) (a : CpuFp), (∀ x ∈ l, x.cpuId ≠ a.cpuId) → NoDupCpuId l → NoDupCpuId (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; exact ⟨by simp, trivial⟩
    | cons b t ih => intro h1 h2; refine ⟨fun x hx => ?_, ih (fun x hx => h1 x (by simp [hx])) h2.2⟩
                     rcases List.mem_append.1 hx with g | g
                     · exact h2.1 x g
                     · simp at g; rw [g]; exact h1 b (by simp)
  have cz : ∀ l : List CpuFp, (∀ c ∈ l, c.inKernelNeon = false) → countInKernelNeon l = 0 := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons b t ih => intro h; simp [countInKernelNeon, h b (by simp), ih (fun x hx => h x (by simp [hx]))]
  intro n; have H : (∀ c ∈ mkCpus n, c.cpuId < n ∧ c.ownerTask = none ∧ c.inKernelNeon = false) ∧ NoDupCpuId (mkCpus n) := by
    induction n with
    | zero => exact ⟨by simp [mkCpus], trivial⟩
    | succ n ih => refine ⟨fun c hc => ?_, ap _ _ (fun x hx => Nat.ne_of_lt (ih.1 x hx).1) ih.2⟩
                   rcases List.mem_append.1 hc with g | g
                   · have := ih.1 c g; exact ⟨by omega, this.2⟩
                   · simp only [List.mem_singleton] at g; rw [g]; exact ⟨by simp, rfl, rfl⟩
  exact ⟨H.1, H.2, cz _ (fun c hc => (H.1 c hc).2.2)⟩
theorem iz (n : Nat) : ValidFpsimd (initFpsimd n) := by
  obtain ⟨p, q, r⟩ := mkz n
  exact ⟨q, trivial, fun c hc _ => (p c hc).2.1, fun t ht => (by simp [initFpsimd] at ht), fun c t hc h => (by rw [(p c hc).2.1] at h; cases h), fun c d t hc _ h => (by rw [(p c hc).2.1] at h; cases h), by simp only [initFpsimd]; omega⟩
--nohint mkz
--nohint iz


theorem run_ok (ops : List FpsimdOp) : ∀ s, ValidFpsimd s → ValidFpsimd (runFpsimd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List FpsimdOp) : ∀ s : FpsimdState, ValidFpsimd s → ValidFpsimd (runFpsimd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i c ops
    exact rz ops _ (iz c)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFpsimd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFpsimd]) <;> (repeat' split) <;> first | rfl | grind [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFpsimd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFpsimd]) <;> (repeat' split) <;> first | rfl | grind [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFpsimd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFpsimd]) <;> (repeat' split) <;> first | rfl | grind [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFpsimd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFpsimd]) <;> (repeat' split) <;> first | rfl | grind [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFpsimd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFpsimd]) <;> (repeat' split) <;> first | rfl | grind [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]))
  · grind [ValidFpsimd, stepFpsimd, mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]
  · grind [ValidFpsimd, stepFpsimd, mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]
  · grind [ValidFpsimd, stepFpsimd, mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]
  · grind [ValidFpsimd, stepFpsimd, mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]
  · (simp_all [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, initFpsimd, stepFpsimd, runFpsimd, ValidFpsimd, fpsimdWitnessTrace, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]; done)
  · grind [ValidFpsimd, stepFpsimd, mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]
  · (simp_all [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, initFpsimd, stepFpsimd, runFpsimd, ValidFpsimd, fpsimdWitnessTrace, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]; done)
  · (simp_all [mkCpus, findCpu, findTask, updateCpu, clearTaskFromCpus, updateTask, markOwnerForeign, countInKernelNeon, NoDupCpuId, NoDupTaskId, initFpsimd, stepFpsimd, runFpsimd, ValidFpsimd, fpsimdWitnessTrace, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_uniq, updateCpu_mem, updateCpu_same, updateCpu_other, updateCpu_memk, countInKernelNeon_updateCpu, countInKernelNeon_findCpu_le, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updateTask_mem, updateTask_same, updateTask_other, updateTask_memk, updateCpu_length, NoDupCpuId_updateCpu, updateTask_length, NoDupTaskId_updateTask, countInKernelNeon_append, NoDupCpuId_append, NoDupTaskId_append, clearTaskFromCpus_len_le, clearTaskFromCpus_len_eq, countInKernelNeon_clearTaskFromCpus_eq, countInKernelNeon_clearTaskFromCpus_le, clearTaskFromCpus_key, NoDupCpuId_clearTaskFromCpus_p, NoDupCpuId_cat_cpuId, NoDupTaskId_cat_taskId, findCpu_gs, findCpu_gn, findTask_gs, findTask_gn, countInKernelNeon_app_add, NoDupCpuId_ap_id, NoDupCpuId_updateCpu_id, NoDupCpuId_clearTaskFromCpus_id, NoDupTaskId_ap_id, NoDupTaskId_updateTask_id, countInKernelNeon_findCpu_fle]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
