/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-cpuidle-psci-osi-fsm
  Accepted 2026-12-31, proof id 59961, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findCpuSlot_mem (k : Nat) (l : List CpuSlot) (e : CpuSlot) (h : findCpuSlot k l = some e) : e ∈ l ∧ e.cpuId = k := by
  induction l <;> first | grind [findCpuSlot] | grind (splits := 20) [findCpuSlot, Option.isSome]
theorem findCpuSlot_none (k : Nat) (l : List CpuSlot) (h : findCpuSlot k l = none) : ∀ e ∈ l, e.cpuId ≠ k := by
  induction l <;> first | grind [findCpuSlot] | grind (splits := 20) [findCpuSlot, Option.isSome]
theorem findCpuSlot_isNone (k : Nat) (l : List CpuSlot) (h : (findCpuSlot k l).isSome = false) : findCpuSlot k l = none := by
  induction l <;> first | grind [findCpuSlot, Option.isSome] | grind (splits := 20) [findCpuSlot, Option.isSome, Option.isSome]
theorem findCpuSlot_uniq (l : List CpuSlot) (e : CpuSlot) (hn : NoDupCpuSlot l) (h : e ∈ l) : findCpuSlot e.cpuId l = some e := by
  induction l <;> first | grind [findCpuSlot, NoDupCpuSlot] | grind (splits := 20) [findCpuSlot, NoDupCpuSlot, Option.isSome]
theorem updateCpuSlot_mem (k : Nat) (fn : CpuSlot → CpuSlot) (l : List CpuSlot) (x : CpuSlot) (h : x ∈ updateCpuSlot k fn l) : x ∈ l ∨ ∃ e, findCpuSlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findCpuSlot, updateCpuSlot] | grind (splits := 20) [findCpuSlot, updateCpuSlot, Option.isSome]
theorem updateCpuSlot_same (k : Nat) (fn : CpuSlot → CpuSlot) (l : List CpuSlot) (hf : ∀ e, (fn e).cpuId = e.cpuId) : findCpuSlot k (updateCpuSlot k fn l) = (findCpuSlot k l).map fn := by
  induction l <;> first | grind [findCpuSlot, updateCpuSlot] | grind (splits := 20) [findCpuSlot, updateCpuSlot, Option.isSome]
theorem updateCpuSlot_other (k j : Nat) (fn : CpuSlot → CpuSlot) (l : List CpuSlot) (hf : ∀ e, (fn e).cpuId = e.cpuId) (h : j ≠ k) : findCpuSlot j (updateCpuSlot k fn l) = findCpuSlot j l := by
  induction l <;> first | grind [findCpuSlot, updateCpuSlot] | grind (splits := 20) [findCpuSlot, updateCpuSlot, Option.isSome]
theorem updateCpuSlot_memk (k : Nat) (fn : CpuSlot → CpuSlot) (l : List CpuSlot) (x : CpuSlot) (hf : ∀ e, (fn e).cpuId = e.cpuId) (hn : NoDupCpuSlot l) (h : x ∈ updateCpuSlot k fn l) : (x ∈ l ∧ x.cpuId ≠ k) ∨ ∃ e, findCpuSlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findCpuSlot, updateCpuSlot, NoDupCpuSlot, updateCpuSlot_mem, findCpuSlot_mem] | grind (splits := 20) [findCpuSlot, updateCpuSlot, NoDupCpuSlot, updateCpuSlot_mem, findCpuSlot_mem, Option.isSome]
theorem countOnline_updateCpuSlot (k : Nat) (fn : CpuSlot → CpuSlot) (l : List CpuSlot) (e : CpuSlot) (h : findCpuSlot k l = some e) : countOnline (updateCpuSlot k fn l) + ((if e.online then 1 else 0)) = countOnline l + ((if (fn e).online then 1 else 0)) := by
  induction l <;> first | grind [findCpuSlot, updateCpuSlot, countOnline] | grind (splits := 20) [findCpuSlot, updateCpuSlot, countOnline, Option.isSome]
theorem countOnlineIdle_updateCpuSlot (k : Nat) (fn : CpuSlot → CpuSlot) (l : List CpuSlot) (e : CpuSlot) (h : findCpuSlot k l = some e) : countOnlineIdle (updateCpuSlot k fn l) + ((if e.online && e.level != .running then 1 else 0)) = countOnlineIdle l + ((if (fn e).online && (fn e).level != .running then 1 else 0)) := by
  induction l <;> first | grind [findCpuSlot, updateCpuSlot, countOnlineIdle] | grind (splits := 20) [findCpuSlot, updateCpuSlot, countOnlineIdle, Option.isSome]
theorem countOnline_findCpuSlot_le (k : Nat) (l : List CpuSlot) (e : CpuSlot) (h : findCpuSlot k l = some e) : ((if e.online then 1 else 0)) ≤ countOnline l := by
  induction l <;> first | grind [findCpuSlot, countOnline] | grind (splits := 20) [findCpuSlot, countOnline, Option.isSome]
theorem countOnlineIdle_findCpuSlot_le (k : Nat) (l : List CpuSlot) (e : CpuSlot) (h : findCpuSlot k l = some e) : ((if e.online && e.level != .running then 1 else 0)) ≤ countOnlineIdle l := by
  induction l <;> first | grind [findCpuSlot, countOnlineIdle] | grind (splits := 20) [findCpuSlot, countOnlineIdle, Option.isSome]
theorem updateCpuSlot_length (k : Nat) (fn : CpuSlot → CpuSlot) (l : List CpuSlot) : (updateCpuSlot k fn l).length = l.length := by
  induction l <;> first | grind [updateCpuSlot] | grind (splits := 20) [updateCpuSlot, Option.isSome]
theorem NoDupCpuSlot_updateCpuSlot (k : Nat) (fn : CpuSlot → CpuSlot) (l : List CpuSlot) (hf : ∀ e, (fn e).cpuId = e.cpuId) (h : NoDupCpuSlot l) : NoDupCpuSlot (updateCpuSlot k fn l) := by
  induction l <;> first | grind [updateCpuSlot, NoDupCpuSlot, findCpuSlot_mem, updateCpuSlot_mem] | grind (splits := 20) [updateCpuSlot, NoDupCpuSlot, findCpuSlot_mem, updateCpuSlot_mem, Option.isSome]
theorem countOnline_append (l m : List CpuSlot) : countOnline (l ++ m) = countOnline l + countOnline m := by
  induction l <;> first | grind [countOnline] | grind (splits := 20) [countOnline, Option.isSome]
theorem countOnlineIdle_append (l m : List CpuSlot) : countOnlineIdle (l ++ m) = countOnlineIdle l + countOnlineIdle m := by
  induction l <;> first | grind [countOnlineIdle] | grind (splits := 20) [countOnlineIdle, Option.isSome]
theorem NoDupCpuSlot_append (l : List CpuSlot) (a : CpuSlot) (h : NoDupCpuSlot l) (h2 : ∀ x ∈ l, x.cpuId ≠ a.cpuId) : NoDupCpuSlot (l ++ [a]) := by
  induction l <;> first | grind [NoDupCpuSlot] | grind (splits := 20) [NoDupCpuSlot, Option.isSome]
theorem NoDupCpuSlot_cat_cpuId (l m : List CpuSlot) : NoDupCpuSlot (l ++ m) ↔ NoDupCpuSlot l ∧ NoDupCpuSlot m ∧ ∀ x ∈ l, ∀ y ∈ m, x.cpuId ≠ y.cpuId := by
  induction l <;> first | grind [NoDupCpuSlot] | grind (splits := 20) [NoDupCpuSlot, Option.isSome]
theorem findCpuSlot_gs (cid : Nat) (l : List CpuSlot) (x : CpuSlot) (h : findCpuSlot cid l = some x) : x ∈ l ∧ (x.cpuId == cid) := by
  induction l <;> first | grind [findCpuSlot] | grind (splits := 20) [findCpuSlot, Option.isSome]
theorem findCpuSlot_gn (cid : Nat) (l : List CpuSlot) (h : findCpuSlot cid l = none) : ∀ x ∈ l, ¬(x.cpuId == cid) := by
  induction l <;> first | grind [findCpuSlot] | grind (splits := 20) [findCpuSlot, Option.isSome]
theorem countOnline_app_add  (l m : List CpuSlot) : countOnline  (l ++ m) = countOnline  l + countOnline  m := by
  induction l <;> first | grind [countOnline] | grind (splits := 20) [countOnline, Option.isSome]
theorem countOnlineIdle_app_add  (l m : List CpuSlot) : countOnlineIdle  (l ++ m) = countOnlineIdle  l + countOnlineIdle  m := by
  induction l <;> first | grind [countOnlineIdle] | grind (splits := 20) [countOnlineIdle, Option.isSome]
theorem NoDupCpuSlot_n_hh (l : List CpuSlot) : (NoDupCpuSlot l) ↔ (l.map (·.cpuId)).Nodup := by
  induction l with
  | nil => simp [NoDupCpuSlot]
  | cons a0 t ih => simp only [NoDupCpuSlot, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupCpuSlot_ap_id (a : CpuSlot) (l : List CpuSlot) (h : NoDupCpuSlot l) (h2 : ∀ x ∈ l, x.cpuId ≠ a.cpuId) : NoDupCpuSlot (l ++ [a]) := by
  rw [NoDupCpuSlot_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateCpuSlot_cpuId_s_hh (cid : Nat) (f : CpuSlot → CpuSlot) (l : List CpuSlot) (hf_f : ∀ x, (f x).cpuId = x.cpuId) : ((updateCpuSlot cid f l).map (·.cpuId)).Sublist (l.map (·.cpuId)) := by
  induction l with
  | nil => simp [updateCpuSlot]
  | cons a0 t ih =>
    simp only [updateCpuSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupCpuSlot_updateCpuSlot_id (cid : Nat) (f : CpuSlot → CpuSlot) (l : List CpuSlot) (hf_f : ∀ x, (f x).cpuId = x.cpuId) (h : NoDupCpuSlot l) : NoDupCpuSlot (updateCpuSlot cid f l) := by
  rw [NoDupCpuSlot_n_hh] at h ⊢; exact h.sublist (updateCpuSlot_cpuId_s_hh cid f l hf_f)
theorem countOnline_findCpuSlot_fle  (k0 : Nat) (l0 : List CpuSlot) (e0 : CpuSlot) (h : findCpuSlot k0 l0 = some e0) : (if e0.online then 1 else 0) ≤ countOnline l0 := by
  induction l0 with
  | nil => simp [findCpuSlot] at h
  | cons a0 t0 ih =>
    simp only [findCpuSlot] at h; split at h
    · cases h; simp only [countOnline]; omega
    · have := ih h; simp only [countOnline]; omega
theorem countOnlineIdle_findCpuSlot_fle  (k0 : Nat) (l0 : List CpuSlot) (e0 : CpuSlot) (h : findCpuSlot k0 l0 = some e0) : (if e0.online && e0.level != .running then 1 else 0) ≤ countOnlineIdle l0 := by
  induction l0 with
  | nil => simp [findCpuSlot] at h
  | cons a0 t0 ih =>
    simp only [findCpuSlot] at h; split at h
    · cases h; simp only [countOnlineIdle]; omega
    · have := ih h; simp only [countOnlineIdle]; omega
--w101
theorem mi (a b : CpuIdleLevel) (h : minIdleLevel a b = .powerDown) : a = .powerDown ∧ b = .powerDown := by
  revert h; cases a <;> cases b <;> decide
theorem mo (l : List CpuSlot) (h : minOnlineLevel l = .powerDown) : ∀ c ∈ l, c.online = true → c.level = .powerDown := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [minOnlineLevel] at h; intro c hc ho; split at h <;> rcases List.mem_cons.1 hc with q | q
                   · rw [q]; exact (mi _ _ h).1
                   · exact ih (mi _ _ h).2 c q ho
                   · rename_i e; rw [q] at ho; exact absurd ho e
                   · exact ih h c q ho
theorem cl (m : PsciMode) (l : List CpuSlot) (h : computeClusterLevel m l = .powerDown) (h2 : ∀ c, c ∈ l → c.online = false → c.level = .powerDown) : m = .osiMode ∧ ∀ c, c ∈ l → c.level = .powerDown := by
  unfold computeClusterLevel at h; split at h
  · rename_i e; refine ⟨by simpa using e, fun c hc => ?_⟩; cases o : c.online
    · exact h2 c hc o
    · exact mo _ h c hc o
  · cases h
theorem um (k : Nat) (f : CpuSlot → CpuSlot) (l : List CpuSlot) (x : CpuSlot) (hx : x ∈ updateCpuSlot k f l) : x ∈ l ∨ ∃ y ∈ l, x = f y := by
  induction l with
  | nil => simp [updateCpuSlot] at hx
  | cons a t ih => simp only [updateCpuSlot] at hx; split at hx <;> rcases List.mem_cons.1 hx with q | q
                   · exact Or.inr ⟨a, by simp, q⟩
                   · exact Or.inl (by simp [q])
                   · exact Or.inl (by simp [q])
                   · rcases ih q with r | ⟨y, r, e⟩
                     · exact Or.inl (by simp [r])
                     · exact Or.inr ⟨y, by simp [r], e⟩
--nohint mi
--nohint mo
theorem foz (j k : Nat) (f : CpuSlot → CpuSlot) (hf : ∀ x, (f x).cpuId = x.cpuId) (l : List CpuSlot) (h : j ≠ k) : findCpuSlot j (updateCpuSlot k f l) = findCpuSlot j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateCpuSlot]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.cpuId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findCpuSlot, hf, if_neg z]
                   · simp only [findCpuSlot, ih]
theorem fqz (k : Nat) (f : CpuSlot → CpuSlot) (hf : ∀ x, (f x).cpuId = x.cpuId) (l : List CpuSlot) (e : CpuSlot) (h : findCpuSlot k l = some e) : findCpuSlot k (updateCpuSlot k f l) = some (f e) := by
  induction l with
  | nil => simp [findCpuSlot] at h
  | cons a t ih => simp only [findCpuSlot] at h; simp only [updateCpuSlot]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findCpuSlot, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findCpuSlot, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fmz (k : Nat) (l : List CpuSlot) (v : CpuSlot) (h : findCpuSlot k l = some v) : v ∈ l ∧ v.cpuId = k := by
  induction l with
  | nil => simp [findCpuSlot] at h
  | cons a t ih => simp only [findCpuSlot] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
--nohint fmz

theorem mkz : ∀ n, (∀ c ∈ mkCpuSlots n, c.cpuId < n ∧ c.online = true ∧ c.level = .running) ∧ NoDupCpuSlot (mkCpuSlots n) ∧ (mkCpuSlots n).length = n := by
  have ap : ∀ (l : List CpuSlot) (a : CpuSlot), (∀ x ∈ l, x.cpuId ≠ a.cpuId) → NoDupCpuSlot l → NoDupCpuSlot (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; exact ⟨by simp, trivial⟩
    | cons b t ih => intro h1 h2; refine ⟨fun x hx => ?_, ih (fun x hx => h1 x (by simp [hx])) h2.2⟩
                     rcases List.mem_append.1 hx with g | g
                     · exact h2.1 x g
                     · simp at g; rw [g]; exact h1 b (by simp)
  intro n; induction n with
  | zero => exact ⟨by simp [mkCpuSlots], trivial, rfl⟩
  | succ n ih => refine ⟨fun c hc => ?_, ap _ _ (fun x hx => Nat.ne_of_lt (ih.1 x hx).1) ih.2.1, by simp [mkCpuSlots, ih.2.2]⟩
                 rcases List.mem_append.1 hc with g | g
                 · have := ih.1 c g; exact ⟨by omega, this.2⟩
                 · simp only [List.mem_singleton] at g; rw [g]; exact ⟨by simp, rfl, rfl⟩
--nohint mkz

theorem ulz (k : Nat) (f : CpuSlot → CpuSlot) (l : List CpuSlot) : (updateCpuSlot k f l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateCpuSlot]; split <;> simp [ih]
theorem lsz (s : Arm64PsciIdleState) (op : Arm64PsciIdleOp) : (stepPsciIdle s op).cpus.length = s.cpus.length := by
  cases op <;> simp only [stepPsciIdle] <;> (repeat' split) <;> first | rfl | exact ulz _ _ _
theorem lrz (ops : List Arm64PsciIdleOp) : ∀ s, (runPsciIdle s ops).cpus.length = s.cpus.length := by
  induction ops with
  | nil => intro s; rfl
  | cons o r ih => intro s; exact (ih _).trans (lsz s o)
theorem mnz (l : List CpuSlot) (x : CpuSlot) (h : x ∈ l) (h1 : x.online = true) (h2 : x.level = .running) : minOnlineLevel l = .running := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [minOnlineLevel]; rcases List.mem_cons.1 h with g | g
                   · subst g; rw [if_pos h1, h2]; simp [minIdleLevel, levelRank]
                   · rw [ih g]; split
                     · cases a.level <;> simp [minIdleLevel, levelRank]
                     · rfl
theorem ccz (m : PsciMode) (l : List CpuSlot) (x : CpuSlot) (h : x ∈ l) (h1 : x.online = true) (h2 : x.level = .running) : computeClusterLevel m l = .running := by
  simp only [computeClusterLevel, mnz l x h h1 h2]; split <;> rfl
theorem coz (l : List CpuSlot) (h : ∀ x ∈ l, x.online = true ∧ x.level = .running) : countOnline l = l.length ∧ countOnlineIdle l = 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => have := h a (by simp); have q := ih (fun x hx => h x (by simp [hx])); simp [countOnline, countOnlineIdle, this, q]; omega
theorem ky (n : Nat) (m : PsciMode) (hn : 0 < n) : ValidPsciIdle { mode := m, cpus := mkCpuSlots n, clusterLevel := .running, clusterPowerDowns := 0, idleEntries := 0, wakeups := 0, rejectCount := 0 } := by
  obtain ⟨p, q, r⟩ := mkz n; have c := coz _ (fun x hx => (p x hx).2)
  obtain ⟨x, hx⟩ : ∃ x, x ∈ mkCpuSlots n := List.exists_mem_of_length_pos (by omega)
  refine ⟨by simp only; omega, q, by simp only; omega, fun c hc e => ?_, (ccz m _ x hx (p x hx).2.1 (p x hx).2.2).symm, fun _ => rfl, by simp, by simp only [c.2]⟩
  rw [(p c hc).2.1] at e; cases e
theorem iz (n : Nat) (m : PsciMode) : ValidPsciIdle (initPsciIdle n m) := ky _ m (by split <;> simp_all; omega)
--nohint ulz
--nohint lsz
--nohint lrz
--nohint mnz
--nohint ccz
--nohint coz
--nohint ky
--nohint iz

theorem step_ok (s : Arm64PsciIdleState) (op : Arm64PsciIdleOp) (h : ValidPsciIdle s) : ValidPsciIdle (stepPsciIdle s op) := by
  simp only [ValidPsciIdle] at h
  cases op <;> (try simp only [stepPsciIdle]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPsciIdle]); (repeat' apply And.intro) <;> first | omega | grind [ValidPsciIdle, levelRank, minIdleLevel, minOnlineLevel, computeClusterLevel, findCpuSlot, updateCpuSlot, countOnline, countOnlineIdle, mkCpuSlots, NoDupCpuSlot, findCpuSlot_mem, findCpuSlot_none, findCpuSlot_isNone, findCpuSlot_uniq, updateCpuSlot_mem, updateCpuSlot_same, updateCpuSlot_other, updateCpuSlot_memk, countOnline_updateCpuSlot, countOnlineIdle_updateCpuSlot, countOnline_findCpuSlot_le, countOnlineIdle_findCpuSlot_le, updateCpuSlot_length, NoDupCpuSlot_updateCpuSlot, countOnline_append, countOnlineIdle_append, NoDupCpuSlot_append, NoDupCpuSlot_cat_cpuId, findCpuSlot_gs, findCpuSlot_gn, countOnline_app_add, countOnlineIdle_app_add, NoDupCpuSlot_ap_id, NoDupCpuSlot_updateCpuSlot_id, countOnline_findCpuSlot_fle, countOnlineIdle_findCpuSlot_fle, cl, um] | ((try have q0 := countOnline_findCpuSlot_fle (h := by assumption) ..); (try have q1 := countOnlineIdle_findCpuSlot_fle (h := by assumption) ..); first | omega | grind [ValidPsciIdle, levelRank, minIdleLevel, minOnlineLevel, computeClusterLevel, findCpuSlot, updateCpuSlot, countOnline, countOnlineIdle, mkCpuSlots, NoDupCpuSlot, findCpuSlot_mem, findCpuSlot_none, findCpuSlot_isNone, findCpuSlot_uniq, updateCpuSlot_mem, updateCpuSlot_same, updateCpuSlot_other, updateCpuSlot_memk, countOnline_updateCpuSlot, countOnlineIdle_updateCpuSlot, countOnline_findCpuSlot_le, countOnlineIdle_findCpuSlot_le, updateCpuSlot_length, NoDupCpuSlot_updateCpuSlot, countOnline_append, countOnlineIdle_append, NoDupCpuSlot_append, NoDupCpuSlot_cat_cpuId, findCpuSlot_gs, findCpuSlot_gn, countOnline_app_add, countOnlineIdle_app_add, NoDupCpuSlot_ap_id, NoDupCpuSlot_updateCpuSlot_id, countOnline_findCpuSlot_fle, countOnlineIdle_findCpuSlot_fle, cl, um]) | grind (splits := 20) [ValidPsciIdle, Option.isSome, levelRank, minIdleLevel, minOnlineLevel, computeClusterLevel, findCpuSlot, updateCpuSlot, countOnline, countOnlineIdle, mkCpuSlots, NoDupCpuSlot, findCpuSlot_mem, findCpuSlot_none, findCpuSlot_isNone, findCpuSlot_uniq, updateCpuSlot_mem, updateCpuSlot_same, updateCpuSlot_other, updateCpuSlot_memk, countOnline_updateCpuSlot, countOnlineIdle_updateCpuSlot, countOnline_findCpuSlot_le, countOnlineIdle_findCpuSlot_le, updateCpuSlot_length, NoDupCpuSlot_updateCpuSlot, countOnline_append, countOnlineIdle_append, NoDupCpuSlot_append, NoDupCpuSlot_cat_cpuId, findCpuSlot_gs, findCpuSlot_gn, countOnline_app_add, countOnlineIdle_app_add, NoDupCpuSlot_ap_id, NoDupCpuSlot_updateCpuSlot_id, countOnline_findCpuSlot_fle, countOnlineIdle_findCpuSlot_fle, cl, um, cases CpuIdleLevel, cases PsciMode] | (simp_all; done) | ((cases hq0 : s.mode <;> cases hq1 : s.clusterLevel) <;> simp_all [Option.isSome] <;> grind [ValidPsciIdle, levelRank, minIdleLevel, minOnlineLevel, computeClusterLevel, findCpuSlot, updateCpuSlot, countOnline, countOnlineIdle, mkCpuSlots, NoDupCpuSlot, findCpuSlot_mem, findCpuSlot_none, findCpuSlot_isNone, findCpuSlot_uniq, updateCpuSlot_mem, updateCpuSlot_same, updateCpuSlot_other, updateCpuSlot_memk, countOnline_updateCpuSlot, countOnlineIdle_updateCpuSlot, countOnline_findCpuSlot_le, countOnlineIdle_findCpuSlot_le, updateCpuSlot_length, NoDupCpuSlot_updateCpuSlot, countOnline_append, countOnlineIdle_append, NoDupCpuSlot_append, NoDupCpuSlot_cat_cpuId, findCpuSlot_gs, findCpuSlot_gn, countOnline_app_add, countOnlineIdle_app_add, NoDupCpuSlot_ap_id, NoDupCpuSlot_updateCpuSlot_id, countOnline_findCpuSlot_fle, countOnlineIdle_findCpuSlot_fle, cl, um, cases CpuIdleLevel, cases PsciMode]) | ((cases hq0 : s.mode <;> cases hq1 : s.clusterLevel) <;> grind [ValidPsciIdle, Option.isSome, levelRank, minIdleLevel, minOnlineLevel, computeClusterLevel, findCpuSlot, updateCpuSlot, countOnline, countOnlineIdle, mkCpuSlots, NoDupCpuSlot, findCpuSlot_mem, findCpuSlot_none, findCpuSlot_isNone, findCpuSlot_uniq, updateCpuSlot_mem, updateCpuSlot_same, updateCpuSlot_other, updateCpuSlot_memk, countOnline_updateCpuSlot, countOnlineIdle_updateCpuSlot, countOnline_findCpuSlot_le, countOnlineIdle_findCpuSlot_le, updateCpuSlot_length, NoDupCpuSlot_updateCpuSlot, countOnline_append, countOnlineIdle_append, NoDupCpuSlot_append, NoDupCpuSlot_cat_cpuId, findCpuSlot_gs, findCpuSlot_gn, countOnline_app_add, countOnlineIdle_app_add, NoDupCpuSlot_ap_id, NoDupCpuSlot_updateCpuSlot_id, countOnline_findCpuSlot_fle, countOnlineIdle_findCpuSlot_fle, cl, um, cases CpuIdleLevel, cases PsciMode]) | (simp_all [Option.isSome]; grind [levelRank, minIdleLevel, minOnlineLevel, computeClusterLevel, findCpuSlot, updateCpuSlot, countOnline, countOnlineIdle, mkCpuSlots, NoDupCpuSlot, findCpuSlot_mem, findCpuSlot_none, findCpuSlot_isNone, findCpuSlot_uniq, updateCpuSlot_mem, updateCpuSlot_same, updateCpuSlot_other, updateCpuSlot_memk, countOnline_updateCpuSlot, countOnlineIdle_updateCpuSlot, countOnline_findCpuSlot_le, countOnlineIdle_findCpuSlot_le, updateCpuSlot_length, NoDupCpuSlot_updateCpuSlot, countOnline_append, countOnlineIdle_append, NoDupCpuSlot_append, NoDupCpuSlot_cat_cpuId, findCpuSlot_gs, findCpuSlot_gn, countOnline_app_add, countOnlineIdle_app_add, NoDupCpuSlot_ap_id, NoDupCpuSlot_updateCpuSlot_id, countOnline_findCpuSlot_fle, countOnlineIdle_findCpuSlot_fle, cl, um]) | grind (splits := 25) (ematch := 10) [ValidPsciIdle, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, levelRank, minIdleLevel, minOnlineLevel, computeClusterLevel, findCpuSlot, updateCpuSlot, countOnline, countOnlineIdle, mkCpuSlots, NoDupCpuSlot, findCpuSlot_mem, findCpuSlot_none, findCpuSlot_isNone, findCpuSlot_uniq, updateCpuSlot_mem, updateCpuSlot_same, updateCpuSlot_other, updateCpuSlot_memk, countOnline_updateCpuSlot, countOnlineIdle_updateCpuSlot, countOnline_findCpuSlot_le, countOnlineIdle_findCpuSlot_le, updateCpuSlot_length, NoDupCpuSlot_updateCpuSlot, countOnline_append, countOnlineIdle_append, NoDupCpuSlot_append, NoDupCpuSlot_cat_cpuId, findCpuSlot_gs, findCpuSlot_gn, countOnline_app_add, countOnlineIdle_app_add, NoDupCpuSlot_ap_id, NoDupCpuSlot_updateCpuSlot_id, countOnline_findCpuSlot_fle, countOnlineIdle_findCpuSlot_fle, cl, um, cases CpuIdleLevel, cases PsciMode]))
theorem run_ok (ops : List Arm64PsciIdleOp) : ∀ s, ValidPsciIdle s → ValidPsciIdle (runPsciIdle s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List Arm64PsciIdleOp) : ∀ s : Arm64PsciIdleState, ValidPsciIdle s → ValidPsciIdle (runPsciIdle s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n m ops
    exact rz ops _ (iz n m)
  · rename_i s ops h
    exact lrz ops s
  · rename_i s ops h
    exact (rz ops s h).2.2.1
  · (simp_all [levelRank, minIdleLevel, minOnlineLevel, computeClusterLevel, findCpuSlot, updateCpuSlot, countOnline, countOnlineIdle, mkCpuSlots, initPsciIdle, stepPsciIdle, runPsciIdle, NoDupCpuSlot, ValidPsciIdle, psciIdleWitnessTrace, findCpuSlot_mem, findCpuSlot_none, findCpuSlot_isNone, findCpuSlot_uniq, updateCpuSlot_mem, updateCpuSlot_same, updateCpuSlot_other, updateCpuSlot_memk, countOnline_updateCpuSlot, countOnlineIdle_updateCpuSlot, countOnline_findCpuSlot_le, countOnlineIdle_findCpuSlot_le, updateCpuSlot_length, NoDupCpuSlot_updateCpuSlot, countOnline_append, countOnlineIdle_append, NoDupCpuSlot_append, NoDupCpuSlot_cat_cpuId, findCpuSlot_gs, findCpuSlot_gn, countOnline_app_add, countOnlineIdle_app_add, NoDupCpuSlot_ap_id, NoDupCpuSlot_updateCpuSlot_id, countOnline_findCpuSlot_fle, countOnlineIdle_findCpuSlot_fle, cl, um]; done)
  · grind [ValidPsciIdle, stepPsciIdle, levelRank, minIdleLevel, minOnlineLevel, computeClusterLevel, findCpuSlot, updateCpuSlot, countOnline, countOnlineIdle, mkCpuSlots, NoDupCpuSlot, findCpuSlot_mem, findCpuSlot_none, findCpuSlot_isNone, findCpuSlot_uniq, updateCpuSlot_mem, updateCpuSlot_same, updateCpuSlot_other, updateCpuSlot_memk, countOnline_updateCpuSlot, countOnlineIdle_updateCpuSlot, countOnline_findCpuSlot_le, countOnlineIdle_findCpuSlot_le, updateCpuSlot_length, NoDupCpuSlot_updateCpuSlot, countOnline_append, countOnlineIdle_append, NoDupCpuSlot_append, NoDupCpuSlot_cat_cpuId, findCpuSlot_gs, findCpuSlot_gn, countOnline_app_add, countOnlineIdle_app_add, NoDupCpuSlot_ap_id, NoDupCpuSlot_updateCpuSlot_id, countOnline_findCpuSlot_fle, countOnlineIdle_findCpuSlot_fle, cl, um]
  · grind [ValidPsciIdle, stepPsciIdle, levelRank, minIdleLevel, minOnlineLevel, computeClusterLevel, findCpuSlot, updateCpuSlot, countOnline, countOnlineIdle, mkCpuSlots, NoDupCpuSlot, findCpuSlot_mem, findCpuSlot_none, findCpuSlot_isNone, findCpuSlot_uniq, updateCpuSlot_mem, updateCpuSlot_same, updateCpuSlot_other, updateCpuSlot_memk, countOnline_updateCpuSlot, countOnlineIdle_updateCpuSlot, countOnline_findCpuSlot_le, countOnlineIdle_findCpuSlot_le, updateCpuSlot_length, NoDupCpuSlot_updateCpuSlot, countOnline_append, countOnlineIdle_append, NoDupCpuSlot_append, NoDupCpuSlot_cat_cpuId, findCpuSlot_gs, findCpuSlot_gn, countOnline_app_add, countOnlineIdle_app_add, NoDupCpuSlot_ap_id, NoDupCpuSlot_updateCpuSlot_id, countOnline_findCpuSlot_fle, countOnlineIdle_findCpuSlot_fle, cl, um]
  · rename_i s k c h h1 h2 h3
    simp only [stepPsciIdle, h1]; rw [if_pos (by simp [h2, h3])]
    exact ccz _ _ _ (fmz _ _ _ (fqz k (fun x => { x with level := .running }) (by intro _; rfl) _ _ h1)).1 h2 rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
