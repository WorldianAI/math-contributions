/-
  AutoPrize (autoprize.org), problem linux-locking-rt-local-lock-percpu-nest-irq
  Accepted 2026-12-31, proof id 60035, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCpu_mem (k : Nat) (l : List CpuLockState) (e : CpuLockState) (h : getCpu k l = some e) : e ∈ l ∧ e.cpuId = k := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem getCpu_none (k : Nat) (l : List CpuLockState) (h : getCpu k l = none) : ∀ e ∈ l, e.cpuId ≠ k := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem getCpu_isNone (k : Nat) (l : List CpuLockState) (h : (getCpu k l).isSome = false) : getCpu k l = none := by
  induction l <;> first | grind [getCpu, Option.isSome] | grind (splits := 20) [getCpu, Option.isSome, Option.isSome]
theorem mapCpu_mem (k : Nat) (fn : CpuLockState → CpuLockState) (l : List CpuLockState) (x : CpuLockState) (h : x ∈ mapCpu k fn l) : x ∈ l ∨ ∃ e, getCpu k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getCpu, mapCpu] | grind (splits := 20) [getCpu, mapCpu, Option.isSome]
theorem mapCpu_same (k : Nat) (fn : CpuLockState → CpuLockState) (l : List CpuLockState) (hf : ∀ e, (fn e).cpuId = e.cpuId) : getCpu k (mapCpu k fn l) = (getCpu k l).map fn := by
  induction l <;> first | grind [getCpu, mapCpu] | grind (splits := 20) [getCpu, mapCpu, Option.isSome]
theorem mapCpu_other (k j : Nat) (fn : CpuLockState → CpuLockState) (l : List CpuLockState) (hf : ∀ e, (fn e).cpuId = e.cpuId) (h : j ≠ k) : getCpu j (mapCpu k fn l) = getCpu j l := by
  induction l <;> first | grind [getCpu, mapCpu] | grind (splits := 20) [getCpu, mapCpu, Option.isSome]
theorem mapCpu_length (k : Nat) (fn : CpuLockState → CpuLockState) (l : List CpuLockState) : (mapCpu k fn l).length = l.length := by
  induction l <;> first | grind [mapCpu] | grind (splits := 20) [mapCpu, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getCpu_gs (cid : Nat) (l : List CpuLockState) (x : CpuLockState) (h : getCpu cid l = some x) : x ∈ l ∧ (x.cpuId == cid) := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem getCpu_gn (cid : Nat) (l : List CpuLockState) (h : getCpu cid l = none) : ∀ x ∈ l, ¬(x.cpuId == cid) := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_cpuId_ap_id (a : CpuLockState) (l : List CpuLockState) (h : NoDupNat (l.map (·.cpuId))) (h2 : ∀ x ∈ l, x.cpuId ≠ a.cpuId) : NoDupNat ((l ++ [a]).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapCpu_cpuId_s_hh (cid : Nat) (f : CpuLockState → CpuLockState) (l : List CpuLockState) (hf_f : ∀ x, (f x).cpuId = x.cpuId) : ((mapCpu cid f l).map (·.cpuId)).Sublist (l.map (·.cpuId)) := by
  induction l with
  | nil => simp [mapCpu]
  | cons a0 t ih =>
    simp only [mapCpu, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpuId_mapCpu_id (cid : Nat) (f : CpuLockState → CpuLockState) (l : List CpuLockState) (hf_f : ∀ x, (f x).cpuId = x.cpuId) (h : NoDupNat (l.map (·.cpuId))) : NoDupNat ((mapCpu cid f l).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapCpu_cpuId_s_hh cid f l hf_f)
--auto
theorem foz (j k : Nat) (f : CpuLockState → CpuLockState) (hf : ∀ x, (f x).cpuId = x.cpuId) (l : List CpuLockState) (h : j ≠ k) : getCpu j (mapCpu k f l) = getCpu j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapCpu]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.cpuId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [getCpu, hf, if_neg z]
                   · simp only [getCpu, ih]
theorem fqz (k : Nat) (f : CpuLockState → CpuLockState) (hf : ∀ x, (f x).cpuId = x.cpuId) (l : List CpuLockState) (e : CpuLockState) (h : getCpu k l = some e) : getCpu k (mapCpu k f l) = some (f e) := by
  induction l with
  | nil => simp [getCpu] at h
  | cons a t ih => simp only [getCpu] at h; simp only [mapCpu]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [getCpu, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [getCpu, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fmz (k : Nat) (l : List CpuLockState) (v : CpuLockState) (h : getCpu k l = some v) : v ∈ l ∧ v.cpuId = k := by
  induction l with
  | nil => simp [getCpu] at h
  | cons a t ih => simp only [getCpu] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
--nohint fmz

theorem mkz : ∀ n, (∀ c ∈ mkCpus n, c.cpuId < n ∧ c.localOwner = none ∧ c.localNest = 0 ∧ c.migrateDisable = 0 ∧ c.rawOwner = none ∧ c.irqDepth = 0 ∧ c.preemptCount = 0) ∧ NoDupNat ((mkCpus n).map (·.cpuId)) := by
  have ap : ∀ (l : List Nat) (a : Nat), a ∉ l → NoDupNat l → NoDupNat (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; exact ⟨by simp, trivial⟩
    | cons b t ih => intro h1 h2; simp at h1; exact ⟨by simp; exact ⟨h2.1, fun e => h1.1 e.symm⟩, ih h1.2 h2.2⟩
  intro n; induction n with
  | zero => exact ⟨by simp [mkCpus], trivial⟩
  | succ n ih => refine ⟨fun c hc => ?_, ?_⟩
                 · rcases List.mem_append.1 hc with g | g
                   · have := ih.1 c g; exact ⟨by omega, this.2⟩
                   · simp only [List.mem_singleton] at g; rw [g]; exact ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
                 · simp only [mkCpus, List.map_append, List.map_cons, List.map_nil]; refine ap _ _ (fun hx => ?_) ih.2
                   obtain ⟨x, x1, x2⟩ := List.mem_map.1 hx; have := (ih.1 x x1).1; omega
theorem iz (n : Nat) : ValidRtLock (initRtLock n) := by
  refine ⟨(mkz n).2, fun c hc => ?_⟩
  obtain ⟨_, a, b, d, e, f, g⟩ := (mkz n).1 c hc
  simp [a, b, d, e, f, g]
theorem lk1 (s : RtLockState) (k : Nat) (c : CpuLockState) (t : Nat) (x : ExecCtx) (h : ValidRtLock s) (h1 : getCpu k s.cpus = some c) (h2 : 0 < t) (h3 : x ≠ .hardirqCtx) (h4 : c.irqDepth = 0) (h5 : c.localOwner = none ∨ c.localOwner = some t) : getCpu k (stepRtLock (stepRtLock s (.localLock k t x)) (.localUnlock k t)).cpus = some c := by
  have v := h.2 c (fmz _ _ _ h1).1
  have a := fqz k (fun x => { x with localOwner := some t, localNest := x.localNest + 1, migrateDisable := x.migrateDisable + 1 }) (by intro _; rfl) _ _ h1
  have e1 : (stepRtLock s (.localLock k t x)).cpus = mapCpu k (fun x => { x with localOwner := some t, localNest := x.localNest + 1, migrateDisable := x.migrateDisable + 1 }) s.cpus := by
    simp only [stepRtLock, h1]; rw [if_neg (by simp [h3, h4]), if_neg (by rcases h5 with g | g <;> simp [g] <;> omega)]
  generalize stepRtLock s (.localLock k t x) = s1 at e1 ⊢
  rw [← e1] at a
  simp only [stepRtLock, a]; rw [if_neg (by simp [h4])]
  refine (fqz k _ (by intro _; rfl) _ _ a).trans ?_
  obtain ⟨i, o, n, m, r, q, p⟩ := c
  simp only at v h5 ⊢; obtain ⟨v1, _, _, v4, _⟩ := v
  rcases h5 with g | g <;> subst g <;> subst v4 <;> simp at v1 ⊢ <;> omega
theorem lk2 (s : RtLockState) (k : Nat) (c : CpuLockState) (t : Nat) (h1 : getCpu k s.cpus = some c) (h2 : 0 < t) (h3 : c.rawOwner = none) : getCpu k (stepRtLock (stepRtLock s (.rawSpinLock k t)) (.rawSpinUnlock k t)).cpus = some c := by
  have a := fqz k (fun x => { x with rawOwner := some t, preemptCount := x.preemptCount + 1 }) (by intro _; rfl) _ _ h1
  have e1 : (stepRtLock s (.rawSpinLock k t)).cpus = mapCpu k (fun x => { x with rawOwner := some t, preemptCount := x.preemptCount + 1 }) s.cpus := by
    simp only [stepRtLock, h1]; rw [if_neg (by simp [h3]; omega)]
  generalize stepRtLock s (.rawSpinLock k t) = s1 at e1 ⊢
  rw [← e1] at a
  simp only [stepRtLock, a]; rw [if_neg (by simp)]
  refine (fqz k _ (by intro _; rfl) _ _ a).trans ?_
  obtain ⟨i, o, n, m, r, q, p⟩ := c
  simp only at h3; subst h3; rfl
--nohint mkz
--nohint iz
--nohint lk1
--nohint lk2

theorem step_ok (s : RtLockState) (op : RtLockOp) (h : ValidRtLock s) : ValidRtLock (stepRtLock s op) := by
  have hv0 := h
  simp only [ValidRtLock] at h
  cases op <;> (try simp only [stepRtLock]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRtLock]); (repeat' apply And.intro) <;> first | omega | grind [ValidRtLock, NoDupNat, getCpu, mapCpu, mkCpus, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id] | grind (splits := 20) [ValidRtLock, Option.isSome, NoDupNat, getCpu, mapCpu, mkCpus, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id, cases ExecCtx] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRtLock, NoDupNat, getCpu, mapCpu, mkCpus, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id, cases ExecCtx]) | ((skip) <;> grind [ValidRtLock, Option.isSome, NoDupNat, getCpu, mapCpu, mkCpus, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id, cases ExecCtx]) | (simp_all [Option.isSome]; grind [NoDupNat, getCpu, mapCpu, mkCpus, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id]) | grind (splits := 25) (ematch := 10) [ValidRtLock, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, getCpu, mapCpu, mkCpus, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id, cases ExecCtx]))
theorem run_ok (ops : List RtLockOp) : ∀ s, ValidRtLock s → ValidRtLock (runRtLock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List RtLockOp) : ∀ s : RtLockState, ValidRtLock s → ValidRtLock (runRtLock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops
    exact rz ops _ (iz n)
  · grind [ValidRtLock, stepRtLock, NoDupNat, getCpu, mapCpu, mkCpus, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id]
  · grind [ValidRtLock, stepRtLock, NoDupNat, getCpu, mapCpu, mkCpus, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id]
  · rename_i s k c t x h h1 h2 h3 h4 h5 s1 s2
    exact lk1 s k c t x h h1 h2 h3 h4 h5
  · grind [ValidRtLock, stepRtLock, NoDupNat, getCpu, mapCpu, mkCpus, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id]
  · rename_i s k c t h h1 h2 h3
    exact lk2 s k c t h1 h2 h3
  · (simp_all [NoDupNat, getCpu, mapCpu, mkCpus, initRtLock, stepRtLock, runRtLock, ValidRtLock, rtLockWitnessTrace, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id]; done)
  · (simp_all [NoDupNat, getCpu, mapCpu, mkCpus, initRtLock, stepRtLock, runRtLock, ValidRtLock, rtLockWitnessTrace, getCpu_mem, getCpu_none, getCpu_isNone, mapCpu_mem, mapCpu_same, mapCpu_other, mapCpu_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_mapCpu_id]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
