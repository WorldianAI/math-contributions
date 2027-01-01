/-
  AutoPrize (autoprize.org), problem linux-kernel-watchdog-hrtimer-touch-nmi-sound
  Accepted 2026-12-31, proof id 60018, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCpuWd_mem (k : Nat) (l : List CpuWd) (e : CpuWd) (h : getCpuWd k l = some e) : e ∈ l ∧ e.cpu = k := by
  induction l <;> first | grind [getCpuWd] | grind (splits := 20) [getCpuWd, Option.isSome]
theorem getCpuWd_none (k : Nat) (l : List CpuWd) (h : getCpuWd k l = none) : ∀ e ∈ l, e.cpu ≠ k := by
  induction l <;> first | grind [getCpuWd] | grind (splits := 20) [getCpuWd, Option.isSome]
theorem getCpuWd_isNone (k : Nat) (l : List CpuWd) (h : (getCpuWd k l).isSome = false) : getCpuWd k l = none := by
  induction l <;> first | grind [getCpuWd, Option.isSome] | grind (splits := 20) [getCpuWd, Option.isSome, Option.isSome]
theorem mapCpuWd_mem (k : Nat) (fn : CpuWd → CpuWd) (l : List CpuWd) (x : CpuWd) (h : x ∈ mapCpuWd k fn l) : x ∈ l ∨ ∃ e, getCpuWd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getCpuWd, mapCpuWd] | grind (splits := 20) [getCpuWd, mapCpuWd, Option.isSome]
theorem mapCpuWd_same (k : Nat) (fn : CpuWd → CpuWd) (l : List CpuWd) (hf : ∀ e, (fn e).cpu = e.cpu) : getCpuWd k (mapCpuWd k fn l) = (getCpuWd k l).map fn := by
  induction l <;> first | grind [getCpuWd, mapCpuWd] | grind (splits := 20) [getCpuWd, mapCpuWd, Option.isSome]
theorem mapCpuWd_other (k j : Nat) (fn : CpuWd → CpuWd) (l : List CpuWd) (hf : ∀ e, (fn e).cpu = e.cpu) (h : j ≠ k) : getCpuWd j (mapCpuWd k fn l) = getCpuWd j l := by
  induction l <;> first | grind [getCpuWd, mapCpuWd] | grind (splits := 20) [getCpuWd, mapCpuWd, Option.isSome]
theorem mapCpuWd_length (k : Nat) (fn : CpuWd → CpuWd) (l : List CpuWd) : (mapCpuWd k fn l).length = l.length := by
  induction l <;> first | grind [mapCpuWd] | grind (splits := 20) [mapCpuWd, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getCpuWd_gs (cpu : Nat) (l : List CpuWd) (x : CpuWd) (h : getCpuWd cpu l = some x) : x ∈ l ∧ (x.cpu == cpu) := by
  induction l <;> first | grind [getCpuWd] | grind (splits := 20) [getCpuWd, Option.isSome]
theorem getCpuWd_gn (cpu : Nat) (l : List CpuWd) (h : getCpuWd cpu l = none) : ∀ x ∈ l, ¬(x.cpu == cpu) := by
  induction l <;> first | grind [getCpuWd] | grind (splits := 20) [getCpuWd, Option.isSome]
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
theorem NoDupNat_cpu_ap_id (a : CpuWd) (l : List CpuWd) (h : NoDupNat (l.map (·.cpu))) (h2 : ∀ x ∈ l, x.cpu ≠ a.cpu) : NoDupNat ((l ++ [a]).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapCpuWd_cpu_s_hh (cpu : Nat) (f : CpuWd → CpuWd) (l : List CpuWd) (hf_f : ∀ x, (f x).cpu = x.cpu) : ((mapCpuWd cpu f l).map (·.cpu)).Sublist (l.map (·.cpu)) := by
  induction l with
  | nil => simp [mapCpuWd]
  | cons a0 t ih =>
    simp only [mapCpuWd, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpu_mapCpuWd_id (cpu : Nat) (f : CpuWd → CpuWd) (l : List CpuWd) (hf_f : ∀ x, (f x).cpu = x.cpu) (h : NoDupNat (l.map (·.cpu))) : NoDupNat ((mapCpuWd cpu f l).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapCpuWd_cpu_s_hh cpu f l hf_f)
--auto
theorem foz (j k : Nat) (f : CpuWd → CpuWd) (hf : ∀ x, (f x).cpu = x.cpu) (l : List CpuWd) (h : j ≠ k) : getCpuWd j (mapCpuWd k f l) = getCpuWd j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapCpuWd]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.cpu == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [getCpuWd, hf, if_neg z]
                   · simp only [getCpuWd, ih]
theorem fqz (k : Nat) (f : CpuWd → CpuWd) (hf : ∀ x, (f x).cpu = x.cpu) (l : List CpuWd) (e : CpuWd) (h : getCpuWd k l = some e) : getCpuWd k (mapCpuWd k f l) = some (f e) := by
  induction l with
  | nil => simp [getCpuWd] at h
  | cons a t ih => simp only [getCpuWd] at h; simp only [mapCpuWd]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [getCpuWd, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [getCpuWd, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fmz (k : Nat) (l : List CpuWd) (v : CpuWd) (h : getCpuWd k l = some v) : v ∈ l ∧ v.cpu = k := by
  induction l with
  | nil => simp [getCpuWd] at h
  | cons a t ih => simp only [getCpuWd] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
--nohint fmz

def Rz (v w : CpuWd) : Prop := v.hrtimerInterrupts ≤ w.hrtimerInterrupts ∧ v.hrtimerInterruptsSaved ≤ w.hrtimerInterruptsSaved ∧ v.nowTs ≤ w.nowTs
theorem evz (s : WdState) (op : WdOp) (k : Nat) (v : CpuWd) (hv : ValidWd s) (h : getCpuWd k s.cpus = some v) : ∃ w, getCpuWd k (stepWd s op).cpus = some w ∧ Rz v w := by
  have hm := fmz _ _ _ h
  have rf : Rz v v := by simp [Rz]
  have U : ∀ (j : Nat) (f : CpuWd → CpuWd), (∀ x, (f x).cpu = x.cpu) → (j = k → Rz v (f v)) → ∃ w, getCpuWd k (mapCpuWd j f s.cpus) = some w ∧ Rz v w := by
    intro j f hf hr; by_cases e : j = k
    · subst e; exact ⟨_, fqz _ f hf _ _ h, hr rfl⟩
    · exact ⟨v, (foz _ _ _ hf _ (fun z => e z.symm)).trans h, rf⟩
  have hw := hv
  have hw := hw.2.2.2 v hm.1
  cases op <;> simp only [stepWd] <;> (repeat' split) <;> first | exact ⟨v, h, rf⟩ | (refine U _ _ (by intro _; rfl) ?_; intro e; subst e; simp only [Rz]; first | omega | (simp_all; done) | (simp_all; omega) | grind) | (refine ⟨v, ?_, rf⟩; grind [getCpuWd])
--nohint Rz
--nohint evz

theorem mkz : ∀ n i, (∀ c ∈ mkCpuWdsAux n i, i ≤ c.cpu ∧ c.cpu < i + n ∧ c.hrtimerInterruptsSaved = 0 ∧ c.watchdogTouchTs = 0) ∧ NoDupNat ((mkCpuWdsAux n i).map (·.cpu)) ∧ (mkCpuWdsAux n i).length = n := by
  intro n; induction n with
  | zero => intro i; exact ⟨by simp [mkCpuWdsAux], trivial, rfl⟩
  | succ n ih => intro i; obtain ⟨a, b, c⟩ := ih (i+1); refine ⟨fun x hx => ?_, ⟨?_, b⟩, by simp [mkCpuWdsAux, c]⟩
                 · rcases List.mem_cons.1 hx with g | g
                   · rw [g]; exact ⟨Nat.le_refl _, by simp, rfl, rfl⟩
                   · have := a x g; exact ⟨by omega, by omega, this.2.2⟩
                 · intro hx; obtain ⟨x, x1, x2⟩ := List.mem_map.1 hx; have := a x x1; simp at x2; omega
--nohint mkz

theorem step_ok (s : WdState) (op : WdOp) (h : ValidWd s) : ValidWd (stepWd s op) := by
  have hv0 := h
  simp only [ValidWd] at h
  cases op <;> (try simp only [stepWd]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWd]); (repeat' apply And.intro) <;> first | omega | grind [ValidWd, NoDupNat, mkCpuWdsAux, getCpuWd, mapCpuWd, getCpuWd_mem, getCpuWd_none, getCpuWd_isNone, mapCpuWd_mem, mapCpuWd_same, mapCpuWd_other, mapCpuWd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuWd_gs, getCpuWd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuWd_id] | grind (splits := 20) [ValidWd, Option.isSome, NoDupNat, mkCpuWdsAux, getCpuWd, mapCpuWd, getCpuWd_mem, getCpuWd_none, getCpuWd_isNone, mapCpuWd_mem, mapCpuWd_same, mapCpuWd_other, mapCpuWd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuWd_gs, getCpuWd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuWd_id] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidWd, NoDupNat, mkCpuWdsAux, getCpuWd, mapCpuWd, getCpuWd_mem, getCpuWd_none, getCpuWd_isNone, mapCpuWd_mem, mapCpuWd_same, mapCpuWd_other, mapCpuWd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuWd_gs, getCpuWd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuWd_id]) | ((skip) <;> grind [ValidWd, Option.isSome, NoDupNat, mkCpuWdsAux, getCpuWd, mapCpuWd, getCpuWd_mem, getCpuWd_none, getCpuWd_isNone, mapCpuWd_mem, mapCpuWd_same, mapCpuWd_other, mapCpuWd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuWd_gs, getCpuWd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuWd_id]) | (simp_all [Option.isSome]; grind [NoDupNat, mkCpuWdsAux, getCpuWd, mapCpuWd, getCpuWd_mem, getCpuWd_none, getCpuWd_isNone, mapCpuWd_mem, mapCpuWd_same, mapCpuWd_other, mapCpuWd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuWd_gs, getCpuWd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuWd_id]) | grind (splits := 25) (ematch := 10) [ValidWd, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, mkCpuWdsAux, getCpuWd, mapCpuWd, getCpuWd_mem, getCpuWd_none, getCpuWd_isNone, mapCpuWd_mem, mapCpuWd_same, mapCpuWd_other, mapCpuWd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuWd_gs, getCpuWd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuWd_id]))
theorem run_ok (ops : List WdOp) : ∀ s, ValidWd s → ValidWd (runWd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List WdOp) : ∀ s : WdState, ValidWd s → ValidWd (runWd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)
theorem evr (k : Nat) (ops : List WdOp) : ∀ (s : WdState) (v : CpuWd), ValidWd s → getCpuWd k s.cpus = some v → ∃ w, getCpuWd k (runWd s ops).cpus = some w ∧ Rz v w := by
  induction ops with
  | nil => intro s v _ h; exact ⟨v, h, by simp [Rz]⟩
  | cons o r ih => intro s v hv h; obtain ⟨w, a, b⟩ := evz s o k v hv h; obtain ⟨x, c, d⟩ := ih _ w (step_ok s o hv) a
                   refine ⟨x, c, ?_⟩; unfold Rz at b d ⊢; first | omega | (simp_all; done) | grind

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n t ops h
    refine rz ops _ ?_
    obtain ⟨a, b, c⟩ := mkz n 0
    exact ⟨h, b, c, fun x hx => by obtain ⟨p, q, r, s⟩ := a x hx; exact ⟨by simpa [initWd] using q, by omega, by omega⟩⟩
  · rename_i s k v ops h h1
    exact evr k ops s v h h1
  · (simp_all [NoDupNat, mkCpuWdsAux, getCpuWd, mapCpuWd, initWd, stepWd, runWd, ValidWd, wdWitnessTrace, getCpuWd_mem, getCpuWd_none, getCpuWd_isNone, mapCpuWd_mem, mapCpuWd_same, mapCpuWd_other, mapCpuWd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuWd_gs, getCpuWd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuWd_id]; done)
  · (simp_all [NoDupNat, mkCpuWdsAux, getCpuWd, mapCpuWd, initWd, stepWd, runWd, ValidWd, wdWitnessTrace, getCpuWd_mem, getCpuWd_none, getCpuWd_isNone, mapCpuWd_mem, mapCpuWd_same, mapCpuWd_other, mapCpuWd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuWd_gs, getCpuWd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuWd_id]; done)
  · grind [ValidWd, stepWd, NoDupNat, mkCpuWdsAux, getCpuWd, mapCpuWd, getCpuWd_mem, getCpuWd_none, getCpuWd_isNone, mapCpuWd_mem, mapCpuWd_same, mapCpuWd_other, mapCpuWd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuWd_gs, getCpuWd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuWd_id]
  · grind [ValidWd, stepWd, NoDupNat, mkCpuWdsAux, getCpuWd, mapCpuWd, getCpuWd_mem, getCpuWd_none, getCpuWd_isNone, mapCpuWd_mem, mapCpuWd_same, mapCpuWd_other, mapCpuWd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuWd_gs, getCpuWd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuWd_id]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
