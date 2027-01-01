/-
  AutoPrize (autoprize.org), problem linux-sched-loadavg-fold-ewma-monotone-conv
  Accepted 2026-12-31, proof id 59697, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCpu_mem (k : Nat) (l : List CpuLoad) (e : CpuLoad) (h : getCpu k l = some e) : e ∈ l ∧ e.cpuId = k := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem getCpu_none (k : Nat) (l : List CpuLoad) (h : getCpu k l = none) : ∀ e ∈ l, e.cpuId ≠ k := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem getCpu_isNone (k : Nat) (l : List CpuLoad) (h : (getCpu k l).isSome = false) : getCpu k l = none := by
  induction l <;> first | grind [getCpu, Option.isSome] | grind (splits := 20) [getCpu, Option.isSome, Option.isSome]
theorem sumLastFolded_getCpu_le (k : Nat) (l : List CpuLoad) (e : CpuLoad) (h : getCpu k l = some e) : (e.lastFolded) ≤ sumLastFolded l := by
  induction l <;> first | grind [getCpu, sumLastFolded] | grind (splits := 20) [getCpu, sumLastFolded, Option.isSome]
theorem sumLastFolded_append (l m : List CpuLoad) : sumLastFolded (l ++ m) = sumLastFolded l + sumLastFolded m := by
  induction l <;> first | grind [sumLastFolded] | grind (splits := 20) [sumLastFolded, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getCpu_gs (cid : Nat) (l : List CpuLoad) (x : CpuLoad) (h : getCpu cid l = some x) : x ∈ l ∧ (x.cpuId == cid) := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem getCpu_gn (cid : Nat) (l : List CpuLoad) (h : getCpu cid l = none) : ∀ x ∈ l, ¬(x.cpuId == cid) := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumLastFolded_app_add  (l m : List CpuLoad) : sumLastFolded  (l ++ m) = sumLastFolded  l + sumLastFolded  m := by
  induction l <;> first | grind [sumLastFolded] | grind (splits := 20) [sumLastFolded, Option.isSome]
theorem mi (cid : Nat) (f : CpuLoad → CpuLoad) (hf : ∀ c, (f c).cpuId = c.cpuId) (l : List CpuLoad) : (l.map f).map (·.cpuId) = l.map (·.cpuId) := by
  induction l <;> simp_all
theorem nl (cid : Nat) (l : List CpuLoad) (h : cid ∉ l.map (·.cpuId)) (g : CpuLoad → CpuLoad) : l.map (fun x => if x.cpuId == cid then g x else x) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (a.cpuId == cid) = false := by simp; exact fun e => h.1 e.symm
    simp only [List.map_cons, this, ih h.2]; rfl
theorem sf (cid : Nat) (l : List CpuLoad) (c : CpuLoad) (hn : NoDupNat (l.map (·.cpuId))) (h : getCpu cid l = some c) : sumLastFolded (l.map (fun x => if x.cpuId == cid then { x with lastFolded := x.nrActive } else x)) + c.lastFolded = sumLastFolded l + c.nrActive := by
  induction l with
  | nil => simp [getCpu] at h
  | cons a t ih =>
    simp only [getCpu] at h; split at h
    · rename_i e; simp at h; subst h
      have e2 : a.cpuId = cid := by simpa using e
      have := nl cid t (by rw [← e2]; exact hn.1) (fun x => { x with lastFolded := x.nrActive })
      simp only [List.map_cons, e, if_true, this, sumLastFolded]; omega
    · rename_i e
      have := ih hn.2 h
      simp only [List.map_cons, sumLastFolded, if_neg e]; omega
theorem sg (cid nr : Nat) (l : List CpuLoad) : sumLastFolded (l.map (fun c => if c.cpuId == cid then { c with nrActive := nr } else c)) = sumLastFolded l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumLastFolded, ih]; split <;> rfl
theorem sa (l : List CpuLoad) (c : CpuLoad) : sumLastFolded (l ++ [c]) = sumLastFolded l + c.lastFolded := by
  induction l <;> simp_all [sumLastFolded, Nat.add_assoc]
theorem gn (cid : Nat) (l : List CpuLoad) (h : ¬(getCpu cid l).isSome = true) : cid ∉ l.map (·.cpuId) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [getCpu] at h; split at h
    · simp at h
    · rename_i e; simp at e
      simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun q => e q.symm, ih h⟩
theorem na (l : List Nat) (x : Nat) (h : NoDupNat l) (h2 : x ∉ l) : NoDupNat (l ++ [x]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at h2
    refine ⟨?_, ih h.2 h2.2⟩
    show a ∉ t ++ [x]
    rw [List.mem_append, List.mem_singleton, not_or]; exact ⟨h.1, fun e => h2.1 e.symm⟩
theorem step_ok (s : LoadAvgState) (op : LoadOp) (h : ValidLoadAvg s) : ValidLoadAvg (stepLoadAvg s op) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases op with
  | addCpu cid =>
    simp only [stepLoadAvg]; split
    · exact ⟨h1, h2, h3⟩
    · rename_i hc
      refine ⟨?_, ?_, h3⟩
      · show NoDupNat ((s.cpus ++ _).map _); rw [List.map_append]; exact na _ _ h1 (gn _ _ hc)
      · show s.calcLoadTasks = _; rw [sa]; simpa using h2
  | setCpuActive cid nr =>
    simp only [stepLoadAvg]; split
    · exact ⟨h1, h2, h3⟩
    · refine ⟨?_, ?_, h3⟩
      · show NoDupNat ((s.cpus.map _).map _); rw [mi cid _ (by intro c; (try dsimp only); split <;> rfl)]; exact h1
      · show s.calcLoadTasks = _; rw [sg]; exact h2
  | foldCpu cid =>
    simp only [stepLoadAvg]; split
    · exact ⟨h1, h2, h3⟩
    · rename_i c hc
      have hs := sf cid s.cpus c h1 hc
      refine ⟨?_, ?_, ?_⟩
      · show NoDupNat ((s.cpus.map _).map _); rw [mi cid _ (by intro c; (try dsimp only); split <;> rfl)]; exact h1
      · show s.calcLoadTasks + ((c.nrActive : Int) - (c.lastFolded : Int)) = ((sumLastFolded _ : Nat) : Int); (try dsimp only at hs ⊢); omega
      · show 0 ≤ s.calcLoadTasks + ((c.nrActive : Int) - (c.lastFolded : Int)); (try dsimp only at hs ⊢); omega
  | tickLoadAvg => exact ⟨h1, h2, h3⟩
theorem c1 (l e a : Nat) (he : isStdExp e) : (l = a → calcLoad l e a = a) ∧ (l < a → l < calcLoad l e a ∧ calcLoad l e a ≤ a) ∧ (a < l → a ≤ calcLoad l e a ∧ calcLoad l e a < l) := by
  rcases he with rfl | rfl | rfl <;> simp only [calcLoad, FIXED_1, EXP_1, EXP_5, EXP_15] <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> split <;> omega
theorem ci (e a : Nat) (he : isStdExp e) : ∀ k l, natDist l a ≤ k → calcLoadIter k l e a = a := by
  intro k
  induction k with
  | zero => intro l h; simp only [calcLoadIter]; simp only [natDist] at h; split at h <;> omega
  | succ k ih =>
    intro l h; simp only [calcLoadIter]; apply ih
    have := c1 l e a he
    simp only [natDist] at *
    rcases Nat.lt_trichotomy l a with q | q | q
    · have := this.2.1 q; split at h <;> split <;> omega
    · have := this.1 q; split <;> omega
    · have := this.2.2 q; split at h <;> split <;> omega
--nohint mi
--nohint nl
--nohint sf
--nohint sg
--nohint sa
--nohint gn
--nohint na
--nohint c1
--nohint ci


theorem run_ok (ops : List LoadOp) : ∀ s, ValidLoadAvg s → ValidLoadAvg (runLoadAvg s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidLoadAvg (initLoadAvg ) := by
  first | (simp [ValidLoadAvg, initLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]; done) | grind [ValidLoadAvg, initLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add] | (simp [ValidLoadAvg, initLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]; omega)
theorem reach_ok  (ops : List LoadOp) : ValidLoadAvg (runLoadAvg (initLoadAvg ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runLoadAvg (initLoadAvg ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLoadAvg, initLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]; done) | grind [ValidLoadAvg, initLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add] | (simp [ValidLoadAvg, initLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]; omega))
  · grind [ValidLoadAvg, stepLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]
  · grind [ValidLoadAvg, stepLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]
  · grind [ValidLoadAvg, stepLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]
  · grind [ValidLoadAvg, stepLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]
  · exact (c1 _ _ _ ‹_›).1 ‹_›
  · exact ci _ _ ‹_› _ _ ‹_›
  · grind [ValidLoadAvg, stepLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]
  · grind [ValidLoadAvg, stepLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]
  · grind [ValidLoadAvg, stepLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]
  · grind [ValidLoadAvg, stepLoadAvg, NoDupNat, FSHIFT, FIXED_1, EXP_1, EXP_5, EXP_15, isStdExp, natDist, calcLoad, calcLoadIter, getCpu, sumLastFolded, getCpu_mem, getCpu_none, getCpu_isNone, sumLastFolded_getCpu_le, sumLastFolded_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpu_gs, getCpu_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLastFolded_app_add]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
