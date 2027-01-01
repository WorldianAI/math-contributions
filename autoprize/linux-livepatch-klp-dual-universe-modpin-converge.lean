/-
  AutoPrize (autoprize.org), problem linux-livepatch-klp-dual-universe-modpin-converge
  Accepted 2026-12-31, proof id 59758, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getKlpTask_mem (k : Nat) (l : List KlpTask) (e : KlpTask) (h : getKlpTask k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [getKlpTask] | grind (splits := 20) [getKlpTask, Option.isSome]
theorem getKlpTask_none (k : Nat) (l : List KlpTask) (h : getKlpTask k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [getKlpTask] | grind (splits := 20) [getKlpTask, Option.isSome]
theorem getKlpTask_isNone (k : Nat) (l : List KlpTask) (h : (getKlpTask k l).isSome = false) : getKlpTask k l = none := by
  induction l <;> first | grind [getKlpTask, Option.isSome] | grind (splits := 20) [getKlpTask, Option.isSome, Option.isSome]
theorem mapKlpTask_mem (k : Nat) (fn : KlpTask → KlpTask) (l : List KlpTask) (x : KlpTask) (h : x ∈ mapKlpTask k fn l) : x ∈ l ∨ ∃ e, getKlpTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getKlpTask, mapKlpTask] | grind (splits := 20) [getKlpTask, mapKlpTask, Option.isSome]
theorem mapKlpTask_same (k : Nat) (fn : KlpTask → KlpTask) (l : List KlpTask) (hf : ∀ e, (fn e).tid = e.tid) : getKlpTask k (mapKlpTask k fn l) = (getKlpTask k l).map fn := by
  induction l <;> first | grind [getKlpTask, mapKlpTask] | grind (splits := 20) [getKlpTask, mapKlpTask, Option.isSome]
theorem mapKlpTask_other (k j : Nat) (fn : KlpTask → KlpTask) (l : List KlpTask) (hf : ∀ e, (fn e).tid = e.tid) (h : j ≠ k) : getKlpTask j (mapKlpTask k fn l) = getKlpTask j l := by
  induction l <;> first | grind [getKlpTask, mapKlpTask] | grind (splits := 20) [getKlpTask, mapKlpTask, Option.isSome]
theorem mapKlpTask_length (k : Nat) (fn : KlpTask → KlpTask) (l : List KlpTask) : (mapKlpTask k fn l).length = l.length := by
  induction l <;> first | grind [mapKlpTask] | grind (splits := 20) [mapKlpTask, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getKlpTask_gs (tid : Nat) (l : List KlpTask) (x : KlpTask) (h : getKlpTask tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [getKlpTask] | grind (splits := 20) [getKlpTask, Option.isSome]
theorem getKlpTask_gn (tid : Nat) (l : List KlpTask) (h : getKlpTask tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [getKlpTask] | grind (splits := 20) [getKlpTask, Option.isSome]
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
theorem NoDupNat_tid_ap_id (a : KlpTask) (l : List KlpTask) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapKlpTask_tid_s_hh (tid : Nat) (f : KlpTask → KlpTask) (l : List KlpTask) (hf_f : ∀ x, (f x).tid = x.tid) : ((mapKlpTask tid f l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [mapKlpTask]
  | cons a0 t ih =>
    simp only [mapKlpTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_mapKlpTask_id (tid : Nat) (f : KlpTask → KlpTask) (l : List KlpTask) (hf_f : ∀ x, (f x).tid = x.tid) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((mapKlpTask tid f l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapKlpTask_tid_s_hh tid f l hf_f)
--w100

theorem step_ok (s : KlpState) (op : KlpOp) (h : ValidKlp s) : ValidKlp (stepKlp s op) := by
  simp only [ValidKlp] at h
  cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKlp]); (repeat' apply And.intro) <;> first | omega | grind [ValidKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id] | grind (splits := 20) [ValidKlp, Option.isSome, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id, cases PatchState] | (simp_all; done) | ((cases hq0 : s.targetState <;> cases hq1 : s.currentUniverse) <;> simp_all [Option.isSome] <;> grind [ValidKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id, cases PatchState]) | ((cases hq0 : s.targetState <;> cases hq1 : s.currentUniverse) <;> grind [ValidKlp, Option.isSome, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id, cases PatchState]) | (simp_all [Option.isSome]; grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]) | grind (splits := 25) (ematch := 10) [ValidKlp, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id, cases PatchState]))
theorem run_ok (ops : List KlpOp) : ∀ s, ValidKlp s → ValidKlp (runKlp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidKlp (initKlp ) := by
  first | (simp [ValidKlp, initKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]; done) | grind [ValidKlp, initKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id] | (simp [ValidKlp, initKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]; omega)
theorem reach_ok  (ops : List KlpOp) : ValidKlp (runKlp (initKlp ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runKlp (initKlp ) ops

theorem rap (a b : List KlpOp) : ∀ s, runKlp s (a ++ b) = runKlp (runKlp s a) b := by
  induction a with
  | nil => intro s; rfl
  | cons o t ih => intro s; exact ih _
theorem gk (d r : List KlpTask) (t : KlpTask) (h : ∀ x ∈ d, x.tid ≠ t.tid) : getKlpTask t.tid (d ++ t :: r) = some t := by
  induction d with
  | nil => simp [getKlpTask]
  | cons a q ih => have := h a (by simp); simp only [List.cons_append, getKlpTask]; rw [if_neg (by simpa using this)]; exact ih (fun x hx => h x (by simp [hx]))
theorem mk (f : KlpTask → KlpTask) (d r : List KlpTask) (t : KlpTask) (h : ∀ x ∈ d, x.tid ≠ t.tid) : mapKlpTask t.tid f (d ++ t :: r) = d ++ f t :: r := by
  induction d with
  | nil => simp [mapKlpTask]
  | cons a q ih => have := h a (by simp); simp only [List.cons_append, mapKlpTask]; rw [if_neg (by simpa using this), ih (fun x hx => h x (by simp [hx]))]
theorem ndm (d r : List KlpTask) (t : KlpTask) (h : NoDupNat ((d ++ t :: r).map (·.tid))) : ∀ x ∈ d, x.tid ≠ t.tid := by
  induction d with
  | nil => simp
  | cons a q ih => intro x hx; rcases List.mem_cons.1 hx with e | e
                   · subst e; intro c; refine h.1 (List.mem_map.2 ⟨t, ?_, c.symm⟩); exact List.mem_append_right _ (by simp)
                   · exact ih h.2 x e
theorem cvg (g : PatchState) (l : List KlpTask) : ∀ (d : List KlpTask) (s : KlpState), s.tasks = d ++ l → s.transitionActive = true → s.targetState = g → (∀ t ∈ d, t.patchState = g) → NoDupNat ((d ++ l).map (·.tid)) → (∀ t ∈ l, t.patchState ≠ g → t.onPatchedStack = false ∧ t.inSafeTransition = true) → (runKlp s (switchUnmatchedOps g l)).transitionActive = true ∧ (runKlp s (switchUnmatchedOps g l)).targetState = g ∧ ∀ t ∈ (runKlp s (switchUnmatchedOps g l)).tasks, t.patchState = g := by
  induction l with
  | nil => intro d s h1 h2 h3 h4 _ _; simp only [switchUnmatchedOps, runKlp]; refine ⟨h2, h3, fun t ht => h4 t ?_⟩; rw [h1] at ht; simpa using ht
  | cons a r ih =>
    intro d s h1 h2 h3 h4 h5 h6
    have hn := ndm _ _ _ h5
    by_cases c : a.patchState = g
    · have e : switchUnmatchedOps g (a :: r) = switchUnmatchedOps g r := by simp [switchUnmatchedOps, c]
      rw [e]; refine ih (d ++ [a]) s (by simp [h1]) h2 h3 (fun t ht => ?_) (by simpa using h5) (fun t ht => h6 t (by simp [ht]))
      rcases List.mem_append.1 ht with q | q
      · exact h4 t q
      · simp at q; rw [q]; exact c
    · have e : switchUnmatchedOps g (a :: r) = KlpOp.trySwitchTask a.tid :: switchUnmatchedOps g r := by simp [switchUnmatchedOps, c]
      have q := h6 a (by simp) c
      have hs : stepKlp s (.trySwitchTask a.tid) = { s with tasks := d ++ { a with patchState := g } :: r, switchCount := s.switchCount + 1 } := by
        simp [stepKlp, h2, h1, gk _ _ _ hn, h3, c, q.1, q.2, mk _ _ _ _ hn]
      rw [e]; simp only [runKlp]; rw [hs]
      refine ih (d ++ [{ a with patchState := g }]) _ (by simp) h2 h3 (fun t ht => ?_) (by simpa using h5) (fun t ht => h6 t (by simp [ht]))
      rcases List.mem_append.1 ht with q | q
      · exact h4 t q
      · simp at q; rw [q]
theorem fin (s : KlpState) (hv : ValidKlp s) (h : s.transitionActive = true) (h6 : ∀ t ∈ s.tasks, t.patchState ≠ s.targetState → t.onPatchedStack = false ∧ t.inSafeTransition = true) : (runKlp s (switchUnmatchedOps s.targetState s.tasks ++ [KlpOp.completeTransition])).transitionActive = false ∧ (runKlp s (switchUnmatchedOps s.targetState s.tasks ++ [KlpOp.completeTransition])).currentUniverse = s.targetState ∧ (runKlp s (switchUnmatchedOps s.targetState s.tasks ++ [KlpOp.completeTransition])).modulePinned = (s.targetState == PatchState.patched) ∧ ∀ t ∈ (runKlp s (switchUnmatchedOps s.targetState s.tasks ++ [KlpOp.completeTransition])).tasks, t.patchState = s.targetState := by
  obtain ⟨a, b, c⟩ := cvg s.targetState s.tasks [] s rfl h rfl (by simp) hv.1 h6
  rw [rap]; generalize runKlp s (switchUnmatchedOps s.targetState s.tasks) = m at *
  have e : allInPatchState m.targetState m.tasks = true := by simp only [allInPatchState, List.all_eq_true]; intro t ht; rw [c t ht, b]; simp
  simp only [runKlp, stepKlp, a, e]; simp [b]; exact c
--nohint rap
--nohint gk
--nohint mk
--nohint ndm
--nohint cvg
--nohint fin

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKlp, initKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]; done) | grind [ValidKlp, initKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id] | (simp [ValidKlp, initKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]; omega))
  · grind [ValidKlp, stepKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]
  · grind [ValidKlp, stepKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]
  · grind [ValidKlp, stepKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]
  · grind [ValidKlp, stepKlp, flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]
  · rename_i s hv h h6
    exact (fin s hv h h6).1
  · rename_i s hv h h6
    exact (fin s hv h h6).2.1
  · rename_i s hv h h6
    exact (fin s hv h h6).2.2.1
  · rename_i s hv h h6 t ht
    exact (fin s hv h h6).2.2.2 t ht
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> first | rfl | grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> first | rfl | grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> first | rfl | grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> first | rfl | grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKlp]) <;> (repeat' split) <;> first | rfl | grind [flipPatch, NoDupNat, getKlpTask, mapKlpTask, allInPatchState, switchUnmatchedOps, getKlpTask_mem, getKlpTask_none, getKlpTask_isNone, mapKlpTask_mem, mapKlpTask_same, mapKlpTask_other, mapKlpTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getKlpTask_gs, getKlpTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapKlpTask_id]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
