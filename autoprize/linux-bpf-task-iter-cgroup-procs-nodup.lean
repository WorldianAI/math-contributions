/-
  AutoPrize (autoprize.org), problem linux-bpf-task-iter-cgroup-procs-nodup
  Accepted 2026-12-31, proof id 59788, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getTask_mem (k : Nat) (l : List TaskEntry) (e : TaskEntry) (h : getTask k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_none (k : Nat) (l : List TaskEntry) (h : getTask k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_isNone (k : Nat) (l : List TaskEntry) (h : (getTask k l).isSome = false) : getTask k l = none := by
  induction l <;> first | grind [getTask, Option.isSome] | grind (splits := 20) [getTask, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getTask_gs (tid : Nat) (l : List TaskEntry) (x : TaskEntry) (h : getTask tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_gn (tid : Nat) (l : List TaskEntry) (h : getTask tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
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
theorem NoDupNat_tid_ap_id (a : TaskEntry) (l : List TaskEntry) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
--w95
theorem mt (f : TaskEntry → TaskEntry) (hf : ∀ x, (f x).tid = x.tid) (l : List TaskEntry) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((l.map f).map (·.tid)) := by
  have e : (l.map f).map (·.tid) = l.map (·.tid) := by rw [List.map_map]; apply List.map_congr_left; intro x _; exact hf x
  rw [e]; exact h
theorem mu (f : TaskEntry → TaskEntry) (hf : ∀ x, (f x).tid = x.tid) (l : List TaskEntry) (h : NoDupNat (l.map (·.tid))) : NoDupNat (l.map ((fun x => x.tid) ∘ f)) := by
  have q := mt f hf l h; rw [List.map_map] at q; exact q
theorem sb (l m : List TaskEntry) (hs : l.Sublist m) (h : NoDupNat (m.map (·.tid))) : NoDupNat (l.map (·.tid)) := by
  induction hs with
  | slnil => trivial
  | cons a _ ih => exact ih h.2
  | cons_cons a s ih => refine ⟨fun q => h.1 ?_, ih h.2⟩; obtain ⟨x, h1, h2⟩ := List.mem_map.1 q; exact List.mem_map.2 ⟨x, s.subset h1, h2⟩
theorem sf (p : TaskEntry → Bool) (l : List TaskEntry) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((l.filter p).map (·.tid)) := sb _ _ List.filter_sublist h
theorem gn (k : Nat) (l : List TaskEntry) (h : (getTask k l).isSome = false) : k ∉ l.map (·.tid) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [getTask] at h; split at h
                   · cases h
                   · rename_i c; simp at c; have := ih h; simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun q => c q.symm, this⟩
theorem na (l : List Nat) (x : Nat) (h : NoDupNat l) (hx : x ∉ l) : NoDupNat (l ++ [x]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih => simp at hx; exact ⟨by simp [h.1]; omega, ih h.2 hx.2⟩
theorem tk (l y : List TaskEntry) (c : Nat) (t : TaskEntry) (hy : y = l.take c) (h : l[c]? = some t) : y ++ [t] = l.take (c + 1) ∧ c < l.length := by
  refine ⟨?_, ?_⟩
  · rw [List.take_add_one, h, hy]; rfl
  · exact (List.getElem?_eq_some_iff.1 h).1
theorem ty (l y : List TaskEntry) (c : Nat) (t : TaskEntry) (hy : y = l.take c) (h : l[c]? = some t) (hd : NoDupNat (l.map (·.tid))) : NoDupNat ((y ++ [t]).map (·.tid)) := by
  rw [(tk _ _ _ _ hy h).1]; exact sb _ _ (List.take_sublist _ _) hd
theorem tz (l y : List TaskEntry) (c : Nat) (t : TaskEntry) (hy : y = l.take c) (h : l[c]? = some t) (hd : NoDupNat (l.map (·.tid))) : NoDupNat (y.map (·.tid) ++ [t.tid]) := by
  have q := ty _ _ _ _ hy h hd; simpa using q
--nohint mt
--nohint mu
--nohint sb
--nohint tk
--nohint ty
--nohint tz
--stepalt refine mu _ ?_ _ h.1; intro x; dsimp only; split <;> simp_all
--stepalt refine mt _ ?_ _ h.1; intro x; dsimp only; split <;> simp_all
--stepalt exact ty _ _ _ _ h.2.2.2.2.1 (by assumption) h.2.1
--stepalt exact tz _ _ _ _ h.2.2.2.2.1 (by assumption) h.2.1
--stepalt exact (tk _ _ _ _ h.2.2.2.2.1 (by assumption)).1
--stepalt exact (tk _ _ _ _ h.2.2.2.2.1 (by assumption)).2
--stepalt exact mt _ (fun x => by dsimp only; split <;> rfl) _ h.1
--stepalt exact mt _ (fun x => by split <;> rfl) _ h.1

theorem step_ok (s : TaskIterState) (op : TaskIterOp) (h : ValidTaskIter s) : ValidTaskIter (stepTaskIter s op) := by
  simp only [ValidTaskIter] at h
  cases op <;> (try simp only [stepTaskIter]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTaskIter]); (repeat' apply And.intro) <;> first | omega | (refine mu _ ?_ _ h.1; intro x; dsimp only; split <;> simp_all) | (refine mt _ ?_ _ h.1; intro x; dsimp only; split <;> simp_all) | (exact ty _ _ _ _ h.2.2.2.2.1 (by assumption) h.2.1) | (exact tz _ _ _ _ h.2.2.2.2.1 (by assumption) h.2.1) | (exact (tk _ _ _ _ h.2.2.2.2.1 (by assumption)).1) | (exact (tk _ _ _ _ h.2.2.2.2.1 (by assumption)).2) | (exact mt _ (fun x => by dsimp only; split <;> rfl) _ h.1) | (exact mt _ (fun x => by split <;> rfl) _ h.1) | grind [ValidTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na] | grind (splits := 20) [ValidTaskIter, Option.isSome, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]) | ((skip) <;> grind [ValidTaskIter, Option.isSome, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]) | (simp_all [Option.isSome]; grind [NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]) | grind (splits := 25) (ematch := 10) [ValidTaskIter, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]))
theorem run_ok (ops : List TaskIterOp) : ∀ s, ValidTaskIter s → ValidTaskIter (runTaskIter s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTaskIter (initTaskIter ) := by
  first | (simp [ValidTaskIter, initTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]; done) | grind [ValidTaskIter, initTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na] | (simp [ValidTaskIter, initTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]; omega)
theorem reach_ok  (ops : List TaskIterOp) : ValidTaskIter (runTaskIter (initTaskIter ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTaskIter (initTaskIter ) ops

theorem it (k : Nat) : ∀ s : TaskIterState, s.iterActive = true → s.yielded = s.snapshot.take s.cursor → s.cursor + k ≤ s.snapshot.length → (iterNextN k s).yielded = s.snapshot.take (s.cursor + k) ∧ (iterNextN k s).cursor = s.cursor + k := by
  induction k with
  | zero => intro s _ h _; exact ⟨h, rfl⟩
  | succ k ih =>
    intro s h h1 h2; have hl : s.cursor < s.snapshot.length := by omega
    have e : stepTaskIter s .iterNext = { s with cursor := s.cursor + 1, yielded := s.yielded ++ [s.snapshot[s.cursor]], totalYielded := s.totalYielded + 1 } := by simp [stepTaskIter, h, List.getElem?_eq_getElem hl]
    simp only [iterNextN, e]
    have q := ih { s with cursor := s.cursor + 1, yielded := s.yielded ++ [s.snapshot[s.cursor]], totalYielded := s.totalYielded + 1 } h ((tk _ _ _ _ h1 (List.getElem?_eq_getElem hl)).1) (by dsimp only; omega)
    dsimp only at q; rw [show s.cursor + (k + 1) = s.cursor + 1 + k by omega]; exact q
theorem i0 (s : TaskIterState) (hv : ValidTaskIter s) (h : s.iterActive = true) (h1 : s.cursor = 0) : (iterNextN s.snapshot.length s).yielded = s.snapshot ∧ (iterNextN s.snapshot.length s).cursor = s.snapshot.length := by
  have q := it s.snapshot.length s h hv.2.2.2.2.1 (by omega); rw [h1, Nat.zero_add, List.take_length] at q; exact q
--nohint it
--nohint i0

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTaskIter, initTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]; done) | grind [ValidTaskIter, initTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na] | (simp [ValidTaskIter, initTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]; omega))
  · grind [ValidTaskIter, stepTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]
  · grind [ValidTaskIter, stepTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]
  · grind [ValidTaskIter, stepTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]
  · grind [ValidTaskIter, stepTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]
  · grind [ValidTaskIter, stepTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]
  · grind [ValidTaskIter, stepTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]
  · grind [ValidTaskIter, stepTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]
  · grind [ValidTaskIter, stepTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]
  · grind [ValidTaskIter, stepTaskIter, NoDupNat, getTask, matchesIter, iterNextN, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, sf, gn, na]
  · rename_i s hv h h1
    exact (i0 s hv h h1).1
  · rename_i s hv h h1
    exact (i0 s hv h h1).2
  · rename_i s hv h h1
    rw [(i0 s hv h h1).1]; exact hv.2.1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
