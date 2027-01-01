/-
  AutoPrize (autoprize.org), problem linux-fs-fanotify-perm-event-allow-deny-close-safety
  Accepted 2026-12-31, proof id 59692, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFanEvent_mem (k : Nat) (l : List FanPermEvent) (e : FanPermEvent) (h : findFanEvent k l = some e) : e ∈ l ∧ e.eid = k := by
  induction l <;> first | grind [findFanEvent] | grind (splits := 20) [findFanEvent, Option.isSome]
theorem findFanEvent_none (k : Nat) (l : List FanPermEvent) (h : findFanEvent k l = none) : ∀ e ∈ l, e.eid ≠ k := by
  induction l <;> first | grind [findFanEvent] | grind (splits := 20) [findFanEvent, Option.isSome]
theorem findFanEvent_isNone (k : Nat) (l : List FanPermEvent) (h : (findFanEvent k l).isSome = false) : findFanEvent k l = none := by
  induction l <;> first | grind [findFanEvent, Option.isSome] | grind (splits := 20) [findFanEvent, Option.isSome, Option.isSome]
theorem findFanEvent_uniq (l : List FanPermEvent) (e : FanPermEvent) (hn : NoDupEids l) (h : e ∈ l) : findFanEvent e.eid l = some e := by
  induction l <;> first | grind [findFanEvent, NoDupEids] | grind (splits := 20) [findFanEvent, NoDupEids, Option.isSome]
theorem updFanEvent_mem (k : Nat) (fn : FanPermEvent → FanPermEvent) (l : List FanPermEvent) (x : FanPermEvent) (h : x ∈ updFanEvent k fn l) : x ∈ l ∨ ∃ e, findFanEvent k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFanEvent, updFanEvent] | grind (splits := 20) [findFanEvent, updFanEvent, Option.isSome]
theorem updFanEvent_same (k : Nat) (fn : FanPermEvent → FanPermEvent) (l : List FanPermEvent) (hf : ∀ e, (fn e).eid = e.eid) : findFanEvent k (updFanEvent k fn l) = (findFanEvent k l).map fn := by
  induction l <;> first | grind [findFanEvent, updFanEvent] | grind (splits := 20) [findFanEvent, updFanEvent, Option.isSome]
theorem updFanEvent_other (k j : Nat) (fn : FanPermEvent → FanPermEvent) (l : List FanPermEvent) (hf : ∀ e, (fn e).eid = e.eid) (h : j ≠ k) : findFanEvent j (updFanEvent k fn l) = findFanEvent j l := by
  induction l <;> first | grind [findFanEvent, updFanEvent] | grind (splits := 20) [findFanEvent, updFanEvent, Option.isSome]
theorem updFanEvent_memk (k : Nat) (fn : FanPermEvent → FanPermEvent) (l : List FanPermEvent) (x : FanPermEvent) (hf : ∀ e, (fn e).eid = e.eid) (hn : NoDupEids l) (h : x ∈ updFanEvent k fn l) : (x ∈ l ∧ x.eid ≠ k) ∨ ∃ e, findFanEvent k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFanEvent, updFanEvent, NoDupEids, updFanEvent_mem, findFanEvent_mem] | grind (splits := 20) [findFanEvent, updFanEvent, NoDupEids, updFanEvent_mem, findFanEvent_mem, Option.isSome]
theorem updFanEvent_length (k : Nat) (fn : FanPermEvent → FanPermEvent) (l : List FanPermEvent) : (updFanEvent k fn l).length = l.length := by
  induction l <;> first | grind [updFanEvent] | grind (splits := 20) [updFanEvent, Option.isSome]
theorem NoDupEids_updFanEvent (k : Nat) (fn : FanPermEvent → FanPermEvent) (l : List FanPermEvent) (hf : ∀ e, (fn e).eid = e.eid) (h : NoDupEids l) : NoDupEids (updFanEvent k fn l) := by
  induction l <;> first | grind [updFanEvent, NoDupEids, findFanEvent_mem, updFanEvent_mem] | grind (splits := 20) [updFanEvent, NoDupEids, findFanEvent_mem, updFanEvent_mem, Option.isSome]
theorem NoDupEids_append (l : List FanPermEvent) (a : FanPermEvent) (h : NoDupEids l) (h2 : ∀ x ∈ l, x.eid ≠ a.eid) : NoDupEids (l ++ [a]) := by
  induction l <;> first | grind [NoDupEids] | grind (splits := 20) [NoDupEids, Option.isSome]
theorem autoAllowAll_len_le  (l : List FanPermEvent) : (autoAllowAll  l).length ≤ l.length := by
  induction l <;> first | grind [autoAllowAll] | grind (splits := 20) [autoAllowAll, Option.isSome]
theorem autoAllowAll_len_eq  (l : List FanPermEvent) : (autoAllowAll  l).length = l.length := by
  induction l <;> first | grind [autoAllowAll] | grind (splits := 20) [autoAllowAll, Option.isSome]
theorem autoAllowAll_key  (l : List FanPermEvent) (x : FanPermEvent) (h : x ∈ autoAllowAll  l) : ∃ y ∈ l, y.eid = x.eid := by
  induction l <;> first | grind [autoAllowAll] | grind (splits := 20) [autoAllowAll, Option.isSome]
theorem NoDupEids_autoAllowAll_p  (l : List FanPermEvent) (h : NoDupEids l) : NoDupEids (autoAllowAll  l) := by
  induction l <;> first | grind [autoAllowAll, NoDupEids, autoAllowAll_key] | grind (splits := 20) [autoAllowAll, NoDupEids, autoAllowAll_key, Option.isSome]
theorem NoDupEids_cat_eid (l m : List FanPermEvent) : NoDupEids (l ++ m) ↔ NoDupEids l ∧ NoDupEids m ∧ ∀ x ∈ l, ∀ y ∈ m, x.eid ≠ y.eid := by
  induction l <;> first | grind [NoDupEids] | grind (splits := 20) [NoDupEids, Option.isSome]
theorem findFanEvent_gs (eid : Nat) (l : List FanPermEvent) (x : FanPermEvent) (h : findFanEvent eid l = some x) : x ∈ l ∧ (x.eid == eid) := by
  induction l <;> first | grind [findFanEvent] | grind (splits := 20) [findFanEvent, Option.isSome]
theorem findFanEvent_gn (eid : Nat) (l : List FanPermEvent) (h : findFanEvent eid l = none) : ∀ x ∈ l, ¬(x.eid == eid) := by
  induction l <;> first | grind [findFanEvent] | grind (splits := 20) [findFanEvent, Option.isSome]
theorem countPermState_app_add (st : PermState) (l m : List FanPermEvent) : countPermState st (l ++ m) = countPermState st l + countPermState st m := by
  induction l <;> first | grind [countPermState] | grind (splits := 20) [countPermState, Option.isSome]
theorem countPermState_updFanEvent (st : PermState) (k : Nat) (fn : FanPermEvent → FanPermEvent) (l : List FanPermEvent) (e : FanPermEvent) (h : findFanEvent k l = some e) : countPermState st (updFanEvent k fn l) + ((if e.state == st then 1 else 0)) = countPermState st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findFanEvent, updFanEvent, countPermState] | grind (splits := 20) [findFanEvent, updFanEvent, countPermState, Option.isSome]
theorem countPermState_findFanEvent_ge (st : PermState) (k : Nat) (l : List FanPermEvent) (e : FanPermEvent) (h : findFanEvent k l = some e) : ((if e.state == st then 1 else 0)) ≤ countPermState st l := by
  induction l <;> first | grind [findFanEvent, countPermState] | grind (splits := 20) [findFanEvent, countPermState, Option.isSome]
theorem NoDupEids_n_hh (l : List FanPermEvent) : (NoDupEids l) ↔ (l.map (·.eid)).Nodup := by
  induction l with
  | nil => simp [NoDupEids]
  | cons a0 t ih => simp only [NoDupEids, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupEids_ap_id (a : FanPermEvent) (l : List FanPermEvent) (h : NoDupEids l) (h2 : ∀ x ∈ l, x.eid ≠ a.eid) : NoDupEids (l ++ [a]) := by
  rw [NoDupEids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updFanEvent_eid_s_hh (eid : Nat) (fn : FanPermEvent → FanPermEvent) (l : List FanPermEvent) (hf_fn : ∀ x, (fn x).eid = x.eid) : ((updFanEvent eid fn l).map (·.eid)).Sublist (l.map (·.eid)) := by
  induction l with
  | nil => simp [updFanEvent]
  | cons a0 t ih =>
    simp only [updFanEvent, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupEids_updFanEvent_id (eid : Nat) (fn : FanPermEvent → FanPermEvent) (l : List FanPermEvent) (hf_fn : ∀ x, (fn x).eid = x.eid) (h : NoDupEids l) : NoDupEids (updFanEvent eid fn l) := by
  rw [NoDupEids_n_hh] at h ⊢; exact h.sublist (updFanEvent_eid_s_hh eid fn l hf_fn)
theorem autoAllowAll_eid_s_hh  (l : List FanPermEvent) : ((autoAllowAll l).map (·.eid)).Sublist (l.map (·.eid)) := by
  induction l with
  | nil => simp [autoAllowAll]
  | cons a0 t ih =>
    simp only [autoAllowAll, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupEids_autoAllowAll_id  (l : List FanPermEvent) (h : NoDupEids l) : NoDupEids (autoAllowAll l) := by
  rw [NoDupEids_n_hh] at h ⊢; exact h.sublist (autoAllowAll_eid_s_hh  l)
theorem cg (eid : Nat) (l : List FanPermEvent) (e : FanPermEvent) (h : findFanEvent eid l = some e) : 1 ≤ countPermState e.state l := by
  induction l with
  | nil => simp [findFanEvent] at h
  | cons a t ih =>
    simp only [findFanEvent] at h; split at h
    · simp at h; subst h; simp only [countPermState, beq_self_eq_true, if_true]; omega
    · have := ih h; simp only [countPermState]; omega
theorem ul (eid : Nat) (f : FanPermEvent → FanPermEvent) (l : List FanPermEvent) : (updFanEvent eid f l).length = l.length := by
  induction l <;> grind [updFanEvent]
theorem aa (l : List FanPermEvent) : countPermState .pending (autoAllowAll l) = 0 ∧ countPermState .delivered (autoAllowAll l) = 0 ∧ countPermState .denied (autoAllowAll l) = countPermState .denied l ∧ countPermState .allowed (autoAllowAll l) = countPermState .allowed l + countPermState .pending l + countPermState .delivered l := by
  induction l with
  | nil => simp [autoAllowAll, countPermState]
  | cons a t ih => cases h : a.state <;> simp_all [autoAllowAll, countPermState] <;> omega
theorem cu (p : PermState) (eid : Nat) (f : FanPermEvent → FanPermEvent) (l : List FanPermEvent) (e : FanPermEvent) (h : findFanEvent eid l = some e) : countPermState p (updFanEvent eid f l) + (if e.state == p then 1 else 0) = countPermState p l + (if (f e).state == p then 1 else 0) := by
  induction l with
  | nil => simp [findFanEvent] at h
  | cons a t ih =>
    simp only [findFanEvent] at h; split at h
    · rename_i q; simp at h; subst h
      simp only [updFanEvent, q, if_true, countPermState]; omega
    · rename_i q
      have := ih h
      simp only [updFanEvent, q, countPermState]; simp only [Bool.false_eq_true, if_false, countPermState]; omega
theorem fo (i j : Nat) (f : FanPermEvent → FanPermEvent) (hf : ∀ x, (f x).eid = x.eid) (l : List FanPermEvent) (h : i ≠ j) : findFanEvent i (updFanEvent j f l) = findFanEvent i l := by
  induction l <;> grind [findFanEvent, updFanEvent]
theorem fa (i : Nat) (l : List FanPermEvent) (e : FanPermEvent) (h : findFanEvent i l = some e) (hs : e.state = .allowed ∨ e.state = .denied) : findFanEvent i (autoAllowAll l) = some e := by
  induction l with
  | nil => simp [findFanEvent] at h
  | cons a t ih =>
    simp only [findFanEvent] at h
    simp only [autoAllowAll, findFanEvent]
    split at h
    · rename_i c; simp at h; subst h
      rcases hs with hs | hs <;> simp [hs, c]
    · rename_i c
      have : (match a.state with | .pending | .delivered => { a with state := .allowed } | .allowed | .denied => a : FanPermEvent).eid = a.eid := by cases a.state <;> rfl
      cases q : a.state <;> simp_all
theorem sk (s : FanotifyState) (op : FanotifyOp) (i : Nat) (e : FanPermEvent) (h : findFanEvent i s.events = some e) (hs : e.state = .allowed ∨ e.state = .denied) : findFanEvent i (stepFanotify s op).events = some e := by
  cases op with
  | enqueuePerm j n =>
    simp only [stepFanotify]; split
    · exact h
    · rename_i c; simp only [findFanEvent]; split
      · rename_i d; simp at d; subst d; simp [h] at c
      · exact h
  | readEvent j =>
    simp only [stepFanotify]; split
    · exact h
    · split
      · exact h
      · rename_i x hx; split
        · exact h
        · rename_i c; simp at c
          dsimp only; rw [fo]
          · exact h
          · intro x; rfl
          · intro q; subst q; rw [h] at hx; simp at hx; subst hx; simp [c] at hs
  | writeResponse j r =>
    simp only [stepFanotify]; split
    · exact h
    · split
      · exact h
      · rename_i x hx; split
        · exact h
        · rename_i c; simp at c
          have q : i ≠ j := by intro q; subst q; rw [h] at hx; simp at hx; subst hx; simp [c] at hs
          cases r
          · exact (fo i j (fun x => { x with state := .allowed }) (fun _ => rfl) _ q).trans h
          · exact (fo i j (fun x => { x with state := .denied }) (fun _ => rfl) _ q).trans h
  | closeGroup =>
    simp only [stepFanotify]; split
    · exact h
    · exact fa _ _ _ h hs
theorem sr (ops : List FanotifyOp) (i : Nat) (e : FanPermEvent) (hs : e.state = .allowed ∨ e.state = .denied) : ∀ s, findFanEvent i s.events = some e → findFanEvent i (runFanotify s ops).events = some e := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (sk s a i e h hs)
--nohint fo
--nohint fa
--nohint sk
--nohint sr

theorem step_ok (s : FanotifyState) (op : FanotifyOp) (h : ValidFanotify s) : ValidFanotify (stepFanotify s op) := by
  simp only [ValidFanotify] at h
  cases op <;> (try simp only [stepFanotify]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFanotify]); (repeat' apply And.intro) <;> first | omega | grind [ValidFanotify, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu] | grind (splits := 20) [ValidFanotify, Option.isSome, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu, cases PermState, cases PermResponse] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidFanotify, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu, cases PermState, cases PermResponse]) | ((skip) <;> grind [ValidFanotify, Option.isSome, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu, cases PermState, cases PermResponse]) | (simp_all [Option.isSome]; grind [findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]) | grind (splits := 25) (ematch := 10) [ValidFanotify, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu, cases PermState, cases PermResponse]))
theorem run_ok (ops : List FanotifyOp) : ∀ s, ValidFanotify s → ValidFanotify (runFanotify s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFanotify (initFanotify ) := by
  first | (simp [ValidFanotify, initFanotify, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; done) | grind [ValidFanotify, initFanotify, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu] | (simp [ValidFanotify, initFanotify, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; omega)
theorem reach_ok  (ops : List FanotifyOp) : ValidFanotify (runFanotify (initFanotify ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFanotify (initFanotify ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFanotify, initFanotify, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; done) | grind [ValidFanotify, initFanotify, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu] | (simp [ValidFanotify, initFanotify, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; omega))
  · (simp_all [findFanEvent, updFanEvent, countPermState, autoAllowAll, initFanotify, stepFanotify, runFanotify, NoDupEids, ValidFanotify, fanotifyWitnessTrace, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; done)
  · (simp_all [findFanEvent, updFanEvent, countPermState, autoAllowAll, initFanotify, stepFanotify, runFanotify, NoDupEids, ValidFanotify, fanotifyWitnessTrace, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; done)
  · (simp_all [findFanEvent, updFanEvent, countPermState, autoAllowAll, initFanotify, stepFanotify, runFanotify, NoDupEids, ValidFanotify, fanotifyWitnessTrace, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; done)
  · (simp_all [findFanEvent, updFanEvent, countPermState, autoAllowAll, initFanotify, stepFanotify, runFanotify, NoDupEids, ValidFanotify, fanotifyWitnessTrace, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; done)
  · (simp_all [findFanEvent, updFanEvent, countPermState, autoAllowAll, initFanotify, stepFanotify, runFanotify, NoDupEids, ValidFanotify, fanotifyWitnessTrace, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; done)
  · (simp_all [findFanEvent, updFanEvent, countPermState, autoAllowAll, initFanotify, stepFanotify, runFanotify, NoDupEids, ValidFanotify, fanotifyWitnessTrace, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; done)
  · (simp_all [findFanEvent, updFanEvent, countPermState, autoAllowAll, initFanotify, stepFanotify, runFanotify, NoDupEids, ValidFanotify, fanotifyWitnessTrace, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]; done)
  · grind [ValidFanotify, stepFanotify, findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]
  · exact ⟨_, sr _ _ _ ‹_› _ ‹_›, rfl⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFanotify]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFanotify]) <;> (repeat' split) <;> first | rfl | grind [findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFanotify]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFanotify]) <;> (repeat' split) <;> first | rfl | grind [findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFanotify]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFanotify]) <;> (repeat' split) <;> first | rfl | grind [findFanEvent, updFanEvent, countPermState, autoAllowAll, NoDupEids, findFanEvent_mem, findFanEvent_none, findFanEvent_isNone, findFanEvent_uniq, updFanEvent_mem, updFanEvent_same, updFanEvent_other, updFanEvent_memk, updFanEvent_length, NoDupEids_updFanEvent, NoDupEids_append, autoAllowAll_len_le, autoAllowAll_len_eq, autoAllowAll_key, NoDupEids_autoAllowAll_p, NoDupEids_cat_eid, findFanEvent_gs, findFanEvent_gn, countPermState_app_add, countPermState_updFanEvent, countPermState_findFanEvent_ge, NoDupEids_ap_id, NoDupEids_updFanEvent_id, NoDupEids_autoAllowAll_id, cg, ul, aa, cu]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
