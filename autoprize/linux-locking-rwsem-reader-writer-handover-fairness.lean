/-
  AutoPrize (autoprize.org), problem linux-locking-rwsem-reader-writer-handover-fairness
  Accepted 2026-12-31, proof id 60134, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem removeFirstNat_pm (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ (removeFirstNat k l).1) : x ∈ l := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem removeFirstNat_pl (k : Nat) (l : List Nat) (h : (removeFirstNat k l).2 = true) : (removeFirstNat k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem removeFirstNat_pf (k : Nat) (l : List Nat) (h : (removeFirstNat k l).2 = false) : (removeFirstNat k l).1 = l := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem NoDupNat_removeFirstNat_pp (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeFirstNat k l).1 := by
  induction l <;> first | grind [removeFirstNat, NoDupNat, removeFirstNat_pm] | grind (splits := 20) [removeFirstNat, NoDupNat, removeFirstNat_pm, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem removeFirstNat_xs_hh (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeFirstNat target0 l).1 = a ++ b ∧ (x == target0) := by
  induction l with
  | nil => simp [removeFirstNat] at h
  | cons a0 t ih =>
    simp only [removeFirstNat] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem removeFirstNat_xl (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = true) : (removeFirstNat target0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeFirstNat_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeFirstNat_xu (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = true) (y : Nat) (hy : y ∈ (removeFirstNat target0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeFirstNat_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeFirstNat_xv (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = true) (y : Nat) (hy : y ∈ l) (hc : ¬ (y == target0)) : y ∈ (removeFirstNat target0 l).1 := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeFirstNat_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem NoDupNat_dm_hh (a : List Nat) (x : Nat) (b : List Nat) (h : NoDupNat (a ++ x :: b)) : NoDupNat (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [NoDupNat] at h; exact h.2) | (cases b <;> grind [NoDupNat]) | grind [NoDupNat]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [NoDupNat] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, NoDupNat] at * <;> grind [NoDupNat]) | grind [NoDupNat]
theorem NoDupNat_removeFirstNat_xq (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = true) (hn : NoDupNat l) : NoDupNat (removeFirstNat target0 l).1 := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeFirstNat_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact NoDupNat_dm_hh _ _ _ hn
theorem removeFirstNat_xz (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = false) : (removeFirstNat target0 l).1 = l := by
  induction l with
  | nil => simp [removeFirstNat]
  | cons a0 t ih => simp only [removeFirstNat] at h ⊢; split <;> simp_all
--auto
theorem tl (l : List RwWaiter) : (takeLeadingReaders l).1 ++ (takeLeadingReaders l).2.map waiterTid = l.map waiterTid := by
  induction l with
  | nil => simp [takeLeadingReaders]
  | cons a t ih => cases a <;> simp [takeLeadingReaders, waiterTid] <;> simpa using ih
theorem wa (s : RwsemState) (hw : s.writer = none) (hr : s.readers = []) : allTids (wakeNext s) = allTids s ∧ (wakeNext s).waiters.length + (wakeNext s).wakeTotal = s.waiters.length + s.wakeTotal ∧ (wakeNext s).waitEnqTotal = s.waitEnqTotal := by
  unfold wakeNext; split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i w r e; simp [allTids, hw, hr, e, waiterTid]; omega
  · rename_i w r e; have q := tl (.reader w :: r); have q2 := congrArg List.length q
    simp only [List.length_append, List.length_map] at q2
    refine ⟨?_, ?_, rfl⟩
    · simp only [allTids, hw, hr, e, List.nil_append]; exact q
    · simp only [e]; omega
theorem r0 (k : Nat) (l : List Nat) (h : (removeFirstNat k l).2 = true) : l ≠ [] := by
  intro e; subst e; simp [removeFirstNat] at h
theorem sb (k : Nat) (l : List Nat) : (removeFirstNat k l).1.Sublist l := by
  induction l with
  | nil => simp [removeFirstNat]
  | cons a t ih => simp only [removeFirstNat]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons_cons _
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
theorem wn (s : RwsemState) (h : ValidRwsem s) (hr : s.readers ≠ []) : s.writer = none := by
  cases e : s.writer with
  | none => rfl
  | some w => exact absurd (h.2.1 (by simp [e])) hr
theorem aw (s : RwsemState) (h : ValidRwsem s) (w : Nat) (e : (s.writer == some w) = true) : s.readers = [] ∧ (w :: s.waiters.map waiterTid).Nodup := by
  have e' : s.writer = some w := by simpa using e
  have r := h.2.1 (by simp [e']); have q := (nn _).1 h.1; simp only [allTids, e', r] at q; exact ⟨r, by simpa using q⟩
--nohint aw
--nohint tl
--nohint wa
--nohint r0
--nohint sb
--nohint nn
--nohint wn

set_option maxHeartbeats 0 in
theorem step_ok (s : RwsemState) (op : RwsemOp) (h : ValidRwsem s) : ValidRwsem (stepRwsem s op) := by
  have hv0 := h
  simp only [ValidRwsem] at h
  cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRwsem]); (repeat' apply And.intro)))
  · grind [waiterTid, NoDupNat, allTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [waiterTid, allTids]
  · grind [waiterTid, allTids]
  · grind [waiterTid, allTids]
  · omega
  · omega
  · grind [waiterTid, NoDupNat, allTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [waiterTid, allTids]
  · grind [waiterTid, allTids]
  · omega
  · omega
  · grind [waiterTid, allTids]
  · rename_i k _ _; have w := wn s h (r0 _ _ (by assumption)); have e := ‹List.isEmpty _ = true›; rw [List.isEmpty_iff] at e
    rw [(wa { s with readers := (removeFirstNat k s.readers).1, readRelTotal := s.readRelTotal + 1 } w e).1, nn]; refine ((nn _).1 h.1).sublist ?_; simp only [allTids, w, List.nil_append]; exact (sb _ _).append (List.Sublist.refl _)
  · grind [removeFirstNat, takeLeadingReaders, wakeNext, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, removeFirstNat_xz]
  · grind [removeFirstNat, takeLeadingReaders, wakeNext, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, removeFirstNat_xz]
  · grind [removeFirstNat, takeLeadingReaders, wakeNext, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, removeFirstNat_xz]
  · grind [removeFirstNat, takeLeadingReaders, wakeNext, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, removeFirstNat_xz]
  · rename_i k _ _; have w := wn s h (r0 _ _ (by assumption)); have e := ‹List.isEmpty _ = true›; rw [List.isEmpty_iff] at e
    rw [(wa { s with readers := (removeFirstNat k s.readers).1, readRelTotal := s.readRelTotal + 1 } w e).2.1, (wa { s with readers := (removeFirstNat k s.readers).1, readRelTotal := s.readRelTotal + 1 } w e).2.2]; exact h.2.2.2.2.2
  · grind [waiterTid, NoDupNat, removeFirstNat, allTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]
  · grind [removeFirstNat, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, removeFirstNat_xz]
  · grind [removeFirstNat, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, removeFirstNat_xz]
  · grind [removeFirstNat, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, removeFirstNat_xz]
  · omega
  · omega
  · (simp only [List.append_nil, List.nil_append]; first | assumption | (simp_all; done) | grind [waiterTid, allTids])
  · (simp_all [Option.isSome] <;> grind [waiterTid, NoDupNat, allTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_removeFirstNat_pp, NoDupNat_removeFirstNat_xq])
  · grind [waiterTid, allTids]
  · grind [waiterTid, allTids]
  · omega
  · grind [waiterTid, allTids]
  · omega
  · grind [waiterTid, NoDupNat, allTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [waiterTid, allTids]
  · grind [waiterTid, allTids]
  · omega
  · omega
  · grind [waiterTid, allTids]
  · have a := aw s h _ (by assumption); rw [(wa { s with writer := none, writeRelTotal := s.writeRelTotal + 1 } rfl a.1).1, nn]; simp only [allTids, a.1, List.nil_append]; exact (List.nodup_cons.1 a.2).2
  · grind [takeLeadingReaders, wakeNext]
  · grind [takeLeadingReaders, wakeNext]
  · grind [takeLeadingReaders, wakeNext]
  · grind [takeLeadingReaders, wakeNext]
  · have a := aw s h _ (by assumption); rw [(wa { s with writer := none, writeRelTotal := s.writeRelTotal + 1 } rfl a.1).2.1, (wa { s with writer := none, writeRelTotal := s.writeRelTotal + 1 } rfl a.1).2.2]; exact h.2.2.2.2.2
  · have a := aw s h _ (by assumption); show ¬ _ ∈ (takeLeadingReaders s.waiters).1 ++ (takeLeadingReaders s.waiters).2.map waiterTid; rw [tl]; exact (List.nodup_cons.1 a.2).1
  · have a := aw s h _ (by assumption); show NoDupNat ((takeLeadingReaders s.waiters).1 ++ (takeLeadingReaders s.waiters).2.map waiterTid); rw [tl, nn]; exact (List.nodup_cons.1 a.2).2
  · grind [takeLeadingReaders]
  · grind [takeLeadingReaders]
  · grind [takeLeadingReaders]
  · grind [takeLeadingReaders]
  · have a := congrArg List.length (tl s.waiters); simp only [List.length_append, List.length_map] at a; have b := h.2.2.2.2.2; omega
theorem run_ok (ops : List RwsemOp) : ∀ s, ValidRwsem s → ValidRwsem (runRwsem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRwsem (initRwsem ) := by
  first | (simp [ValidRwsem, initRwsem, waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]; done) | grind [ValidRwsem, initRwsem, waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz] | (simp [ValidRwsem, initRwsem, waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]; omega)
theorem reach_ok  (ops : List RwsemOp) : ValidRwsem (runRwsem (initRwsem ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRwsem (initRwsem ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRwsem, initRwsem, waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]; done) | grind [ValidRwsem, initRwsem, waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz] | (simp [ValidRwsem, initRwsem, waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]; omega))
  · grind [ValidRwsem, stepRwsem, waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]
  · grind [ValidRwsem, stepRwsem, waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]
  · grind [ValidRwsem, stepRwsem, waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]
  · grind [ValidRwsem, stepRwsem, waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]
  · (simp_all [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, initRwsem, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]; done)
  · (simp_all [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, initRwsem, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]; done)
  · (simp_all [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, initRwsem, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [waiterTid, NoDupNat, removeFirstNat, takeLeadingReaders, allTids, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, removeFirstNat_xv, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]))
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
