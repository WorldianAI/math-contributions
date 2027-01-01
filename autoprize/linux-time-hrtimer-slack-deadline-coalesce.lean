/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-slack-deadline-coalesce
  Accepted 2026-12-31, proof id 59803, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findTimer_mem (k : Nat) (l : List Hrtimer) (e : Hrtimer) (h : findTimer k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [findTimer] | grind (splits := 20) [findTimer, Option.isSome]
theorem findTimer_none (k : Nat) (l : List Hrtimer) (h : findTimer k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [findTimer] | grind (splits := 20) [findTimer, Option.isSome]
theorem findTimer_isNone (k : Nat) (l : List Hrtimer) (h : (findTimer k l).isSome = false) : findTimer k l = none := by
  induction l <;> first | grind [findTimer, Option.isSome] | grind (splits := 20) [findTimer, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findTimer_gs (tid : Nat) (l : List Hrtimer) (x : Hrtimer) (h : findTimer tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [findTimer] | grind (splits := 20) [findTimer, Option.isSome]
theorem findTimer_gn (tid : Nat) (l : List Hrtimer) (h : findTimer tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [findTimer] | grind (splits := 20) [findTimer, Option.isSome]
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
theorem NoDupNat_tid_ap_id (a : Hrtimer) (l : List Hrtimer) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
--w120
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem nds (l m : List Nat) (p : l.Sublist m) (h : NoDupNat m) : NoDupNat l := by rw [ndi] at *; exact h.sublist p
theorem nda (l : List Nat) (x : Nat) (h : NoDupNat l) (hx : x ∉ l) : NoDupNat (l ++ [x]) := by
  rw [ndi] at *; rw [List.nodup_append]; exact ⟨h, by simp, fun a ha b hb e => hx (by simp at hb; rw [← hb, ← e]; exact ha)⟩

theorem fn (k : Nat) (l : List Hrtimer) (h : ¬ (findTimer k l).isSome = true) : k ∉ l.map (fun t => t.tid) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findTimer] at h; split at h
                   · simp at h
                   · rename_i c; simp at c; rw [List.map_cons, List.mem_cons, not_or]; exact ⟨fun e => c e.symm, ih h⟩
theorem rt (k : Nat) (l r : List Hrtimer) (x : Hrtimer) (h : removeTimer k l = some (x, r)) : l.length = r.length + 1 ∧ r.Sublist l := by
  induction l generalizing r x with
  | nil => simp [removeTimer] at h
  | cons a t ih => simp only [removeTimer] at h; split at h
                   · cases h; exact ⟨rfl, List.sublist_cons_self _ _⟩
                   · split at h
                     · cases h
                     · rename_i u v e; cases h; have q := ih _ _ e; exact ⟨by simp [q.1], q.2.cons_cons a⟩
theorem sp (n : Nat) (l : List Hrtimer) : (splitExpired n l).2.Sublist l ∧ (splitExpired n l).1.length + (splitExpired n l).2.length = l.length := by
  induction l with
  | nil => exact ⟨List.Sublist.slnil, rfl⟩
  | cons a t ih => simp only [splitExpired]; split
                   · exact ⟨ih.1.cons a, by simp only [List.length_cons]; omega⟩
                   · exact ⟨ih.1.cons_cons a, by simp only [List.length_cons]; omega⟩
theorem v1 (s : HrtimerState) (t : Hrtimer) (h : ValidHrtimer s) (h1 : ¬ (findTimer t.tid s.active).isSome = true) (h2 : t.softExpires ≤ t.hardExpires) : ValidHrtimer { s with active := s.active ++ [t], nextHardExpiry := minHardExpiry (s.active ++ [t]), armedTotal := s.armedTotal + 1 } := by
  refine ⟨by dsimp only; rw [List.map_append]; exact nda _ _ h.1 (fn _ _ h1), fun x hx => ?_, rfl, by have := h.2.2.2; simp only [List.length_append, List.length_singleton]; omega⟩
  rcases List.mem_append.1 hx with g | g
  · exact h.2.1 x g
  · simp at g; rw [g]; exact h2
theorem v2 (s : HrtimerState) (k : Nat) (x : Hrtimer) (r : List Hrtimer) (h : ValidHrtimer s) (h1 : removeTimer k s.active = some (x, r)) : ValidHrtimer { s with active := r, nextHardExpiry := minHardExpiry r, canceledTotal := s.canceledTotal + 1 } := by
  have q := rt _ _ _ _ h1; exact ⟨nds _ _ (q.2.map _) h.1, fun y hy => h.2.1 y (q.2.subset hy), rfl, by have := h.2.2.2; dsimp only; omega⟩
theorem v3 (s : HrtimerState) (n : Nat) (h : ValidHrtimer s) : ValidHrtimer { s with clockNow := n, active := (splitExpired n s.active).2, nextHardExpiry := minHardExpiry (splitExpired n s.active).2, expiredTotal := s.expiredTotal + (splitExpired n s.active).1.length } := by
  have q := sp n s.active; exact ⟨nds _ _ (q.1.map _) h.1, fun y hy => h.2.1 y (q.1.subset hy), rfl, by have := h.2.2.2; dsimp only; omega⟩
--stepalt have q := v1 s _ hv0 (by simp_all) (by simp); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2
--stepalt have q := v2 s _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2
--stepalt have q := v3 s _ hv0; first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2

--nohint ndi
--nohint nds
--nohint nda
--nohint fn
--nohint rt
--nohint sp
--nohint v1
--nohint v2
--nohint v3
theorem sq (n : Nat) (l : List Hrtimer) (t : Hrtimer) : t ∈ (splitExpired n l).2 ↔ t ∈ l ∧ n < t.softExpires := by
  induction l with
  | nil => simp [splitExpired]
  | cons a r ih => simp only [splitExpired]; split
                   · rename_i c; rw [ih, List.mem_cons]; constructor
                     · intro h; exact ⟨Or.inr h.1, h.2⟩
                     · rintro ⟨h | h, h2⟩
                       · subst h; omega
                       · exact ⟨h, h2⟩
                   · rename_i c; simp only [List.mem_cons, ih]; constructor
                     · rintro (h | h)
                       · subst h; exact ⟨Or.inl rfl, by omega⟩
                       · exact ⟨Or.inr h.1, h.2⟩
                     · rintro ⟨h | h, h2⟩
                       · exact Or.inl h
                       · exact Or.inr ⟨h, h2⟩
theorem mh (l : List Hrtimer) (h : l ≠ []) : ∃ x, minHardExpiry l = some x ∧ (∃ t, t ∈ l ∧ t.hardExpires = x) ∧ ∀ t, t ∈ l → x ≤ t.hardExpires := by
  induction l with
  | nil => exact absurd rfl h
  | cons a r ih => by_cases c : r = []
                   · subst c; exact ⟨a.hardExpires, rfl, ⟨a, by simp, rfl⟩, by simp⟩
                   · obtain ⟨x, h1, ⟨t, h2, h3⟩, h4⟩ := ih c; refine ⟨min a.hardExpires x, by simp only [minHardExpiry, h1], ?_, fun u hu => ?_⟩
                     · rcases Nat.le_total a.hardExpires x with g | g
                       · exact ⟨a, by simp, (Nat.min_eq_left g).symm⟩
                       · exact ⟨t, by simp [h2], by rw [h3, Nat.min_eq_right g]⟩
                     · rcases List.mem_cons.1 hu with g | g
                       · rw [g]; exact Nat.min_le_left _ _
                       · exact Nat.le_trans (Nat.min_le_right _ _) (h4 u g)
theorem ra (s : HrtimerState) (n : Nat) (h : s.clockNow ≤ n) : (stepHrtimer s (.runQueues n)).active = (splitExpired n s.active).2 := by
  simp only [stepHrtimer]; rw [if_neg (by omega)]
--nohint sq
--nohint mh
--nohint ra
--genstep
theorem step_ok (s : HrtimerState) (op : HrtimerOp) (h : ValidHrtimer s) : ValidHrtimer (stepHrtimer s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ hv0 (by simp_all) (by simp)) | (exact v2 s _ _ _ hv0 (by assumption)) | (exact v3 s _ hv0) | (simp only [ValidHrtimer] at h ⊢; (repeat' apply And.intro) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind | trace_state)
--endgenstep


theorem run_ok (ops : List HrtimerOp) : ∀ s, ValidHrtimer s → ValidHrtimer (runHrtimer s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHrtimer (initHrtimer ) := by
  first | (simp [ValidHrtimer, initHrtimer, NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done) | grind [ValidHrtimer, initHrtimer, NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id] | (simp [ValidHrtimer, initHrtimer, NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; omega)
theorem reach_ok  (ops : List HrtimerOp) : ValidHrtimer (runHrtimer (initHrtimer ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHrtimer (initHrtimer ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHrtimer, initHrtimer, NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done) | grind [ValidHrtimer, initHrtimer, NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id] | (simp [ValidHrtimer, initHrtimer, NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; omega))
  · rename_i s n t h h1 h2 h3 h4
    rw [ra s n h1, sq] at h4; have := h.2.1 t h2; omega
  · rename_i s n h h1 t h4
    rw [ra s n h1, sq] at h4; exact h4.2
  · rename_i s n h h1 t h4
    rw [ra s n h1, sq] at h4; have := h.2.1 t h4.1; omega
  · rename_i s n h h1 t h2 h3
    rw [ra s n h1, sq]; exact ⟨h2, h3⟩
  · rename_i s h h1
    rw [h.2.2.1]; exact mh _ h1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTimer, removeTimer, minHardExpiry, splitExpired, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
