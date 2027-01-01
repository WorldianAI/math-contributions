/-
  AutoPrize (autoprize.org), problem linux-fs-eventfd-u64-max-counter-semaphore-read-safety
  Accepted 2026-12-31, proof id 59955, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findEfd_mem (k : Nat) (l : List EventFdEntry) (e : EventFdEntry) (h : findEfd k l = some e) : e ∈ l ∧ e.efdId = k := by
  induction l <;> first | grind [findEfd] | grind (splits := 20) [findEfd, Option.isSome]
theorem findEfd_none (k : Nat) (l : List EventFdEntry) (h : findEfd k l = none) : ∀ e ∈ l, e.efdId ≠ k := by
  induction l <;> first | grind [findEfd] | grind (splits := 20) [findEfd, Option.isSome]
theorem findEfd_isNone (k : Nat) (l : List EventFdEntry) (h : (findEfd k l).isSome = false) : findEfd k l = none := by
  induction l <;> first | grind [findEfd, Option.isSome] | grind (splits := 20) [findEfd, Option.isSome, Option.isSome]
theorem findEfd_uniq (l : List EventFdEntry) (e : EventFdEntry) (hn : NoDupEfds l) (h : e ∈ l) : findEfd e.efdId l = some e := by
  induction l <;> first | grind [findEfd, NoDupEfds] | grind (splits := 20) [findEfd, NoDupEfds, Option.isSome]
theorem updEfd_mem (k : Nat) (fn : EventFdEntry → EventFdEntry) (l : List EventFdEntry) (x : EventFdEntry) (h : x ∈ updEfd k fn l) : x ∈ l ∨ ∃ e, findEfd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findEfd, updEfd] | grind (splits := 20) [findEfd, updEfd, Option.isSome]
theorem updEfd_same (k : Nat) (fn : EventFdEntry → EventFdEntry) (l : List EventFdEntry) (hf : ∀ e, (fn e).efdId = e.efdId) : findEfd k (updEfd k fn l) = (findEfd k l).map fn := by
  induction l <;> first | grind [findEfd, updEfd] | grind (splits := 20) [findEfd, updEfd, Option.isSome]
theorem updEfd_other (k j : Nat) (fn : EventFdEntry → EventFdEntry) (l : List EventFdEntry) (hf : ∀ e, (fn e).efdId = e.efdId) (h : j ≠ k) : findEfd j (updEfd k fn l) = findEfd j l := by
  induction l <;> first | grind [findEfd, updEfd] | grind (splits := 20) [findEfd, updEfd, Option.isSome]
theorem updEfd_memk (k : Nat) (fn : EventFdEntry → EventFdEntry) (l : List EventFdEntry) (x : EventFdEntry) (hf : ∀ e, (fn e).efdId = e.efdId) (hn : NoDupEfds l) (h : x ∈ updEfd k fn l) : (x ∈ l ∧ x.efdId ≠ k) ∨ ∃ e, findEfd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findEfd, updEfd, NoDupEfds, updEfd_mem, findEfd_mem] | grind (splits := 20) [findEfd, updEfd, NoDupEfds, updEfd_mem, findEfd_mem, Option.isSome]
theorem countOpenEfds_updEfd (k : Nat) (fn : EventFdEntry → EventFdEntry) (l : List EventFdEntry) (e : EventFdEntry) (h : findEfd k l = some e) : countOpenEfds (updEfd k fn l) + ((if e.closed then 0 else 1)) = countOpenEfds l + ((if (fn e).closed then 0 else 1)) := by
  induction l <;> first | grind [findEfd, updEfd, countOpenEfds] | grind (splits := 20) [findEfd, updEfd, countOpenEfds, Option.isSome]
theorem sumEfdCounts_updEfd (k : Nat) (fn : EventFdEntry → EventFdEntry) (l : List EventFdEntry) (e : EventFdEntry) (h : findEfd k l = some e) : sumEfdCounts (updEfd k fn l) + (e.count) = sumEfdCounts l + ((fn e).count) := by
  induction l <;> first | grind [findEfd, updEfd, sumEfdCounts] | grind (splits := 20) [findEfd, updEfd, sumEfdCounts, Option.isSome]
theorem countOpenEfds_findEfd_le (k : Nat) (l : List EventFdEntry) (e : EventFdEntry) (h : findEfd k l = some e) : ((if e.closed then 0 else 1)) ≤ countOpenEfds l := by
  induction l <;> first | grind [findEfd, countOpenEfds] | grind (splits := 20) [findEfd, countOpenEfds, Option.isSome]
theorem sumEfdCounts_findEfd_le (k : Nat) (l : List EventFdEntry) (e : EventFdEntry) (h : findEfd k l = some e) : (e.count) ≤ sumEfdCounts l := by
  induction l <;> first | grind [findEfd, sumEfdCounts] | grind (splits := 20) [findEfd, sumEfdCounts, Option.isSome]
theorem updEfd_length (k : Nat) (fn : EventFdEntry → EventFdEntry) (l : List EventFdEntry) : (updEfd k fn l).length = l.length := by
  induction l <;> first | grind [updEfd] | grind (splits := 20) [updEfd, Option.isSome]
theorem NoDupEfds_updEfd (k : Nat) (fn : EventFdEntry → EventFdEntry) (l : List EventFdEntry) (hf : ∀ e, (fn e).efdId = e.efdId) (h : NoDupEfds l) : NoDupEfds (updEfd k fn l) := by
  induction l <;> first | grind [updEfd, NoDupEfds, findEfd_mem, updEfd_mem] | grind (splits := 20) [updEfd, NoDupEfds, findEfd_mem, updEfd_mem, Option.isSome]
theorem countOpenEfds_append (l m : List EventFdEntry) : countOpenEfds (l ++ m) = countOpenEfds l + countOpenEfds m := by
  induction l <;> first | grind [countOpenEfds] | grind (splits := 20) [countOpenEfds, Option.isSome]
theorem sumEfdCounts_append (l m : List EventFdEntry) : sumEfdCounts (l ++ m) = sumEfdCounts l + sumEfdCounts m := by
  induction l <;> first | grind [sumEfdCounts] | grind (splits := 20) [sumEfdCounts, Option.isSome]
theorem NoDupEfds_append (l : List EventFdEntry) (a : EventFdEntry) (h : NoDupEfds l) (h2 : ∀ x ∈ l, x.efdId ≠ a.efdId) : NoDupEfds (l ++ [a]) := by
  induction l <;> first | grind [NoDupEfds] | grind (splits := 20) [NoDupEfds, Option.isSome]
theorem NoDupEfds_cat_efdId (l m : List EventFdEntry) : NoDupEfds (l ++ m) ↔ NoDupEfds l ∧ NoDupEfds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.efdId ≠ y.efdId := by
  induction l <;> first | grind [NoDupEfds] | grind (splits := 20) [NoDupEfds, Option.isSome]
theorem findEfd_gs (eid : Nat) (l : List EventFdEntry) (x : EventFdEntry) (h : findEfd eid l = some x) : x ∈ l ∧ (x.efdId == eid) := by
  induction l <;> first | grind [findEfd] | grind (splits := 20) [findEfd, Option.isSome]
theorem findEfd_gn (eid : Nat) (l : List EventFdEntry) (h : findEfd eid l = none) : ∀ x ∈ l, ¬(x.efdId == eid) := by
  induction l <;> first | grind [findEfd] | grind (splits := 20) [findEfd, Option.isSome]
theorem countOpenEfds_app_add  (l m : List EventFdEntry) : countOpenEfds  (l ++ m) = countOpenEfds  l + countOpenEfds  m := by
  induction l <;> first | grind [countOpenEfds] | grind (splits := 20) [countOpenEfds, Option.isSome]
theorem sumEfdCounts_app_add  (l m : List EventFdEntry) : sumEfdCounts  (l ++ m) = sumEfdCounts  l + sumEfdCounts  m := by
  induction l <;> first | grind [sumEfdCounts] | grind (splits := 20) [sumEfdCounts, Option.isSome]
theorem NoDupEfds_n_hh (l : List EventFdEntry) : (NoDupEfds l) ↔ (l.map (·.efdId)).Nodup := by
  induction l with
  | nil => simp [NoDupEfds]
  | cons a0 t ih => simp only [NoDupEfds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupEfds_ap_id (a : EventFdEntry) (l : List EventFdEntry) (h : NoDupEfds l) (h2 : ∀ x ∈ l, x.efdId ≠ a.efdId) : NoDupEfds (l ++ [a]) := by
  rw [NoDupEfds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updEfd_efdId_s_hh (eid : Nat) (fn : EventFdEntry → EventFdEntry) (l : List EventFdEntry) (hf_fn : ∀ x, (fn x).efdId = x.efdId) : ((updEfd eid fn l).map (·.efdId)).Sublist (l.map (·.efdId)) := by
  induction l with
  | nil => simp [updEfd]
  | cons a0 t ih =>
    simp only [updEfd, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupEfds_updEfd_id (eid : Nat) (fn : EventFdEntry → EventFdEntry) (l : List EventFdEntry) (hf_fn : ∀ x, (fn x).efdId = x.efdId) (h : NoDupEfds l) : NoDupEfds (updEfd eid fn l) := by
  rw [NoDupEfds_n_hh] at h ⊢; exact h.sublist (updEfd_efdId_s_hh eid fn l hf_fn)
theorem countOpenEfds_findEfd_fle  (k0 : Nat) (l0 : List EventFdEntry) (e0 : EventFdEntry) (h : findEfd k0 l0 = some e0) : (if e0.closed then 0 else 1) ≤ countOpenEfds l0 := by
  induction l0 with
  | nil => simp [findEfd] at h
  | cons a0 t0 ih =>
    simp only [findEfd] at h; split at h
    · cases h; simp only [countOpenEfds]; omega
    · have := ih h; simp only [countOpenEfds]; omega
theorem sumEfdCounts_findEfd_fle  (k0 : Nat) (l0 : List EventFdEntry) (e0 : EventFdEntry) (h : findEfd k0 l0 = some e0) : e0.count ≤ sumEfdCounts l0 := by
  induction l0 with
  | nil => simp [findEfd] at h
  | cons a0 t0 ih =>
    simp only [findEfd] at h; split at h
    · cases h; simp only [sumEfdCounts]; omega
    · have := ih h; simp only [sumEfdCounts]; omega
theorem sl (k : Nat) (l : List EventFdEntry) (e : EventFdEntry) (h : findEfd k l = some e) : e.count ≤ sumEfdCounts l := by
  induction l with
  | nil => simp [findEfd] at h
  | cons a t ih =>
    simp only [findEfd] at h; simp only [sumEfdCounts]; split at h
    · cases h; omega
    · have := ih h; omega
theorem su (k : Nat) (f : EventFdEntry → EventFdEntry) (l : List EventFdEntry) (e : EventFdEntry) (h : findEfd k l = some e) : sumEfdCounts (updEfd k f l) + e.count = sumEfdCounts l + (f e).count := by
  induction l with
  | nil => simp [findEfd] at h
  | cons a t ih =>
    simp only [findEfd] at h; simp only [updEfd]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumEfdCounts]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumEfdCounts]; omega
theorem st (k : Nat) (s : EventFdState) (e : EventFdEntry) (h : findEfd k s.efds = some e) (hv : s.totalPending = sumEfdCounts s.efds) : e.count ≤ s.totalPending := by
  rw [hv]; exact sl _ _ _ h
theorem foz (j k : Nat) (f : EventFdEntry → EventFdEntry) (hf : ∀ x, (f x).efdId = x.efdId) (l : List EventFdEntry) (h : j ≠ k) : findEfd j (updEfd k f l) = findEfd j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updEfd]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.efdId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findEfd, hf, if_neg z]
                   · simp only [findEfd, ih]
theorem fqz (k : Nat) (f : EventFdEntry → EventFdEntry) (hf : ∀ x, (f x).efdId = x.efdId) (l : List EventFdEntry) (e : EventFdEntry) (h : findEfd k l = some e) : findEfd k (updEfd k f l) = some (f e) := by
  induction l with
  | nil => simp [findEfd] at h
  | cons a t ih => simp only [findEfd] at h; simp only [updEfd]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findEfd, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findEfd, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fmz (k : Nat) (l : List EventFdEntry) (v : EventFdEntry) (h : findEfd k l = some v) : v ∈ l ∧ v.efdId = k := by
  induction l with
  | nil => simp [findEfd] at h
  | cons a t ih => simp only [findEfd] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem fzz (s : EventFdState) (op : EventFdOp) (k : Nat) (v : EventFdEntry) (hv : ValidEventFd s) (hp : v.closed = true) (h : findEfd k s.efds = some v) : findEfd k (stepEventFd s op).efds = some v := by
  have q := fmz _ _ _ h; have q2 := (hv.2.1 v q.1).1; have q3 : ¬ (s.nextEfdId == k) = true := by simp only [beq_iff_eq]; omega
  cases op <;> simp only [stepEventFd] <;> (repeat' split) <;> first | exact h | (refine (foz _ _ _ (by intro _; rfl) _ ?_).trans h; intro e; subst e; simp_all; done) | (simp only [findEfd, if_neg q3]; exact h)
--nohint fmz
--nohint fzz

theorem step_ok (s : EventFdState) (op : EventFdOp) (h : ValidEventFd s) : ValidEventFd (stepEventFd s op) := by
  have hv0 := h
  simp only [ValidEventFd] at h
  cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEventFd]); (repeat' apply And.intro) <;> first | omega | grind [ValidEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st] | ((try have q0 := countOpenEfds_findEfd_fle (h := by assumption) ..); (try have q1 := sumEfdCounts_findEfd_fle (h := by assumption) ..); first | omega | grind [ValidEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]) | grind (splits := 20) [ValidEventFd, Option.isSome, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]) | ((skip) <;> grind [ValidEventFd, Option.isSome, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]) | (simp_all [Option.isSome]; grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]) | grind (splits := 25) (ematch := 10) [ValidEventFd, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]))
theorem run_ok (ops : List EventFdOp) : ∀ s, ValidEventFd s → ValidEventFd (runEventFd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEventFd (initEventFd ) := by
  first | (simp [ValidEventFd, initEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]; done) | grind [ValidEventFd, initEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st] | (simp [ValidEventFd, initEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]; omega)
theorem reach_ok  (ops : List EventFdOp) : ValidEventFd (runEventFd (initEventFd ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEventFd (initEventFd ) ops

theorem fzr (k : Nat) (v : EventFdEntry) (hp : v.closed = true) (ops : List EventFdOp) : ∀ s : EventFdState, ValidEventFd s → findEfd k s.efds = some v → findEfd k (runEventFd s ops).efds = some v := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o r ih => intro s hv h; exact ih _ (step_ok s o hv) (fzz s o k v hv hp h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEventFd, initEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]; done) | grind [ValidEventFd, initEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st] | (simp [ValidEventFd, initEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]; omega))
  · grind [ValidEventFd, stepEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]
  · grind [ValidEventFd, stepEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]
  · grind [ValidEventFd, stepEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]
  · (simp_all [findEfd, updEfd, countOpenEfds, sumEfdCounts, initEventFd, stepEventFd, runEventFd, NoDupEfds, ValidEventFd, eventFdWitnessTrace, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]; done)
  · (simp_all [findEfd, updEfd, countOpenEfds, sumEfdCounts, initEventFd, stepEventFd, runEventFd, NoDupEfds, ValidEventFd, eventFdWitnessTrace, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]; done)
  · (simp_all [findEfd, updEfd, countOpenEfds, sumEfdCounts, initEventFd, stepEventFd, runEventFd, NoDupEfds, ValidEventFd, eventFdWitnessTrace, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]; done)
  · grind [ValidEventFd, stepEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]
  · grind [ValidEventFd, stepEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]
  · grind [ValidEventFd, stepEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]
  · grind [ValidEventFd, stepEventFd, findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]
  · rename_i s ops k v h h1 h2
    exact fzr k v h2 ops s h h1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | rfl | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | rfl | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | rfl | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | rfl | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | rfl | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | rfl | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEventFd]) <;> (repeat' split) <;> first | rfl | grind [findEfd, updEfd, countOpenEfds, sumEfdCounts, NoDupEfds, findEfd_mem, findEfd_none, findEfd_isNone, findEfd_uniq, updEfd_mem, updEfd_same, updEfd_other, updEfd_memk, countOpenEfds_updEfd, sumEfdCounts_updEfd, countOpenEfds_findEfd_le, sumEfdCounts_findEfd_le, updEfd_length, NoDupEfds_updEfd, countOpenEfds_append, sumEfdCounts_append, NoDupEfds_append, NoDupEfds_cat_efdId, findEfd_gs, findEfd_gn, countOpenEfds_app_add, sumEfdCounts_app_add, NoDupEfds_ap_id, NoDupEfds_updEfd_id, countOpenEfds_findEfd_fle, sumEfdCounts_findEfd_fle, sl, su, st]))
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
