/-
  AutoPrize (autoprize.org), problem linux-fs-eventpoll-rbtree-ready-oneshot-maxwatch-safety
  Accepted 2026-12-31, proof id 59892, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findEpi_mem (k : Nat) (l : List EpItem) (e : EpItem) (h : findEpi k l = some e) : e ∈ l ∧ e.fd = k := by
  induction l <;> first | grind [findEpi] | grind (splits := 20) [findEpi, Option.isSome]
theorem findEpi_none (k : Nat) (l : List EpItem) (h : findEpi k l = none) : ∀ e ∈ l, e.fd ≠ k := by
  induction l <;> first | grind [findEpi] | grind (splits := 20) [findEpi, Option.isSome]
theorem findEpi_isNone (k : Nat) (l : List EpItem) (h : (findEpi k l).isSome = false) : findEpi k l = none := by
  induction l <;> first | grind [findEpi, Option.isSome] | grind (splits := 20) [findEpi, Option.isSome, Option.isSome]
theorem findEpi_uniq (l : List EpItem) (e : EpItem) (hn : NoDupFds l) (h : e ∈ l) : findEpi e.fd l = some e := by
  induction l <;> first | grind [findEpi, NoDupFds] | grind (splits := 20) [findEpi, NoDupFds, Option.isSome]
theorem updEpi_mem (k : Nat) (fn : EpItem → EpItem) (l : List EpItem) (x : EpItem) (h : x ∈ updEpi k fn l) : x ∈ l ∨ ∃ e, findEpi k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findEpi, updEpi] | grind (splits := 20) [findEpi, updEpi, Option.isSome]
theorem updEpi_same (k : Nat) (fn : EpItem → EpItem) (l : List EpItem) (hf : ∀ e, (fn e).fd = e.fd) : findEpi k (updEpi k fn l) = (findEpi k l).map fn := by
  induction l <;> first | grind [findEpi, updEpi] | grind (splits := 20) [findEpi, updEpi, Option.isSome]
theorem updEpi_other (k j : Nat) (fn : EpItem → EpItem) (l : List EpItem) (hf : ∀ e, (fn e).fd = e.fd) (h : j ≠ k) : findEpi j (updEpi k fn l) = findEpi j l := by
  induction l <;> first | grind [findEpi, updEpi] | grind (splits := 20) [findEpi, updEpi, Option.isSome]
theorem updEpi_memk (k : Nat) (fn : EpItem → EpItem) (l : List EpItem) (x : EpItem) (hf : ∀ e, (fn e).fd = e.fd) (hn : NoDupFds l) (h : x ∈ updEpi k fn l) : (x ∈ l ∧ x.fd ≠ k) ∨ ∃ e, findEpi k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findEpi, updEpi, NoDupFds, updEpi_mem, findEpi_mem] | grind (splits := 20) [findEpi, updEpi, NoDupFds, updEpi_mem, findEpi_mem, Option.isSome]
theorem sumPending_updEpi (k : Nat) (fn : EpItem → EpItem) (l : List EpItem) (e : EpItem) (h : findEpi k l = some e) : sumPending (updEpi k fn l) + (e.pendingEvents) = sumPending l + ((fn e).pendingEvents) := by
  induction l <;> first | grind [findEpi, updEpi, sumPending] | grind (splits := 20) [findEpi, updEpi, sumPending, Option.isSome]
theorem sumPending_findEpi_le (k : Nat) (l : List EpItem) (e : EpItem) (h : findEpi k l = some e) : (e.pendingEvents) ≤ sumPending l := by
  induction l <;> first | grind [findEpi, sumPending] | grind (splits := 20) [findEpi, sumPending, Option.isSome]
theorem updEpi_length (k : Nat) (fn : EpItem → EpItem) (l : List EpItem) : (updEpi k fn l).length = l.length := by
  induction l <;> first | grind [updEpi] | grind (splits := 20) [updEpi, Option.isSome]
theorem NoDupFds_updEpi (k : Nat) (fn : EpItem → EpItem) (l : List EpItem) (hf : ∀ e, (fn e).fd = e.fd) (h : NoDupFds l) : NoDupFds (updEpi k fn l) := by
  induction l <;> first | grind [updEpi, NoDupFds, findEpi_mem, updEpi_mem] | grind (splits := 20) [updEpi, NoDupFds, findEpi_mem, updEpi_mem, Option.isSome]
theorem sumPending_append (l m : List EpItem) : sumPending (l ++ m) = sumPending l + sumPending m := by
  induction l <;> first | grind [sumPending] | grind (splits := 20) [sumPending, Option.isSome]
theorem NoDupFds_append (l : List EpItem) (a : EpItem) (h : NoDupFds l) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupFds (l ++ [a]) := by
  induction l <;> first | grind [NoDupFds] | grind (splits := 20) [NoDupFds, Option.isSome]
theorem NoDupFds_cat_fd (l m : List EpItem) : NoDupFds (l ++ m) ↔ NoDupFds l ∧ NoDupFds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.fd ≠ y.fd := by
  induction l <;> first | grind [NoDupFds] | grind (splits := 20) [NoDupFds, Option.isSome]
theorem findEpi_gs (fd : Nat) (l : List EpItem) (x : EpItem) (h : findEpi fd l = some x) : x ∈ l ∧ (x.fd == fd) := by
  induction l <;> first | grind [findEpi] | grind (splits := 20) [findEpi, Option.isSome]
theorem findEpi_gn (fd : Nat) (l : List EpItem) (h : findEpi fd l = none) : ∀ x ∈ l, ¬(x.fd == fd) := by
  induction l <;> first | grind [findEpi] | grind (splits := 20) [findEpi, Option.isSome]
theorem countEpi_app_add (st : EpiState) (l m : List EpItem) : countEpi st (l ++ m) = countEpi st l + countEpi st m := by
  induction l <;> first | grind [countEpi] | grind (splits := 20) [countEpi, Option.isSome]
theorem sumPending_app_add  (l m : List EpItem) : sumPending  (l ++ m) = sumPending  l + sumPending  m := by
  induction l <;> first | grind [sumPending] | grind (splits := 20) [sumPending, Option.isSome]
theorem countEpi_updEpi (st : EpiState) (k : Nat) (fn : EpItem → EpItem) (l : List EpItem) (e : EpItem) (h : findEpi k l = some e) : countEpi st (updEpi k fn l) + ((if e.state == st then 1 else 0)) = countEpi st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findEpi, updEpi, countEpi] | grind (splits := 20) [findEpi, updEpi, countEpi, Option.isSome]
theorem countEpi_findEpi_ge (st : EpiState) (k : Nat) (l : List EpItem) (e : EpItem) (h : findEpi k l = some e) : ((if e.state == st then 1 else 0)) ≤ countEpi st l := by
  induction l <;> first | grind [findEpi, countEpi] | grind (splits := 20) [findEpi, countEpi, Option.isSome]
theorem NoDupFds_n_hh (l : List EpItem) : (NoDupFds l) ↔ (l.map (·.fd)).Nodup := by
  induction l with
  | nil => simp [NoDupFds]
  | cons a0 t ih => simp only [NoDupFds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupFds_ap_id (a : EpItem) (l : List EpItem) (h : NoDupFds l) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupFds (l ++ [a]) := by
  rw [NoDupFds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updEpi_fd_s_hh (fd : Nat) (fn : EpItem → EpItem) (l : List EpItem) (hf_fn : ∀ x, (fn x).fd = x.fd) : ((updEpi fd fn l).map (·.fd)).Sublist (l.map (·.fd)) := by
  induction l with
  | nil => simp [updEpi]
  | cons a0 t ih =>
    simp only [updEpi, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFds_updEpi_id (fd : Nat) (fn : EpItem → EpItem) (l : List EpItem) (hf_fn : ∀ x, (fn x).fd = x.fd) (h : NoDupFds l) : NoDupFds (updEpi fd fn l) := by
  rw [NoDupFds_n_hh] at h ⊢; exact h.sublist (updEpi_fd_s_hh fd fn l hf_fn)
theorem countEpi_findEpi_fle (st : EpiState) (k0 : Nat) (l0 : List EpItem) (e0 : EpItem) (h : findEpi k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countEpi st l0 := by
  induction l0 with
  | nil => simp [findEpi] at h
  | cons a0 t0 ih =>
    simp only [findEpi] at h; split at h
    · cases h; simp only [countEpi]; omega
    · have := ih h; simp only [countEpi]; omega
theorem sumPending_findEpi_fle  (k0 : Nat) (l0 : List EpItem) (e0 : EpItem) (h : findEpi k0 l0 = some e0) : e0.pendingEvents ≤ sumPending l0 := by
  induction l0 with
  | nil => simp [findEpi] at h
  | cons a0 t0 ih =>
    simp only [findEpi] at h; split at h
    · cases h; simp only [sumPending]; omega
    · have := ih h; simp only [sumPending]; omega
theorem step_ok (s : EpollState) (op : EpollOp) (h : ValidEpoll s) : ValidEpoll (stepEpoll s op) := by
  simp only [ValidEpoll] at h
  cases op <;> (try simp only [stepEpoll]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEpoll]); (repeat' apply And.intro) <;> first | omega | grind [ValidEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle] | ((try have q0 := countEpi_findEpi_fle (h := by assumption) ..); (try have q1 := sumPending_findEpi_fle (h := by assumption) ..); first | omega | grind [ValidEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]) | grind (splits := 20) [ValidEpoll, Option.isSome, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle, cases EpiState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle, cases EpiState]) | ((skip) <;> grind [ValidEpoll, Option.isSome, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle, cases EpiState]) | (simp_all [Option.isSome]; grind [findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]) | grind (splits := 25) (ematch := 10) [ValidEpoll, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle, cases EpiState]))
theorem run_ok (ops : List EpollOp) : ∀ s, ValidEpoll s → ValidEpoll (runEpoll s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEpoll (initEpoll ) := by
  first | (simp [ValidEpoll, initEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; done) | grind [ValidEpoll, initEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle] | (simp [ValidEpoll, initEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; omega)
theorem reach_ok  (ops : List EpollOp) : ValidEpoll (runEpoll (initEpoll ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEpoll (initEpoll ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEpoll, initEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; done) | grind [ValidEpoll, initEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle] | (simp [ValidEpoll, initEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; omega))
  · (simp_all [findEpi, updEpi, countEpi, sumPending, initEpoll, stepEpoll, runEpoll, NoDupFds, ValidEpoll, epollWitnessTrace, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; done)
  · (simp_all [findEpi, updEpi, countEpi, sumPending, initEpoll, stepEpoll, runEpoll, NoDupFds, ValidEpoll, epollWitnessTrace, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; done)
  · (simp_all [findEpi, updEpi, countEpi, sumPending, initEpoll, stepEpoll, runEpoll, NoDupFds, ValidEpoll, epollWitnessTrace, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; done)
  · (simp_all [findEpi, updEpi, countEpi, sumPending, initEpoll, stepEpoll, runEpoll, NoDupFds, ValidEpoll, epollWitnessTrace, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; done)
  · grind [ValidEpoll, stepEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]
  · grind [ValidEpoll, stepEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]
  · grind [ValidEpoll, stepEpoll, findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]
  · (simp_all [findEpi, updEpi, countEpi, sumPending, initEpoll, stepEpoll, runEpoll, NoDupFds, ValidEpoll, epollWitnessTrace, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; done)
  · (simp_all [findEpi, updEpi, countEpi, sumPending, initEpoll, stepEpoll, runEpoll, NoDupFds, ValidEpoll, epollWitnessTrace, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; done)
  · (simp_all [findEpi, updEpi, countEpi, sumPending, initEpoll, stepEpoll, runEpoll, NoDupFds, ValidEpoll, epollWitnessTrace, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEpoll]) <;> (repeat' split) <;> first | rfl | grind [findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEpoll]) <;> (repeat' split) <;> first | rfl | grind [findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEpoll]) <;> (repeat' split) <;> first | rfl | grind [findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEpoll]) <;> (repeat' split) <;> first | rfl | grind [findEpi, updEpi, countEpi, sumPending, NoDupFds, findEpi_mem, findEpi_none, findEpi_isNone, findEpi_uniq, updEpi_mem, updEpi_same, updEpi_other, updEpi_memk, sumPending_updEpi, sumPending_findEpi_le, updEpi_length, NoDupFds_updEpi, sumPending_append, NoDupFds_append, NoDupFds_cat_fd, findEpi_gs, findEpi_gn, countEpi_app_add, sumPending_app_add, countEpi_updEpi, countEpi_findEpi_ge, NoDupFds_ap_id, NoDupFds_updEpi_id, countEpi_findEpi_fle, sumPending_findEpi_fle]))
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
