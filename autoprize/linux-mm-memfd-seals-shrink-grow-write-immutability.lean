/-
  AutoPrize (autoprize.org), problem linux-mm-memfd-seals-shrink-grow-write-immutability
  Accepted 2026-12-31, proof id 59749, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findMemfd_mem (k : Nat) (l : List MemfdFile) (e : MemfdFile) (h : findMemfd k l = some e) : e ∈ l ∧ e.fd = k := by
  induction l <;> first | grind [findMemfd] | grind (splits := 20) [findMemfd, Option.isSome]
theorem findMemfd_none (k : Nat) (l : List MemfdFile) (h : findMemfd k l = none) : ∀ e ∈ l, e.fd ≠ k := by
  induction l <;> first | grind [findMemfd] | grind (splits := 20) [findMemfd, Option.isSome]
theorem findMemfd_isNone (k : Nat) (l : List MemfdFile) (h : (findMemfd k l).isSome = false) : findMemfd k l = none := by
  induction l <;> first | grind [findMemfd, Option.isSome] | grind (splits := 20) [findMemfd, Option.isSome, Option.isSome]
theorem findMemfd_uniq (l : List MemfdFile) (e : MemfdFile) (hn : NoDupFds l) (h : e ∈ l) : findMemfd e.fd l = some e := by
  induction l <;> first | grind [findMemfd, NoDupFds] | grind (splits := 20) [findMemfd, NoDupFds, Option.isSome]
theorem updMemfd_mem (k : Nat) (fn : MemfdFile → MemfdFile) (l : List MemfdFile) (x : MemfdFile) (h : x ∈ updMemfd k fn l) : x ∈ l ∨ ∃ e, findMemfd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findMemfd, updMemfd] | grind (splits := 20) [findMemfd, updMemfd, Option.isSome]
theorem updMemfd_same (k : Nat) (fn : MemfdFile → MemfdFile) (l : List MemfdFile) (hf : ∀ e, (fn e).fd = e.fd) : findMemfd k (updMemfd k fn l) = (findMemfd k l).map fn := by
  induction l <;> first | grind [findMemfd, updMemfd] | grind (splits := 20) [findMemfd, updMemfd, Option.isSome]
theorem updMemfd_other (k j : Nat) (fn : MemfdFile → MemfdFile) (l : List MemfdFile) (hf : ∀ e, (fn e).fd = e.fd) (h : j ≠ k) : findMemfd j (updMemfd k fn l) = findMemfd j l := by
  induction l <;> first | grind [findMemfd, updMemfd] | grind (splits := 20) [findMemfd, updMemfd, Option.isSome]
theorem updMemfd_memk (k : Nat) (fn : MemfdFile → MemfdFile) (l : List MemfdFile) (x : MemfdFile) (hf : ∀ e, (fn e).fd = e.fd) (hn : NoDupFds l) (h : x ∈ updMemfd k fn l) : (x ∈ l ∧ x.fd ≠ k) ∨ ∃ e, findMemfd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findMemfd, updMemfd, NoDupFds, updMemfd_mem, findMemfd_mem] | grind (splits := 20) [findMemfd, updMemfd, NoDupFds, updMemfd_mem, findMemfd_mem, Option.isSome]
theorem sumSizes_updMemfd (k : Nat) (fn : MemfdFile → MemfdFile) (l : List MemfdFile) (e : MemfdFile) (h : findMemfd k l = some e) : sumSizes (updMemfd k fn l) + (e.size) = sumSizes l + ((fn e).size) := by
  induction l <;> first | grind [findMemfd, updMemfd, sumSizes] | grind (splits := 20) [findMemfd, updMemfd, sumSizes, Option.isSome]
theorem sumWritableMaps_updMemfd (k : Nat) (fn : MemfdFile → MemfdFile) (l : List MemfdFile) (e : MemfdFile) (h : findMemfd k l = some e) : sumWritableMaps (updMemfd k fn l) + (e.writableMaps) = sumWritableMaps l + ((fn e).writableMaps) := by
  induction l <;> first | grind [findMemfd, updMemfd, sumWritableMaps] | grind (splits := 20) [findMemfd, updMemfd, sumWritableMaps, Option.isSome]
theorem sumSizes_findMemfd_le (k : Nat) (l : List MemfdFile) (e : MemfdFile) (h : findMemfd k l = some e) : (e.size) ≤ sumSizes l := by
  induction l <;> first | grind [findMemfd, sumSizes] | grind (splits := 20) [findMemfd, sumSizes, Option.isSome]
theorem sumWritableMaps_findMemfd_le (k : Nat) (l : List MemfdFile) (e : MemfdFile) (h : findMemfd k l = some e) : (e.writableMaps) ≤ sumWritableMaps l := by
  induction l <;> first | grind [findMemfd, sumWritableMaps] | grind (splits := 20) [findMemfd, sumWritableMaps, Option.isSome]
theorem updMemfd_length (k : Nat) (fn : MemfdFile → MemfdFile) (l : List MemfdFile) : (updMemfd k fn l).length = l.length := by
  induction l <;> first | grind [updMemfd] | grind (splits := 20) [updMemfd, Option.isSome]
theorem NoDupFds_updMemfd (k : Nat) (fn : MemfdFile → MemfdFile) (l : List MemfdFile) (hf : ∀ e, (fn e).fd = e.fd) (h : NoDupFds l) : NoDupFds (updMemfd k fn l) := by
  induction l <;> first | grind [updMemfd, NoDupFds, findMemfd_mem, updMemfd_mem] | grind (splits := 20) [updMemfd, NoDupFds, findMemfd_mem, updMemfd_mem, Option.isSome]
theorem sumSizes_append (l m : List MemfdFile) : sumSizes (l ++ m) = sumSizes l + sumSizes m := by
  induction l <;> first | grind [sumSizes] | grind (splits := 20) [sumSizes, Option.isSome]
theorem sumWritableMaps_append (l m : List MemfdFile) : sumWritableMaps (l ++ m) = sumWritableMaps l + sumWritableMaps m := by
  induction l <;> first | grind [sumWritableMaps] | grind (splits := 20) [sumWritableMaps, Option.isSome]
theorem NoDupFds_append (l : List MemfdFile) (a : MemfdFile) (h : NoDupFds l) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupFds (l ++ [a]) := by
  induction l <;> first | grind [NoDupFds] | grind (splits := 20) [NoDupFds, Option.isSome]
theorem NoDupFds_cat_fd (l m : List MemfdFile) : NoDupFds (l ++ m) ↔ NoDupFds l ∧ NoDupFds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.fd ≠ y.fd := by
  induction l <;> first | grind [NoDupFds] | grind (splits := 20) [NoDupFds, Option.isSome]
theorem findMemfd_gs (fd : Nat) (l : List MemfdFile) (x : MemfdFile) (h : findMemfd fd l = some x) : x ∈ l ∧ (x.fd == fd) := by
  induction l <;> first | grind [findMemfd] | grind (splits := 20) [findMemfd, Option.isSome]
theorem findMemfd_gn (fd : Nat) (l : List MemfdFile) (h : findMemfd fd l = none) : ∀ x ∈ l, ¬(x.fd == fd) := by
  induction l <;> first | grind [findMemfd] | grind (splits := 20) [findMemfd, Option.isSome]
theorem sumSizes_app_add  (l m : List MemfdFile) : sumSizes  (l ++ m) = sumSizes  l + sumSizes  m := by
  induction l <;> first | grind [sumSizes] | grind (splits := 20) [sumSizes, Option.isSome]
theorem sumWritableMaps_app_add  (l m : List MemfdFile) : sumWritableMaps  (l ++ m) = sumWritableMaps  l + sumWritableMaps  m := by
  induction l <;> first | grind [sumWritableMaps] | grind (splits := 20) [sumWritableMaps, Option.isSome]
theorem NoDupFds_n_hh (l : List MemfdFile) : (NoDupFds l) ↔ (l.map (·.fd)).Nodup := by
  induction l with
  | nil => simp [NoDupFds]
  | cons a0 t ih => simp only [NoDupFds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupFds_ap_id (a : MemfdFile) (l : List MemfdFile) (h : NoDupFds l) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupFds (l ++ [a]) := by
  rw [NoDupFds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updMemfd_fd_s_hh (fd : Nat) (fn : MemfdFile → MemfdFile) (l : List MemfdFile) (hf_fn : ∀ x, (fn x).fd = x.fd) : ((updMemfd fd fn l).map (·.fd)).Sublist (l.map (·.fd)) := by
  induction l with
  | nil => simp [updMemfd]
  | cons a0 t ih =>
    simp only [updMemfd, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFds_updMemfd_id (fd : Nat) (fn : MemfdFile → MemfdFile) (l : List MemfdFile) (hf_fn : ∀ x, (fn x).fd = x.fd) (h : NoDupFds l) : NoDupFds (updMemfd fd fn l) := by
  rw [NoDupFds_n_hh] at h ⊢; exact h.sublist (updMemfd_fd_s_hh fd fn l hf_fn)
theorem sumSizes_findMemfd_fle  (k0 : Nat) (l0 : List MemfdFile) (e0 : MemfdFile) (h : findMemfd k0 l0 = some e0) : e0.size ≤ sumSizes l0 := by
  induction l0 with
  | nil => simp [findMemfd] at h
  | cons a0 t0 ih =>
    simp only [findMemfd] at h; split at h
    · cases h; simp only [sumSizes]; omega
    · have := ih h; simp only [sumSizes]; omega
theorem sumWritableMaps_findMemfd_fle  (k0 : Nat) (l0 : List MemfdFile) (e0 : MemfdFile) (h : findMemfd k0 l0 = some e0) : e0.writableMaps ≤ sumWritableMaps l0 := by
  induction l0 with
  | nil => simp [findMemfd] at h
  | cons a0 t0 ih =>
    simp only [findMemfd] at h; split at h
    · cases h; simp only [sumWritableMaps]; omega
    · have := ih h; simp only [sumWritableMaps]; omega
--w93

theorem step_ok (s : MemfdState) (op : MemfdOp) (h : ValidMemfd s) : ValidMemfd (stepMemfd s op) := by
  simp only [ValidMemfd] at h
  cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMemfd]); (repeat' apply And.intro) <;> first | omega | grind [ValidMemfd, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle] | ((try have q0 := sumSizes_findMemfd_fle (h := by assumption) ..); (try have q1 := sumWritableMaps_findMemfd_fle (h := by assumption) ..); first | omega | grind [ValidMemfd, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]) | grind (splits := 20) [ValidMemfd, Option.isSome, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle, cases SealBit] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidMemfd, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle, cases SealBit]) | ((skip) <;> grind [ValidMemfd, Option.isSome, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle, cases SealBit]) | (simp_all [Option.isSome]; grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]) | grind (splits := 25) (ematch := 10) [ValidMemfd, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle, cases SealBit]))
theorem run_ok (ops : List MemfdOp) : ∀ s, ValidMemfd s → ValidMemfd (runMemfd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMemfd (initMemfd ) := by
  first | (simp [ValidMemfd, initMemfd, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]; done) | grind [ValidMemfd, initMemfd, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle] | (simp [ValidMemfd, initMemfd, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]; omega)
theorem reach_ok  (ops : List MemfdOp) : ValidMemfd (runMemfd (initMemfd ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMemfd (initMemfd ) ops

def VK (f e : MemfdFile) : Prop := e.size = f.size ∧ e.sealShrink = true ∧ e.sealGrow = true
theorem vup (i j : Nat) (g : MemfdFile → MemfdFile) (hg : ∀ x, (g x).fd = x.fd) (l : List MemfdFile) (f e : MemfdFile) (h : findMemfd i l = some e) (hk : VK f e) (hc : i = j → VK f (g e)) : ∃ e', findMemfd i (updMemfd j g l) = some e' ∧ VK f e' := by
  induction l with
  | nil => simp [findMemfd] at h
  | cons a t ih =>
    simp only [findMemfd] at h; simp only [updMemfd]; split at h
    · rename_i c; cases h; split
      · rename_i d; simp at c d; exact ⟨g e, by simp [findMemfd, hg, c], hc (by omega)⟩
      · exact ⟨e, by simp only [findMemfd, c, if_true], hk⟩
    · rename_i c; split
      · refine ⟨e, ?_, hk⟩; simp only [findMemfd, hg, c, Bool.false_eq_true, if_false]; exact h
      · simp only [findMemfd, c, Bool.false_eq_true, if_false]; exact ih h
theorem vst (s : MemfdState) (op : MemfdOp) (k : Nat) (f : MemfdFile) (h : ∃ e, findMemfd k s.files = some e ∧ VK f e) : ∃ e, findMemfd k (stepMemfd s op).files = some e ∧ VK f e := by
  have h0 := h; obtain ⟨e, h, hk⟩ := h
  cases op <;> simp only [stepMemfd] <;> (repeat' split) <;> first
    | exact h0
    | (refine vup _ _ _ ?_ _ _ _ h hk ?_
       · intro x; first | rfl | (simp only [applySealBit]; split <;> rfl) | (unfold applySealBit; (repeat' split) <;> rfl) | grind [applySealBit]
       · intro q; first | exact hk | grind [VK, applySealBit] | (simp only [applySealBit]; (repeat' split) <;> first | exact hk | exact ⟨hk.1, hk.2.1, rfl⟩ | exact ⟨hk.1, rfl, hk.2.2⟩ | simp_all [VK]))
    | (refine ⟨e, ?_, hk⟩; simp only [findMemfd]; split
       · grind
       · exact h)
theorem vrn (ops : List MemfdOp) (k : Nat) (f : MemfdFile) : ∀ s, (∃ e, findMemfd k s.files = some e ∧ VK f e) → ∃ e, findMemfd k (runMemfd s ops).files = some e ∧ VK f e := by
  induction ops with
  | nil => intro s h; exact h
  | cons o t ih => intro s h; exact ih _ (vst _ _ _ _ h)
--nohint vup
--nohint vst
--nohint vrn

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMemfd, initMemfd, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]; done) | grind [ValidMemfd, initMemfd, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle] | (simp [ValidMemfd, initMemfd, findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]; omega))
  · (simp_all [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, initMemfd, stepMemfd, runMemfd, NoDupFds, ValidMemfd, memfdWitnessTrace, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]; done)
  · (simp_all [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, initMemfd, stepMemfd, runMemfd, NoDupFds, ValidMemfd, memfdWitnessTrace, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]; done)
  · (simp_all [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, initMemfd, stepMemfd, runMemfd, NoDupFds, ValidMemfd, memfdWitnessTrace, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]; done)
  · (simp_all [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, initMemfd, stepMemfd, runMemfd, NoDupFds, ValidMemfd, memfdWitnessTrace, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]; done)
  · (simp_all [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, initMemfd, stepMemfd, runMemfd, NoDupFds, ValidMemfd, memfdWitnessTrace, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]; done)
  · (simp_all [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, initMemfd, stepMemfd, runMemfd, NoDupFds, ValidMemfd, memfdWitnessTrace, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]; done)
  · rename_i s k f ops hv h h1 h2
    exact vrn ops k f s ⟨f, h, rfl, h1, h2⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | rfl | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | rfl | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | rfl | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | rfl | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | rfl | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | rfl | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemfd]) <;> (repeat' split) <;> first | rfl | grind [findMemfd, updMemfd, sumSizes, sumWritableMaps, applySealBit, NoDupFds, findMemfd_mem, findMemfd_none, findMemfd_isNone, findMemfd_uniq, updMemfd_mem, updMemfd_same, updMemfd_other, updMemfd_memk, sumSizes_updMemfd, sumWritableMaps_updMemfd, sumSizes_findMemfd_le, sumWritableMaps_findMemfd_le, updMemfd_length, NoDupFds_updMemfd, sumSizes_append, sumWritableMaps_append, NoDupFds_append, NoDupFds_cat_fd, findMemfd_gs, findMemfd_gn, sumSizes_app_add, sumWritableMaps_app_add, NoDupFds_ap_id, NoDupFds_updMemfd_id, sumSizes_findMemfd_fle, sumWritableMaps_findMemfd_fle]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
