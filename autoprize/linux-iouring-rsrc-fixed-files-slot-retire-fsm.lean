/-
  AutoPrize (autoprize.org), problem linux-iouring-rsrc-fixed-files-slot-retire-fsm
  Accepted 2026-12-31, proof id 59793, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFileSlot_mem (k : Nat) (l : List FileSlot) (e : FileSlot) (h : findFileSlot k l = some e) : e ∈ l ∧ e.idx = k := by
  induction l <;> first | grind [findFileSlot] | grind (splits := 20) [findFileSlot, Option.isSome]
theorem findFileSlot_none (k : Nat) (l : List FileSlot) (h : findFileSlot k l = none) : ∀ e ∈ l, e.idx ≠ k := by
  induction l <;> first | grind [findFileSlot] | grind (splits := 20) [findFileSlot, Option.isSome]
theorem findFileSlot_isNone (k : Nat) (l : List FileSlot) (h : (findFileSlot k l).isSome = false) : findFileSlot k l = none := by
  induction l <;> first | grind [findFileSlot, Option.isSome] | grind (splits := 20) [findFileSlot, Option.isSome, Option.isSome]
theorem findFileSlot_uniq (l : List FileSlot) (e : FileSlot) (hn : NoDupFileIdx l) (h : e ∈ l) : findFileSlot e.idx l = some e := by
  induction l <;> first | grind [findFileSlot, NoDupFileIdx] | grind (splits := 20) [findFileSlot, NoDupFileIdx, Option.isSome]
theorem countOccupied_findFileSlot_le (k : Nat) (l : List FileSlot) (e : FileSlot) (h : findFileSlot k l = some e) : ((if e.fd.isSome then 1 else 0)) ≤ countOccupied l := by
  induction l <;> first | grind [findFileSlot, countOccupied] | grind (splits := 20) [findFileSlot, countOccupied, Option.isSome]
theorem countOccupied_append (l m : List FileSlot) : countOccupied (l ++ m) = countOccupied l + countOccupied m := by
  induction l <;> first | grind [countOccupied] | grind (splits := 20) [countOccupied, Option.isSome]
theorem NoDupFileIdx_append (l : List FileSlot) (a : FileSlot) (h : NoDupFileIdx l) (h2 : ∀ x ∈ l, x.idx ≠ a.idx) : NoDupFileIdx (l ++ [a]) := by
  induction l <;> first | grind [NoDupFileIdx] | grind (splits := 20) [NoDupFileIdx, Option.isSome]
theorem setFileSlot_len_le (idx : Nat) (v : Option Nat) (l : List FileSlot) : (setFileSlot idx v l).length ≤ l.length := by
  induction l <;> first | grind [setFileSlot] | grind (splits := 20) [setFileSlot, Option.isSome]
theorem setFileSlot_len_eq (idx : Nat) (v : Option Nat) (l : List FileSlot) : (setFileSlot idx v l).length = l.length := by
  induction l <;> first | grind [setFileSlot] | grind (splits := 20) [setFileSlot, Option.isSome]
theorem setFileSlot_key (idx : Nat) (v : Option Nat) (l : List FileSlot) (x : FileSlot) (h : x ∈ setFileSlot idx v l) : ∃ y ∈ l, y.idx = x.idx := by
  induction l <;> first | grind [setFileSlot] | grind (splits := 20) [setFileSlot, Option.isSome]
theorem NoDupFileIdx_setFileSlot_p (idx : Nat) (v : Option Nat) (l : List FileSlot) (h : NoDupFileIdx l) : NoDupFileIdx (setFileSlot idx v l) := by
  induction l <;> first | grind [setFileSlot, NoDupFileIdx, setFileSlot_key] | grind (splits := 20) [setFileSlot, NoDupFileIdx, setFileSlot_key, Option.isSome]
theorem NoDupFileIdx_cat_idx (l m : List FileSlot) : NoDupFileIdx (l ++ m) ↔ NoDupFileIdx l ∧ NoDupFileIdx m ∧ ∀ x ∈ l, ∀ y ∈ m, x.idx ≠ y.idx := by
  induction l <;> first | grind [NoDupFileIdx] | grind (splits := 20) [NoDupFileIdx, Option.isSome]
theorem findFileSlot_gs (idx : Nat) (l : List FileSlot) (x : FileSlot) (h : findFileSlot idx l = some x) : x ∈ l ∧ (x.idx == idx) := by
  induction l <;> first | grind [findFileSlot] | grind (splits := 20) [findFileSlot, Option.isSome]
theorem findFileSlot_gn (idx : Nat) (l : List FileSlot) (h : findFileSlot idx l = none) : ∀ x ∈ l, ¬(x.idx == idx) := by
  induction l <;> first | grind [findFileSlot] | grind (splits := 20) [findFileSlot, Option.isSome]
theorem countOccupied_app_add  (l m : List FileSlot) : countOccupied  (l ++ m) = countOccupied  l + countOccupied  m := by
  induction l <;> first | grind [countOccupied] | grind (splits := 20) [countOccupied, Option.isSome]
theorem NoDupFileIdx_n_hh (l : List FileSlot) : (NoDupFileIdx l) ↔ (l.map (·.idx)).Nodup := by
  induction l with
  | nil => simp [NoDupFileIdx]
  | cons a0 t ih => simp only [NoDupFileIdx, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupFileIdx_ap_id (a : FileSlot) (l : List FileSlot) (h : NoDupFileIdx l) (h2 : ∀ x ∈ l, x.idx ≠ a.idx) : NoDupFileIdx (l ++ [a]) := by
  rw [NoDupFileIdx_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setFileSlot_idx_s_hh (idx : Nat) (v : Option Nat) (l : List FileSlot) : ((setFileSlot idx v l).map (·.idx)).Sublist (l.map (·.idx)) := by
  induction l with
  | nil => simp [setFileSlot]
  | cons a0 t ih =>
    simp only [setFileSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFileIdx_setFileSlot_id (idx : Nat) (v : Option Nat) (l : List FileSlot) (h : NoDupFileIdx l) : NoDupFileIdx (setFileSlot idx v l) := by
  rw [NoDupFileIdx_n_hh] at h ⊢; exact h.sublist (setFileSlot_idx_s_hh idx v l)
theorem countOccupied_findFileSlot_fle  (k0 : Nat) (l0 : List FileSlot) (e0 : FileSlot) (h : findFileSlot k0 l0 = some e0) : (if e0.fd.isSome then 1 else 0) ≤ countOccupied l0 := by
  induction l0 with
  | nil => simp [findFileSlot] at h
  | cons a0 t0 ih =>
    simp only [findFileSlot] at h; split at h
    · cases h; simp only [countOccupied]; omega
    · have := ih h; simp only [countOccupied]; omega
--w122
theorem na (l : List FileSlot) (x : FileSlot) (h : NoDupFileIdx l) (hx : ∀ y ∈ l, y.idx ≠ x.idx) : NoDupFileIdx (l ++ [x]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih => refine ⟨fun y hy => ?_, ih h.2 (fun y hy => hx y (by simp [hy]))⟩; rcases List.mem_append.1 hy with q | q
                   · exact h.1 y q
                   · simp at q; subst q; exact hx a (by simp)
theorem ca (l : List FileSlot) (i : Nat) : countOccupied (l ++ [{ idx := i, fd := none }]) = countOccupied l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append, countOccupied, ih]
theorem mk0 (n : Nat) : (mkEmptySlots n).length = n ∧ (∀ x ∈ mkEmptySlots n, x.idx < n) ∧ NoDupFileIdx (mkEmptySlots n) ∧ countOccupied (mkEmptySlots n) = 0 := by
  induction n with
  | zero => simp [mkEmptySlots, NoDupFileIdx, countOccupied]
  | succ n ih => obtain ⟨p, q, r, u⟩ := ih; refine ⟨by simp [mkEmptySlots, p], fun x hx => ?_, na _ _ r (fun y hy => Nat.ne_of_lt (q y hy)), by simp only [mkEmptySlots]; rw [ca, u]⟩
                 simp only [mkEmptySlots] at hx; rcases List.mem_append.1 hx with g | g
                 · have := q x g; omega
                 · simp at g; subst g; exact Nat.lt_succ_self _
theorem sf (k : Nat) (v : Option Nat) (l : List FileSlot) : (setFileSlot k v l).length = l.length ∧ (∀ x ∈ setFileSlot k v l, ∃ y ∈ l, x.idx = y.idx) ∧ ∀ t, findFileSlot k l = some t → countOccupied (setFileSlot k v l) + (if t.fd.isSome then 1 else 0) = countOccupied l + (if v.isSome then 1 else 0) := by
  induction l with
  | nil => simp [setFileSlot, findFileSlot]
  | cons a r ih => obtain ⟨p, q, u⟩ := ih; simp only [setFileSlot, findFileSlot]; split
                   · refine ⟨rfl, fun x hx => ?_, fun t e => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨a, by simp, by rw [g]⟩
                       · exact ⟨x, by simp [g], rfl⟩
                     · cases e; simp only [countOccupied]; omega
                   · refine ⟨by simp [p], fun x hx => ?_, fun t e => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨a, by simp, by rw [g]⟩
                       · obtain ⟨y, h1, h2⟩ := q x g; exact ⟨y, by simp [h1], h2⟩
                     · have := u t e; simp only [countOccupied]; omega
theorem sn (k : Nat) (v : Option Nat) (l : List FileSlot) (h : NoDupFileIdx l) : NoDupFileIdx (setFileSlot k v l) := by
  induction l with
  | nil => exact h
  | cons a r ih => simp only [setFileSlot]; split
                   · exact ⟨h.1, h.2⟩
                   · refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := (sf _ _ _).2.1 x hx; rw [h2]; exact h.1 y h1
theorem v0 (s : RsrcState) (k d : Nat) (v : Option Nat) (t : FileSlot) (n : Nat) (h : ValidRsrc s) (h1 : (s.tableRegistered && decide (k < s.tableSize)) = true) (e : findFileSlot k s.slots = some t) (hd : d = if t.fd.isSome then 1 else 0) (hn : n = s.installed + if v.isSome then 1 else 0) : ValidRsrc { s with slots := setFileSlot k v s.slots, installed := n, displaced := s.displaced + d, retiredCount := s.retiredCount + d } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; simp at h1; have q := sf k v s.slots; have r := q.2.2 t e
  refine ⟨sn _ _ _ b1, fun g => absurd (g.symm.trans h1.1) (by simp), fun g => ⟨(b3 g).1, q.1.trans (b3 g).2⟩, fun x hx => ?_, b5, by dsimp only; omega, by dsimp only; omega⟩
  obtain ⟨y, g1, g2⟩ := q.2.1 x hx; rw [g2]; exact b4 y g1
theorem v1 (s : RsrcState) (k f : Nat) (t : FileSlot) (h : ValidRsrc s) (h1 : (s.tableRegistered && decide (k < s.tableSize)) = true) (e : findFileSlot k s.slots = some t) : ValidRsrc { s with slots := setFileSlot k (some f) s.slots, installed := s.installed + 1, displaced := s.displaced + (if t.fd.isSome then 1 else 0), retiredCount := s.retiredCount + (if t.fd.isSome then 1 else 0) } := v0 s k _ _ t _ h h1 e rfl rfl
theorem v2 (s : RsrcState) (k : Nat) (t : FileSlot) (h : ValidRsrc s) (h1 : (s.tableRegistered && decide (k < s.tableSize)) = true) (e : findFileSlot k s.slots = some t) (h2 : t.fd.isSome = true) : ValidRsrc { s with slots := setFileSlot k none s.slots, displaced := s.displaced + 1, retiredCount := s.retiredCount + 1 } := v0 s k 1 none t s.installed h h1 e (by rw [if_pos h2]) rfl
theorem v3 (s : RsrcState) (n : Nat) (h : ValidRsrc s) (h1 : (!s.tableRegistered && decide (0 < n)) = true) : ValidRsrc { s with tableRegistered := true, tableSize := n, slots := mkEmptySlots n, regs := s.regs + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; simp at h1; have q := mk0 n; have z := b2 h1.1; rw [h1.1] at b5; rw [z.2] at b6; simp [countOccupied] at b5 b6
  exact ⟨q.2.2.1, fun g => (by cases g), fun _ => ⟨h1.2, q.1⟩, q.2.1, by simp [b5], by dsimp only; rw [q.2.2.2]; omega, b7⟩
--stepalt have q := v1 s _ _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2
--stepalt have q := v2 s _ _ hv0 (by assumption) (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2
--stepalt have q := v3 s _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2
--stepalt (have q := v1 s _ _ _ hv0 (by assumption) (by assumption); simp_all [ValidRsrc]; done)

--nohint na
--nohint ca
--nohint mk0
--nohint sf
--nohint sn
--nohint v0
--nohint v1
--nohint v2
--nohint v3
--stepalt have q := v0 s _ 1 (some _) _ _ hv0 (by assumption) (by assumption) (by rw [if_pos (by assumption)]) rfl; first | exact q.1 | exact q.2
--stepalt have q := v0 s _ 0 (some _) _ _ hv0 (by assumption) (by assumption) (by rw [if_neg (by assumption)]) rfl; first | exact q.1 | exact q.2
--genstep
theorem step_ok (s : RsrcState) (op : RsrcOp) (h : ValidRsrc s) : ValidRsrc (stepRsrc s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ hv0 (by assumption) (by assumption)) | (exact v2 s _ _ hv0 (by assumption) (by assumption) (by assumption)) | (exact v3 s _ hv0 (by assumption)) | (exact v0 s _ 1 (some _) _ _ hv0 (by assumption) (by assumption) (by rw [if_pos (by assumption)]) rfl) | (exact v0 s _ 0 (some _) _ _ hv0 (by assumption) (by assumption) (by rw [if_neg (by assumption)]) rfl) | (simp only [ValidRsrc] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | ((have q := v1 s _ _ _ hv0 (by assumption) (by assumption); simp_all [ValidRsrc]; done)) | (simp_all; done) | (simp_all; omega) | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx] | simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx] | skip)
--endgenstep


theorem run_ok (ops : List RsrcOp) : ∀ s, ValidRsrc s → ValidRsrc (runRsrc s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRsrc (initRsrc ) := by
  first | (simp [ValidRsrc, initRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done) | grind [ValidRsrc, initRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle] | (simp [ValidRsrc, initRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; omega)
theorem reach_ok  (ops : List RsrcOp) : ValidRsrc (runRsrc (initRsrc ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRsrc (initRsrc ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRsrc, initRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done) | grind [ValidRsrc, initRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle] | (simp [ValidRsrc, initRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]))
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
  · grind [ValidRsrc, stepRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]
  · grind [ValidRsrc, stepRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]
  · grind [ValidRsrc, stepRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]
  · grind [ValidRsrc, stepRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]
  · grind [ValidRsrc, stepRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]
  · grind [ValidRsrc, stepRsrc, mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
  · (simp_all [mkEmptySlots, findFileSlot, setFileSlot, countOccupied, NoDupFileIdx, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace, findFileSlot_mem, findFileSlot_none, findFileSlot_isNone, findFileSlot_uniq, countOccupied_findFileSlot_le, countOccupied_append, NoDupFileIdx_append, setFileSlot_len_le, setFileSlot_len_eq, setFileSlot_key, NoDupFileIdx_setFileSlot_p, NoDupFileIdx_cat_idx, findFileSlot_gs, findFileSlot_gn, countOccupied_app_add, NoDupFileIdx_ap_id, NoDupFileIdx_setFileSlot_id, countOccupied_findFileSlot_fle]; done)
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
  · decide +kernel
