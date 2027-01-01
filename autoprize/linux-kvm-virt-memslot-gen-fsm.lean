/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-memslot-gen-fsm
  Accepted 2026-12-31, proof id 59799, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem countInvalid_append (l m : List Memslot) : countInvalid (l ++ m) = countInvalid l + countInvalid m := by
  induction l <;> first | grind [countInvalid] | grind (splits := 20) [countInvalid, Option.isSome]
theorem setSlotInvalid_len_le (id : Nat) (l : List Memslot) : (setSlotInvalid id l).length ≤ l.length := by
  induction l <;> first | grind [setSlotInvalid] | grind (splits := 20) [setSlotInvalid, Option.isSome]
theorem setSlotInvalid_len_eq (id : Nat) (l : List Memslot) : (setSlotInvalid id l).length = l.length := by
  induction l <;> first | grind [setSlotInvalid] | grind (splits := 20) [setSlotInvalid, Option.isSome]
theorem hasSlotId_ex_slotId (k : Nat) (l : List Memslot) : hasSlotId k l = true ↔ ∃ e ∈ l, e.slotId = k := by
  induction l <;> first | grind [hasSlotId] | grind (splits := 20) [hasSlotId, Option.isSome]
theorem AllSlotsValid_cat (k : Nat) (l m : List Memslot) : AllSlotsValid k (l ++ m) ↔ AllSlotsValid k l ∧ AllSlotsValid k m := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem AllSlotsValid_setSlotInvalid_p (k : Nat) (q : Nat) (l : List Memslot) (h : AllSlotsValid k l) : AllSlotsValid k (setSlotInvalid q l) := by
  induction l <;> first | grind [AllSlotsValid, setSlotInvalid] | grind (splits := 20) [AllSlotsValid, setSlotInvalid, Option.isSome]
theorem AllSlotsValid_mono (k j : Nat) (l : List Memslot) (h : AllSlotsValid k l) (hj : k ≤ j) : AllSlotsValid j l := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem AllSlotsValid_lt_slotId (k : Nat) (l : List Memslot) (e : Memslot) (h : AllSlotsValid k l) (hm : e ∈ l) : e.slotId < k := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem hasSlotId_gx (id : Nat) (l : List Memslot) : hasSlotId id l = true ↔ ∃ x ∈ l, (x.slotId == id) := by
  induction l <;> first | grind [hasSlotId] | grind (splits := 20) [hasSlotId, Option.isSome]
theorem hasActiveSlot_gx (id : Nat) (l : List Memslot) : hasActiveSlot id l = true ↔ ∃ x ∈ l, (x.slotId == id && !x.invalid) := by
  induction l <;> first | grind [hasActiveSlot] | grind (splits := 20) [hasActiveSlot, Option.isSome]
theorem overlapsAny_gx (base npages : Nat) (l : List Memslot) : overlapsAny base npages l = true ↔ ∃ x ∈ l, (gpaOverlapsBool base npages x.baseGfn x.npages) := by
  induction l <;> first | grind [overlapsAny] | grind (splits := 20) [overlapsAny, Option.isSome]
theorem AllSlotsValid_gp (maxS : Nat) (l : List Memslot) : AllSlotsValid maxS l ↔ ∀ x ∈ l, (0 < x.npages ∧ x.slotId < maxS) := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem hasSlotId_app_or (id : Nat) (l m : List Memslot) : hasSlotId id (l ++ m) = (hasSlotId id l || hasSlotId id m) := by
  induction l <;> first | grind [hasSlotId] | grind (splits := 20) [hasSlotId, Option.isSome]
theorem hasActiveSlot_app_or (id : Nat) (l m : List Memslot) : hasActiveSlot id (l ++ m) = (hasActiveSlot id l || hasActiveSlot id m) := by
  induction l <;> first | grind [hasActiveSlot] | grind (splits := 20) [hasActiveSlot, Option.isSome]
theorem overlapsAny_app_or (base npages : Nat) (l m : List Memslot) : overlapsAny base npages (l ++ m) = (overlapsAny base npages l || overlapsAny base npages m) := by
  induction l <;> first | grind [overlapsAny] | grind (splits := 20) [overlapsAny, Option.isSome]
theorem countInvalid_app_add  (l m : List Memslot) : countInvalid  (l ++ m) = countInvalid  l + countInvalid  m := by
  induction l <;> first | grind [countInvalid] | grind (splits := 20) [countInvalid, Option.isSome]
theorem UniqueSlotIds_n_hh (l : List Memslot) : (UniqueSlotIds l) ↔ (l.map (·.slotId)).Nodup := by
  induction l with
  | nil => simp [UniqueSlotIds]
  | cons a0 t ih => simp only [UniqueSlotIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem UniqueSlotIds_ap_id (a : Memslot) (l : List Memslot) (h : UniqueSlotIds l) (h2 : ∀ x ∈ l, x.slotId ≠ a.slotId) : UniqueSlotIds (l ++ [a]) := by
  rw [UniqueSlotIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setSlotInvalid_slotId_s_hh (id : Nat) (l : List Memslot) : ((setSlotInvalid id l).map (·.slotId)).Sublist (l.map (·.slotId)) := by
  induction l with
  | nil => simp [setSlotInvalid]
  | cons a0 t ih =>
    simp only [setSlotInvalid, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueSlotIds_setSlotInvalid_id (id : Nat) (l : List Memslot) (h : UniqueSlotIds l) : UniqueSlotIds (setSlotInvalid id l) := by
  rw [UniqueSlotIds_n_hh] at h ⊢; exact h.sublist (setSlotInvalid_slotId_s_hh id l)
--w131
theorem av (n : Nat) (l : List Memslot) : AllSlotsValid n l ↔ ∀ m ∈ l, 0 < m.npages ∧ m.slotId < n := by
  induction l with
  | nil => simp [AllSlotsValid]
  | cons a t ih => simp only [AllSlotsValid, ih, List.forall_mem_cons, and_assoc]
theorem us (l : List Memslot) : UniqueSlotIds l ↔ l.Pairwise (fun a b => a.slotId ≠ b.slotId) := by
  induction l with
  | nil => simp [UniqueSlotIds]
  | cons a t ih => rw [List.pairwise_cons, ← ih]; exact Iff.rfl
theorem pg (l : List Memslot) : PairwiseGpaDisjoint l ↔ l.Pairwise (fun a b => gpaDisjoint a.baseGfn a.npages b.baseGfn b.npages) := by
  induction l with
  | nil => simp [PairwiseGpaDisjoint]
  | cons a t ih => rw [List.pairwise_cons, ← ih]; exact Iff.rfl
theorem hs (k : Nat) (l : List Memslot) (h : hasSlotId k l = false) : ∀ m, m ∈ l → k ≠ m.slotId := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [hasSlotId] at h; split at h
                   · cases h
                   · rename_i c; simp at c; intro m hm; rcases List.mem_cons.1 hm with g | g
                     · rw [g]; exact fun e => c e.symm
                     · exact ih h m g
theorem oa (b n : Nat) (l : List Memslot) (h : overlapsAny b n l = false) : ∀ m, m ∈ l → gpaDisjoint b n m.baseGfn m.npages := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [overlapsAny, Bool.or_eq_false_iff] at h; intro m hm; rcases List.mem_cons.1 hm with g | g
                   · rw [g]; have := h.1; simp only [gpaOverlapsBool] at this; simp at this; unfold gpaDisjoint; omega
                   · exact ih h.2 m g
theorem si (k : Nat) (l : List Memslot) : (setSlotInvalid k l).length = l.length ∧ ∀ m ∈ setSlotInvalid k l, ∃ x ∈ l, m.slotId = x.slotId ∧ m.baseGfn = x.baseGfn ∧ m.npages = x.npages := by
  induction l with
  | nil => simp [setSlotInvalid]
  | cons a t ih => simp only [setSlotInvalid]; split
                   · refine ⟨rfl, fun m hm => ?_⟩; rcases List.mem_cons.1 hm with g | g
                     · exact ⟨a, by simp, by rw [g]; exact ⟨rfl, rfl, rfl⟩⟩
                     · exact ⟨m, by simp [g], rfl, rfl, rfl⟩
                   · refine ⟨by simp [ih.1], fun m hm => ?_⟩; rcases List.mem_cons.1 hm with g | g
                     · exact ⟨a, by simp, by rw [g]; exact ⟨rfl, rfl, rfl⟩⟩
                     · obtain ⟨x, h1, h2⟩ := ih.2 m g; exact ⟨x, by simp [h1], h2⟩
theorem sj (k : Nat) (l : List Memslot) (h : UniqueSlotIds l) (h2 : PairwiseGpaDisjoint l) : UniqueSlotIds (setSlotInvalid k l) ∧ PairwiseGpaDisjoint (setSlotInvalid k l) := by
  induction l with
  | nil => exact ⟨h, h2⟩
  | cons a t ih => have q := ih h.2 h2.2; simp only [setSlotInvalid]; split
                   · exact ⟨h, h2⟩
                   · refine ⟨⟨fun m hm => ?_, q.1⟩, ⟨fun m hm => ?_, q.2⟩⟩ <;> obtain ⟨x, h1, h3, h4, h5⟩ := (si k t).2 m hm
                     · rw [h3]; exact h.1 x h1
                     · rw [h4, h5]; exact h2.1 x h1
theorem ci (l : List Memslot) : countInvalid l + (l.filter (fun m => !m.invalid)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countInvalid, List.filter_cons]; cases a.invalid <;> simp <;> omega
theorem v1 (s : KvmMemslotState) (k b n : Nat) (h : ValidMemslots s) (e : (decide (0 < n) && decide (k < s.maxSlots) && !hasSlotId k s.slots && !overlapsAny b n s.slots) = true) : ValidMemslots { s with slots := { slotId := k, baseGfn := b, npages := n, invalid := false } :: s.slots, generation := s.generation + 1, creates := s.creates + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; simp at e
  exact ⟨b1, b2, b3, ⟨e.1.1.1, e.1.1.2, b4⟩, ⟨hs _ _ e.1.2, b5⟩, ⟨oa _ _ _ e.2, b6⟩, by simp only [List.length_cons]; omega, by dsimp only; omega⟩
theorem v2 (s : KvmMemslotState) (k : Nat) (h : ValidMemslots s) : ValidMemslots { s with slots := setSlotInvalid k s.slots, generation := s.generation + 1, invalidations := s.invalidations + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; have q := sj k _ b5 b6
  refine ⟨b1, b2, b3, (av _ _).2 fun m hm => ?_, q.1, q.2, by dsimp only; rw [(si _ _).1]; exact b7, by dsimp only; omega⟩
  obtain ⟨x, h1, h3, h4, h5⟩ := (si k _).2 m hm; rw [h3, h5]; exact (av _ _).1 b4 x h1
theorem v3 (s : KvmMemslotState) (h : ValidMemslots s) : ValidMemslots { s with slots := s.slots.filter (fun m => !m.invalid), generation := s.generation + 1, reclaimCycles := s.reclaimCycles + 1, reclaimed := s.reclaimed + countInvalid s.slots } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; have q := ci s.slots
  exact ⟨b1, b2, b3, (av _ _).2 fun m hm => (av _ _).1 b4 m (List.mem_filter.1 hm).1, (us _).2 (((us _).1 b5).filter _), (pg _).2 (((pg _).1 b6).filter _), by dsimp only; omega, by dsimp only; omega⟩
--stepalt have q := v1 s _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ hv0; first | exact q.1 | exact q.2
--stepalt have q := v3 s hv0; first | exact q.1 | exact q.2

--nohint av
--nohint us
--nohint pg
--nohint hs
--nohint oa
--nohint si
--nohint sj
--nohint ci
--nohint v1
--nohint v2
--nohint v3
--genstep
theorem step_ok (s : KvmMemslotState) (op : MemslotOp) (h : ValidMemslots s) : ValidMemslots (stepMemslots s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ hv0 (by assumption)) | (exact v2 s _ hv0) | (exact v3 s hv0) | (simp only [ValidMemslots] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint] | simp_all [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint] | skip)
--endgenstep


theorem run_ok (ops : List MemslotOp) : ∀ s, ValidMemslots s → ValidMemslots (runMemslots s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ms mv : Nat) : ValidMemslots (initMemslots ms mv) := by
  first | (simp [ValidMemslots, initMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]; done) | grind [ValidMemslots, initMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id] | (simp [ValidMemslots, initMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]; omega)
theorem reach_ok (ms mv : Nat) (ops : List MemslotOp) : ValidMemslots (runMemslots (initMemslots ms mv) ops) := run_ok ops _ (init_ok ms mv)
grind_pattern reach_ok => runMemslots (initMemslots ms mv) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMemslots, initMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]; done) | grind [ValidMemslots, initMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id] | (simp [ValidMemslots, initMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | rfl | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | rfl | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | rfl | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | rfl | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | rfl | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | rfl | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | rfl | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemslots]) <;> (repeat' split) <;> first | rfl | grind [gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]))
  · rfl
  · rfl
  · rfl
  · grind [ValidMemslots, stepMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]
  · grind [ValidMemslots, stepMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]
  · grind [ValidMemslots, stepMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]
  · grind [ValidMemslots, stepMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]
  · grind [ValidMemslots, stepMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]
  · grind [ValidMemslots, stepMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]
  · grind [ValidMemslots, stepMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]
  · grind [ValidMemslots, stepMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]
  · grind [ValidMemslots, stepMemslots, gpaDisjoint, gpaOverlapsBool, hasSlotId, hasActiveSlot, setSlotInvalid, overlapsAny, countInvalid, AllSlotsValid, UniqueSlotIds, PairwiseGpaDisjoint, countInvalid_append, setSlotInvalid_len_le, setSlotInvalid_len_eq, hasSlotId_ex_slotId, AllSlotsValid_cat, AllSlotsValid_setSlotInvalid_p, AllSlotsValid_mono, AllSlotsValid_lt_slotId, hasSlotId_gx, hasActiveSlot_gx, overlapsAny_gx, AllSlotsValid_gp, hasSlotId_app_or, hasActiveSlot_app_or, overlapsAny_app_or, countInvalid_app_add, UniqueSlotIds_ap_id, UniqueSlotIds_setSlotInvalid_id]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
