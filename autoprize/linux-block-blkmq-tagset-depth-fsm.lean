/-
  AutoPrize (autoprize.org), problem linux-block-blkmq-tagset-depth-fsm
  Accepted 2026-12-31, proof id 59966, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findTag_mem (k : Nat) (l : List TagSlot) (e : TagSlot) (h : findTag k l = some e) : e ∈ l ∧ e.tagId = k := by
  induction l <;> first | grind [findTag] | grind (splits := 20) [findTag, Option.isSome]
theorem findTag_none (k : Nat) (l : List TagSlot) (h : findTag k l = none) : ∀ e ∈ l, e.tagId ≠ k := by
  induction l <;> first | grind [findTag] | grind (splits := 20) [findTag, Option.isSome]
theorem findTag_isNone (k : Nat) (l : List TagSlot) (h : (findTag k l).isSome = false) : findTag k l = none := by
  induction l <;> first | grind [findTag, Option.isSome] | grind (splits := 20) [findTag, Option.isSome, Option.isSome]
theorem findTag_uniq (l : List TagSlot) (e : TagSlot) (hn : NoDupTagId l) (h : e ∈ l) : findTag e.tagId l = some e := by
  induction l <;> first | grind [findTag, NoDupTagId] | grind (splits := 20) [findTag, NoDupTagId, Option.isSome]
theorem updateTag_mem (k : Nat) (fn : TagSlot → TagSlot) (l : List TagSlot) (x : TagSlot) (h : x ∈ updateTag k fn l) : x ∈ l ∨ ∃ e, findTag k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findTag, updateTag] | grind (splits := 20) [findTag, updateTag, Option.isSome]
theorem updateTag_same (k : Nat) (fn : TagSlot → TagSlot) (l : List TagSlot) (hf : ∀ e, (fn e).tagId = e.tagId) : findTag k (updateTag k fn l) = (findTag k l).map fn := by
  induction l <;> first | grind [findTag, updateTag] | grind (splits := 20) [findTag, updateTag, Option.isSome]
theorem updateTag_other (k j : Nat) (fn : TagSlot → TagSlot) (l : List TagSlot) (hf : ∀ e, (fn e).tagId = e.tagId) (h : j ≠ k) : findTag j (updateTag k fn l) = findTag j l := by
  induction l <;> first | grind [findTag, updateTag] | grind (splits := 20) [findTag, updateTag, Option.isSome]
theorem updateTag_memk (k : Nat) (fn : TagSlot → TagSlot) (l : List TagSlot) (x : TagSlot) (hf : ∀ e, (fn e).tagId = e.tagId) (hn : NoDupTagId l) (h : x ∈ updateTag k fn l) : (x ∈ l ∧ x.tagId ≠ k) ∨ ∃ e, findTag k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findTag, updateTag, NoDupTagId, updateTag_mem, findTag_mem] | grind (splits := 20) [findTag, updateTag, NoDupTagId, updateTag_mem, findTag_mem, Option.isSome]
theorem updateTag_length (k : Nat) (fn : TagSlot → TagSlot) (l : List TagSlot) : (updateTag k fn l).length = l.length := by
  induction l <;> first | grind [updateTag] | grind (splits := 20) [updateTag, Option.isSome]
theorem NoDupTagId_updateTag (k : Nat) (fn : TagSlot → TagSlot) (l : List TagSlot) (hf : ∀ e, (fn e).tagId = e.tagId) (h : NoDupTagId l) : NoDupTagId (updateTag k fn l) := by
  induction l <;> first | grind [updateTag, NoDupTagId, findTag_mem, updateTag_mem] | grind (splits := 20) [updateTag, NoDupTagId, findTag_mem, updateTag_mem, Option.isSome]
theorem NoDupTagId_append (l : List TagSlot) (a : TagSlot) (h : NoDupTagId l) (h2 : ∀ x ∈ l, x.tagId ≠ a.tagId) : NoDupTagId (l ++ [a]) := by
  induction l <;> first | grind [NoDupTagId] | grind (splits := 20) [NoDupTagId, Option.isSome]
theorem NoDupTagId_cat_tagId (l m : List TagSlot) : NoDupTagId (l ++ m) ↔ NoDupTagId l ∧ NoDupTagId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.tagId ≠ y.tagId := by
  induction l <;> first | grind [NoDupTagId] | grind (splits := 20) [NoDupTagId, Option.isSome]
theorem findTag_gs (tid : Nat) (l : List TagSlot) (x : TagSlot) (h : findTag tid l = some x) : x ∈ l ∧ (x.tagId == tid) := by
  induction l <;> first | grind [findTag] | grind (splits := 20) [findTag, Option.isSome]
theorem findTag_gn (tid : Nat) (l : List TagSlot) (h : findTag tid l = none) : ∀ x ∈ l, ¬(x.tagId == tid) := by
  induction l <;> first | grind [findTag] | grind (splits := 20) [findTag, Option.isSome]
theorem findFreeSlot_gs (wantRes : Bool) (l : List TagSlot) (x : TagSlot) (h : findFreeSlot wantRes l = some x) : x ∈ l ∧ (x.reserved == wantRes && !x.inUse) := by
  induction l <;> first | grind [findFreeSlot] | grind (splits := 20) [findFreeSlot, Option.isSome]
theorem findFreeSlot_gn (wantRes : Bool) (l : List TagSlot) (h : findFreeSlot wantRes l = none) : ∀ x ∈ l, ¬(x.reserved == wantRes && !x.inUse) := by
  induction l <;> first | grind [findFreeSlot] | grind (splits := 20) [findFreeSlot, Option.isSome]
theorem countUsed_app_add (wantRes : Bool) (l m : List TagSlot) : countUsed wantRes (l ++ m) = countUsed wantRes l + countUsed wantRes m := by
  induction l <;> first | grind [countUsed] | grind (splits := 20) [countUsed, Option.isSome]
theorem countUsed_updateTag (wantRes : Bool) (k : Nat) (fn : TagSlot → TagSlot) (l : List TagSlot) (e : TagSlot) (h : findTag k l = some e) : countUsed wantRes (updateTag k fn l) + ((if e.reserved == wantRes && e.inUse then 1 else 0)) = countUsed wantRes l + ((if (fn e).reserved == wantRes && (fn e).inUse then 1 else 0)) := by
  induction l <;> first | grind [findTag, updateTag, countUsed] | grind (splits := 20) [findTag, updateTag, countUsed, Option.isSome]
theorem countUsed_findTag_ge (wantRes : Bool) (k : Nat) (l : List TagSlot) (e : TagSlot) (h : findTag k l = some e) : ((if e.reserved == wantRes && e.inUse then 1 else 0)) ≤ countUsed wantRes l := by
  induction l <;> first | grind [findTag, countUsed] | grind (splits := 20) [findTag, countUsed, Option.isSome]
theorem NoDupTagId_n_hh (l : List TagSlot) : (NoDupTagId l) ↔ (l.map (·.tagId)).Nodup := by
  induction l with
  | nil => simp [NoDupTagId]
  | cons a0 t ih => simp only [NoDupTagId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupTagId_ap_id (a : TagSlot) (l : List TagSlot) (h : NoDupTagId l) (h2 : ∀ x ∈ l, x.tagId ≠ a.tagId) : NoDupTagId (l ++ [a]) := by
  rw [NoDupTagId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateTag_tagId_s_hh (tid : Nat) (f : TagSlot → TagSlot) (l : List TagSlot) (hf_f : ∀ x, (f x).tagId = x.tagId) : ((updateTag tid f l).map (·.tagId)).Sublist (l.map (·.tagId)) := by
  induction l with
  | nil => simp [updateTag]
  | cons a0 t ih =>
    simp only [updateTag, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupTagId_updateTag_id (tid : Nat) (f : TagSlot → TagSlot) (l : List TagSlot) (hf_f : ∀ x, (f x).tagId = x.tagId) (h : NoDupTagId l) : NoDupTagId (updateTag tid f l) := by
  rw [NoDupTagId_n_hh] at h ⊢; exact h.sublist (updateTag_tagId_s_hh tid f l hf_f)
theorem countUsed_findTag_fle (wantRes : Bool) (k0 : Nat) (l0 : List TagSlot) (e0 : TagSlot) (h : findTag k0 l0 = some e0) : (if e0.reserved == wantRes && e0.inUse then 1 else 0) ≤ countUsed wantRes l0 := by
  induction l0 with
  | nil => simp [findTag] at h
  | cons a0 t0 ih =>
    simp only [findTag] at h; split at h
    · cases h; simp only [countUsed]; omega
    · have := ih h; simp only [countUsed]; omega
--w122
theorem pn (a n : Nat) : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, a ≤ x ∧ x < a + n) → l.length ≤ n := by
  induction n with
  | zero => intro l _ h; cases l with
    | nil => exact Nat.le_refl _
    | cons c t => have := h c (by simp); omega
  | succ n ih => intro l h h1; by_cases c : (a + n) ∈ l
                 · have := ih _ (h.erase (a + n)) (fun x hx => by
                     have q := h1 x (List.mem_of_mem_erase hx); have : x ≠ a + n := ((List.Nodup.mem_erase_iff h).1 hx).1
                     omega)
                   have q := List.length_erase_of_mem c; have := List.length_pos_of_mem c; omega
                 · have := ih l h (fun x hx => by
                     have q := h1 x hx; have : x ≠ a + n := fun e => c (e ▸ hx)
                     omega)
                   omega
theorem fs (b : Bool) (l : List TagSlot) (t : TagSlot) (h : findFreeSlot b l = some t) : t ∈ l ∧ t.reserved = b ∧ t.inUse = false := by
  induction l with
  | nil => simp [findFreeSlot] at h
  | cons a r ih => simp only [findFreeSlot] at h; split at h
                   · rename_i c; cases h; simp at c; exact ⟨by simp, c.1, c.2⟩
                   · have q := ih h; exact ⟨by simp [q.1], q.2⟩
theorem ft (k : Nat) (l : List TagSlot) (t : TagSlot) (h : findTag k l = some t) : t ∈ l ∧ t.tagId = k := by
  induction l with
  | nil => simp [findTag] at h
  | cons a r ih => simp only [findTag] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have q := ih h; exact ⟨by simp [q.1], q.2⟩
def us (b : Bool) (t : TagSlot) : Nat := if t.reserved == b && t.inUse then 1 else 0
theorem uu (k : Nat) (f : TagSlot → TagSlot) (hf : ∀ x, (f x).tagId = x.tagId) (l : List TagSlot) (hn : NoDupTagId l) (t : TagSlot) (ht : t ∈ l) (hk : t.tagId = k) : (updateTag k f l).length = l.length ∧ (∀ b, countUsed b (updateTag k f l) + us b t = countUsed b l + us b (f t)) ∧ (∀ x ∈ updateTag k f l, x ∈ l ∨ x = f t) ∧ NoDupTagId (updateTag k f l) := by
  induction l with
  | nil => simp at ht
  | cons a r ih => simp only [updateTag]; split
                   · rename_i c; simp at c; have e : t = a := by rcases List.mem_cons.1 ht with g | g
                                                                 · exact g
                                                                 · exact absurd (c.trans hk.symm) (hn.1 t g)
                     subst e; refine ⟨rfl, fun b => ?_, fun x hx => ?_, fun x hx => by rw [hf]; exact hn.1 x hx, hn.2⟩
                     · simp only [countUsed, us]; omega
                     · rcases List.mem_cons.1 hx with g | g <;> simp [g]
                   · rename_i c; simp at c; have ht2 := (List.mem_cons.1 ht).resolve_left (fun e => c (e ▸ hk))
                     obtain ⟨a1, a2, a3, a4⟩ := ih hn.2 ht2; refine ⟨by simp [a1], fun b => by have := a2 b; simp only [countUsed]; omega, fun x hx => ?_, fun x hx => ?_, a4⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · rcases a3 x g with r | r <;> simp [r]
                     · rcases a3 x hx with r | r
                       · exact hn.1 x r
                       · rw [r, hf, hk]; exact c
theorem ndm (l : List TagSlot) (h : NoDupTagId l) : (l.map (fun t => t.tagId)).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih => rw [List.map_cons, List.nodup_cons]; exact ⟨fun q => by obtain ⟨x, h1, h2⟩ := List.mem_map.1 q; exact h.1 x h1 h2.symm, ih h.2⟩
theorem cl (b : Bool) (l : List TagSlot) : countUsed b l ≤ (l.filter (fun t => t.reserved == b)).length ∧ ((∃ t ∈ l, t.reserved = b ∧ t.inUse = false) → countUsed b l + 1 ≤ (l.filter (fun t => t.reserved == b)).length) := by
  induction l with
  | nil => simp [countUsed]
  | cons a r ih => rw [List.filter_cons]; simp only [countUsed]; refine ⟨?_, ?_⟩
                   · by_cases c : a.reserved = b <;> cases d : a.inUse <;> simp [c] <;> omega
                   · rintro ⟨t, h1, h2, h3⟩; rcases List.mem_cons.1 h1 with g | g
                     · subst g; simp [h2, h3]; omega
                     · have q := ih.2 ⟨t, g, h2, h3⟩; by_cases c : a.reserved = b <;> cases d : a.inUse <;> simp [c] <;> omega
theorem bd (s : BlkMqTagState) (h : ValidBlkMqTags s) (b : Bool) (t : TagSlot) (e : findFreeSlot b s.slots = some t) : countUsed b s.slots + 1 ≤ if b then s.nrReserved else s.nrTags - s.nrReserved := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h; have q := fs _ _ _ e; have z := (cl b s.slots).2 ⟨t, q⟩
  have nd : ((s.slots.filter (fun t => t.reserved == b)).map (fun t => t.tagId)).Nodup := (ndm _ b6).sublist (List.filter_sublist.map _)
  have r : ∀ x ∈ (s.slots.filter (fun t => t.reserved == b)).map (fun t => t.tagId), x < s.nrTags ∧ b = decide (x < s.nrReserved) := by
    intro x hx; obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx; have h3 := List.mem_filter.1 h1; have := b7 y h3.1; have h4 := h3.2; simp only [beq_iff_eq] at h4; rw [← h2]; exact ⟨this.1, h4.symm.trans this.2⟩
  cases b
  · have := pn s.nrReserved (s.nrTags - s.nrReserved) _ nd (fun x hx => by have := r x hx; simp at this; omega)
    simp only [List.length_map] at this; simp; omega
  · have := pn 0 s.nrReserved _ nd (fun x hx => by have := r x hx; simp at this; omega)
    simp only [List.length_map] at this; simp; omega
theorem al (s : BlkMqTagState) (h : ValidBlkMqTags s) (b : Bool) (t : TagSlot) (e : findFreeSlot b s.slots = some t) : (updateTag t.tagId (fun x => { x with inUse := true }) s.slots).length = s.slots.length ∧ NoDupTagId (updateTag t.tagId (fun x => { x with inUse := true }) s.slots) ∧ (∀ x ∈ updateTag t.tagId (fun x => { x with inUse := true }) s.slots, x.tagId < s.nrTags ∧ x.reserved = decide (x.tagId < s.nrReserved)) ∧ countUsed b (updateTag t.tagId (fun x => { x with inUse := true }) s.slots) = countUsed b s.slots + 1 ∧ countUsed (!b) (updateTag t.tagId (fun x => { x with inUse := true }) s.slots) = countUsed (!b) s.slots := by
  have q := fs _ _ _ e; have u := uu t.tagId (fun x => { x with inUse := true }) (fun _ => rfl) _ h.2.2.2.2.2.1 t q.1 rfl
  refine ⟨u.1, u.2.2.2, fun x hx => ?_, ?_, ?_⟩
  · rcases u.2.2.1 x hx with g | g
    · exact h.2.2.2.2.2.2.1 x g
    · rw [g]; exact h.2.2.2.2.2.2.1 t q.1
  · have := u.2.1 b; simp [us, q.2.1, q.2.2] at this; exact this
  · have := u.2.1 (!b); simp [us, q.2.1, q.2.2] at this; exact this
theorem fr (s : BlkMqTagState) (h : ValidBlkMqTags s) (k : Nat) (t : TagSlot) (e : findTag k s.slots = some t) (hu : t.inUse = true) : (updateTag k (fun x => { x with inUse := false }) s.slots).length = s.slots.length ∧ NoDupTagId (updateTag k (fun x => { x with inUse := false }) s.slots) ∧ (∀ x ∈ updateTag k (fun x => { x with inUse := false }) s.slots, x.tagId < s.nrTags ∧ x.reserved = decide (x.tagId < s.nrReserved)) ∧ countUsed t.reserved (updateTag k (fun x => { x with inUse := false }) s.slots) + 1 = countUsed t.reserved s.slots ∧ countUsed (!t.reserved) (updateTag k (fun x => { x with inUse := false }) s.slots) = countUsed (!t.reserved) s.slots := by
  have q := ft _ _ _ e; have u := uu k (fun x => { x with inUse := false }) (fun _ => rfl) _ h.2.2.2.2.2.1 t q.1 q.2
  refine ⟨u.1, u.2.2.2, fun x hx => ?_, ?_, ?_⟩
  · rcases u.2.2.1 x hx with g | g
    · exact h.2.2.2.2.2.2.1 x g
    · rw [g]; exact h.2.2.2.2.2.2.1 t q.1
  · have := u.2.1 t.reserved; simp [us, hu] at this; exact this
  · have := u.2.1 (!t.reserved); simp [us, hu] at this; exact this
theorem v1 (s : BlkMqTagState) (t : TagSlot) (h : ValidBlkMqTags s) (e : findFreeSlot true s.slots = some t) : ValidBlkMqTags { s with slots := updateTag t.tagId (fun x => { x with inUse := true }) s.slots, usedReserved := s.usedReserved + 1, resAllocs := s.resAllocs + 1 } := by
  have a := al s h _ _ e; have z := bd s h _ _ e; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h; simp at z; have a5 := a.2.2.2.2; rw [Bool.not_true] at a5
  exact ⟨b1, b2, b3, b4, a.1.trans b5, a.2.1, a.2.2.1, by dsimp only; rw [a.2.2.2.1, b8], by dsimp only; omega, by dsimp only; rw [a5, b10], b11, by dsimp only; omega, b13⟩
theorem v2 (s : BlkMqTagState) (t : TagSlot) (h : ValidBlkMqTags s) (e : findFreeSlot false s.slots = some t) : ValidBlkMqTags { s with slots := updateTag t.tagId (fun x => { x with inUse := true }) s.slots, usedRegular := s.usedRegular + 1, regAllocs := s.regAllocs + 1 } := by
  have a := al s h _ _ e; have z := bd s h _ _ e; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h; simp at z; have a5 := a.2.2.2.2; rw [Bool.not_false] at a5
  exact ⟨b1, b2, b3, b4, a.1.trans b5, a.2.1, a.2.2.1, by dsimp only; rw [a5, b8], b9, by dsimp only; rw [a.2.2.2.1, b10], by dsimp only; omega, b12, by dsimp only; omega⟩
theorem v3 (s : BlkMqTagState) (k : Nat) (t : TagSlot) (h : ValidBlkMqTags s) (e : findTag k s.slots = some t) (hu : t.inUse = true) (hr : t.reserved = true) : ValidBlkMqTags { s with slots := updateTag k (fun x => { x with inUse := false }) s.slots, usedReserved := s.usedReserved - 1, resFrees := s.resFrees + 1 } := by
  have a := fr s h _ _ e hu; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h; rw [hr] at a; have a4 := a.2.2.2.1; have a5 := a.2.2.2.2; rw [Bool.not_true] at a5
  exact ⟨b1, b2, b3, b4, a.1.trans b5, a.2.1, a.2.2.1, by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [a5, b10], b11, by dsimp only; omega, b13⟩
theorem v4 (s : BlkMqTagState) (k : Nat) (t : TagSlot) (h : ValidBlkMqTags s) (e : findTag k s.slots = some t) (hu : t.inUse = true) (hr : ¬ t.reserved = true) : ValidBlkMqTags { s with slots := updateTag k (fun x => { x with inUse := false }) s.slots, usedRegular := s.usedRegular - 1, regFrees := s.regFrees + 1 } := by
  have a := fr s h _ _ e hu; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h; rw [Bool.not_eq_true] at hr; rw [hr] at a; have a4 := a.2.2.2.1; have a5 := a.2.2.2.2; rw [Bool.not_false] at a5
  exact ⟨b1, b2, b3, b4, a.1.trans b5, a.2.1, a.2.2.1, by dsimp only; rw [a5, b8], b9, by dsimp only; omega, by dsimp only; omega, b12, by dsimp only; omega⟩
--nohint us
--stepalt have q := v1 s _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.2.2
--stepalt have q := v2 s _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.2.2
--stepalt have q := v3 s _ _ hv0 (by assumption) (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.2.2
--stepalt have q := v4 s _ _ hv0 (by assumption) (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2.2.2.2.2

--nohint pn
--nohint fs
--nohint ft
--nohint uu
--nohint ndm
--nohint cl
--nohint bd
--nohint al
--nohint fr
--nohint v1
--nohint v2
--nohint v3
--nohint v4
theorem mkz (r : Nat) : ∀ n, (∀ c ∈ mkTags r n, c.tagId < n ∧ c.reserved = decide (c.tagId < r) ∧ c.inUse = false) ∧ NoDupTagId (mkTags r n) ∧ (mkTags r n).length = n := by
  have ap : ∀ (l : List TagSlot) (a : TagSlot), (∀ x ∈ l, x.tagId ≠ a.tagId) → NoDupTagId l → NoDupTagId (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; exact ⟨by simp, trivial⟩
    | cons b t ih => intro h1 h2; refine ⟨fun x hx => ?_, ih (fun x hx => h1 x (by simp [hx])) h2.2⟩
                     rcases List.mem_append.1 hx with g | g
                     · exact h2.1 x g
                     · simp at g; rw [g]; exact h1 b (by simp)
  intro n; induction n with
  | zero => exact ⟨by simp [mkTags], trivial, rfl⟩
  | succ n ih => refine ⟨fun c hc => ?_, ap _ _ (fun x hx => Nat.ne_of_lt (ih.1 x hx).1) ih.2.1, by simp [mkTags, ih.2.2]⟩
                 rcases List.mem_append.1 hc with g | g
                 · have := ih.1 c g; exact ⟨by omega, this.2⟩
                 · simp only [List.mem_singleton] at g; rw [g]; exact ⟨by simp, rfl, rfl⟩
--nohint mkz

theorem ucz (b : Bool) (l : List TagSlot) (h : ∀ e ∈ l, e.inUse = false) : countUsed b l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countUsed]; rw [ih (fun e he => h e (by simp [he])), h a (by simp)]; simp
theorem ky (c d : Nat) (h1 : 0 < c) (h2 : 0 < d) : ValidBlkMqTags { nrTags := c + d, nrReserved := c, activeDepth := c + d, slots := mkTags c (c + d), usedReserved := 0, usedRegular := 0, resAllocs := 0, resFrees := 0, regAllocs := 0, regFrees := 0, depthUpdates := 0, rejectCount := 0 } := by
  obtain ⟨p, q, r⟩ := mkz c (c + d)
  have u := fun b => ucz b _ (fun e he => (p e he).2.2)
  exact ⟨h1, by simp only; omega, by simp only; omega, Nat.le_refl _, r, q, fun t ht => ⟨(p t ht).1, (p t ht).2.1⟩, (u _).symm, Nat.zero_le _, (u _).symm, Nat.zero_le _, rfl, rfl⟩
--nohint ky
theorem iz (a b : Nat) : ValidBlkMqTags (initBlkMqTags a b) := by
  have h1 : 0 < (if a == 0 then 1 else a) := by split <;> simp_all; omega
  have h2 : 0 < (if b == 0 then 1 else b) := by split <;> simp_all; omega
  exact ky _ _ h1 h2
theorem fnz (b : Bool) (l : List TagSlot) (h : findFreeSlot b l = none) : (l.filter (fun t => t.reserved == b)).length ≤ countUsed b l := by
  induction l with
  | nil => simp [countUsed]
  | cons a t ih => simp only [findFreeSlot] at h; split at h
                   · cases h
                   · rename_i c; have := ih h; simp only [countUsed, List.filter_cons]; cases x : (a.reserved == b) <;> cases y : a.inUse <;> simp_all <;> omega
theorem fpz (l : List TagSlot) : (l.filter (fun t => t.reserved == true)).length + (l.filter (fun t => t.reserved == false)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons]; cases a.reserved <;> simp at ih ⊢ <;> omega
theorem frz (s : BlkMqTagState) (h : ValidBlkMqTags s) (h1 : s.usedReserved < s.nrReserved) : ∃ t, findFreeSlot true s.slots = some t := by
  cases e : findFreeSlot true s.slots with
  | some t => exact ⟨t, rfl⟩
  | none => exfalso; have a := fnz _ _ e; have b := fpz s.slots
            have c := pn s.nrReserved (s.nrTags - s.nrReserved) ((s.slots.filter (fun t => t.reserved == false)).map (fun t => t.tagId)) ((ndm _ h.2.2.2.2.2.1).sublist (List.filter_sublist.map _)) (by
              intro x hx; obtain ⟨t, t1, t2⟩ := List.mem_map.1 hx; obtain ⟨t3, t4⟩ := List.mem_filter.1 t1
              have := h.2.2.2.2.2.2.1 t t3; simp at t4; rw [t4] at this; have t5 := this.2; simp at t5; omega)
            rw [List.length_map] at c; have := h.2.2.2.2.1; have := h.2.2.2.2.2.2.2.1; have := h.2.1; omega
--nohint ucz
--nohint iz
--nohint fnz
--nohint fpz
--nohint frz
--genstep
theorem step_ok (s : BlkMqTagState) (op : TagOp) (h : ValidBlkMqTags s) : ValidBlkMqTags (stepBlkMqTags s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ hv0 (by assumption)) | (exact v2 s _ hv0 (by assumption)) | (exact v3 s _ _ hv0 (by assumption) (by assumption) (by assumption)) | (exact v4 s _ _ hv0 (by assumption) (by assumption) (by assumption)) | (simp only [ValidBlkMqTags] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId] | simp_all [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId] | skip)
--endgenstep


theorem run_ok (ops : List TagOp) : ∀ s, ValidBlkMqTags s → ValidBlkMqTags (runBlkMqTags s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rzz (ops : List TagOp) : ∀ s : BlkMqTagState, ValidBlkMqTags s → ValidBlkMqTags (runBlkMqTags s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b ops
    exact rzz ops _ (iz a b)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | rfl | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | rfl | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | rfl | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | rfl | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkMqTags]) <;> (repeat' split) <;> first | rfl | grind [findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]))
  · (simp_all [findTag, updateTag, findFreeSlot, countUsed, mkTags, initBlkMqTags, stepBlkMqTags, runBlkMqTags, NoDupTagId, ValidBlkMqTags, tagWitnessTrace, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]; done)
  · (simp_all [findTag, updateTag, findFreeSlot, countUsed, mkTags, initBlkMqTags, stepBlkMqTags, runBlkMqTags, NoDupTagId, ValidBlkMqTags, tagWitnessTrace, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]; done)
  · (simp_all [findTag, updateTag, findFreeSlot, countUsed, mkTags, initBlkMqTags, stepBlkMqTags, runBlkMqTags, NoDupTagId, ValidBlkMqTags, tagWitnessTrace, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]; done)
  · rename_i s h h1
    obtain ⟨t, e⟩ := frz s h h1
    simp only [stepBlkMqTags, e]
  · rename_i s h h1
    obtain ⟨t, e⟩ := frz s h h1
    simp only [stepBlkMqTags, e]
  · grind [ValidBlkMqTags, stepBlkMqTags, findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]
  · grind [ValidBlkMqTags, stepBlkMqTags, findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]
  · grind [ValidBlkMqTags, stepBlkMqTags, findTag, updateTag, findFreeSlot, countUsed, mkTags, NoDupTagId, findTag_mem, findTag_none, findTag_isNone, findTag_uniq, updateTag_mem, updateTag_same, updateTag_other, updateTag_memk, updateTag_length, NoDupTagId_updateTag, NoDupTagId_append, NoDupTagId_cat_tagId, findTag_gs, findTag_gn, findFreeSlot_gs, findFreeSlot_gn, countUsed_app_add, countUsed_updateTag, countUsed_findTag_ge, NoDupTagId_ap_id, NoDupTagId_updateTag_id, countUsed_findTag_fle]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
