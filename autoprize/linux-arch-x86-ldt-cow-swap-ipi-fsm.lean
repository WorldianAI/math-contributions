/-
  AutoPrize (autoprize.org), problem linux-arch-x86-ldt-cow-swap-ipi-fsm
  Accepted 2026-12-31, proof id 59962, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDesc_mem (k : Nat) (l : List LdtDesc) (e : LdtDesc) (h : findDesc k l = some e) : e ∈ l ∧ e.entryIdx = k := by
  induction l <;> first | grind [findDesc] | grind (splits := 20) [findDesc, Option.isSome]
theorem findDesc_none (k : Nat) (l : List LdtDesc) (h : findDesc k l = none) : ∀ e ∈ l, e.entryIdx ≠ k := by
  induction l <;> first | grind [findDesc] | grind (splits := 20) [findDesc, Option.isSome]
theorem findDesc_isNone (k : Nat) (l : List LdtDesc) (h : (findDesc k l).isSome = false) : findDesc k l = none := by
  induction l <;> first | grind [findDesc, Option.isSome] | grind (splits := 20) [findDesc, Option.isSome, Option.isSome]
theorem findDesc_uniq (l : List LdtDesc) (e : LdtDesc) (hn : NoDupDescIdx l) (h : e ∈ l) : findDesc e.entryIdx l = some e := by
  induction l <;> first | grind [findDesc, NoDupDescIdx] | grind (splits := 20) [findDesc, NoDupDescIdx, Option.isSome]
theorem removeDesc_len (k : Nat) (l : List LdtDesc) (e : LdtDesc) (h : findDesc k l = some e) : (removeDesc k l).length + 1 = l.length := by
  induction l <;> first | grind [findDesc, removeDesc] | grind (splits := 20) [findDesc, removeDesc, Option.isSome]
theorem findRetired_mem (k : Nat) (l : List RetiredLdt) (e : RetiredLdt) (h : findRetired k l = some e) : e ∈ l ∧ e.epochId = k := by
  induction l <;> first | grind [findRetired] | grind (splits := 20) [findRetired, Option.isSome]
theorem findRetired_none (k : Nat) (l : List RetiredLdt) (h : findRetired k l = none) : ∀ e ∈ l, e.epochId ≠ k := by
  induction l <;> first | grind [findRetired] | grind (splits := 20) [findRetired, Option.isSome]
theorem findRetired_isNone (k : Nat) (l : List RetiredLdt) (h : (findRetired k l).isSome = false) : findRetired k l = none := by
  induction l <;> first | grind [findRetired, Option.isSome] | grind (splits := 20) [findRetired, Option.isSome, Option.isSome]
theorem findRetired_uniq (l : List RetiredLdt) (e : RetiredLdt) (hn : NoDupEpoch l) (h : e ∈ l) : findRetired e.epochId l = some e := by
  induction l <;> first | grind [findRetired, NoDupEpoch] | grind (splits := 20) [findRetired, NoDupEpoch, Option.isSome]
theorem removeRetired_len (k : Nat) (l : List RetiredLdt) (e : RetiredLdt) (h : findRetired k l = some e) : (removeRetired k l).length + 1 = l.length := by
  induction l <;> first | grind [findRetired, removeRetired] | grind (splits := 20) [findRetired, removeRetired, Option.isSome]
theorem removeDesc_mem (k : Nat) (l : List LdtDesc) (x : LdtDesc) (h : x ∈ removeDesc k l) : x ∈ l := by
  induction l <;> first | grind [removeDesc] | grind (splits := 20) [removeDesc, Option.isSome]
theorem NoDupDescIdx_removeDesc (k : Nat) (l : List LdtDesc) (h : NoDupDescIdx l) : NoDupDescIdx (removeDesc k l) := by
  induction l <;> first | grind [removeDesc, NoDupDescIdx, removeDesc_mem] | grind (splits := 20) [removeDesc, NoDupDescIdx, removeDesc_mem, Option.isSome]
theorem removeDesc_ne (k : Nat) (l : List LdtDesc) (x : LdtDesc) (hn : NoDupDescIdx l) (h : x ∈ removeDesc k l) : x.entryIdx ≠ k := by
  induction l <;> first | grind [removeDesc, NoDupDescIdx, removeDesc_mem] | grind (splits := 20) [removeDesc, NoDupDescIdx, removeDesc_mem, Option.isSome]
theorem removeRetired_mem (k : Nat) (l : List RetiredLdt) (x : RetiredLdt) (h : x ∈ removeRetired k l) : x ∈ l := by
  induction l <;> first | grind [removeRetired] | grind (splits := 20) [removeRetired, Option.isSome]
theorem NoDupEpoch_removeRetired (k : Nat) (l : List RetiredLdt) (h : NoDupEpoch l) : NoDupEpoch (removeRetired k l) := by
  induction l <;> first | grind [removeRetired, NoDupEpoch, removeRetired_mem] | grind (splits := 20) [removeRetired, NoDupEpoch, removeRetired_mem, Option.isSome]
theorem removeRetired_ne (k : Nat) (l : List RetiredLdt) (x : RetiredLdt) (hn : NoDupEpoch l) (h : x ∈ removeRetired k l) : x.epochId ≠ k := by
  induction l <;> first | grind [removeRetired, NoDupEpoch, removeRetired_mem] | grind (splits := 20) [removeRetired, NoDupEpoch, removeRetired_mem, Option.isSome]
theorem NoDupDescIdx_append (l : List LdtDesc) (a : LdtDesc) (h : NoDupDescIdx l) (h2 : ∀ x ∈ l, x.entryIdx ≠ a.entryIdx) : NoDupDescIdx (l ++ [a]) := by
  induction l <;> first | grind [NoDupDescIdx] | grind (splits := 20) [NoDupDescIdx, Option.isSome]
theorem NoDupEpoch_append (l : List RetiredLdt) (a : RetiredLdt) (h : NoDupEpoch l) (h2 : ∀ x ∈ l, x.epochId ≠ a.epochId) : NoDupEpoch (l ++ [a]) := by
  induction l <;> first | grind [NoDupEpoch] | grind (splits := 20) [NoDupEpoch, Option.isSome]
theorem NoDupDescIdx_cat_entryIdx (l m : List LdtDesc) : NoDupDescIdx (l ++ m) ↔ NoDupDescIdx l ∧ NoDupDescIdx m ∧ ∀ x ∈ l, ∀ y ∈ m, x.entryIdx ≠ y.entryIdx := by
  induction l <;> first | grind [NoDupDescIdx] | grind (splits := 20) [NoDupDescIdx, Option.isSome]
theorem NoDupEpoch_cat_epochId (l m : List RetiredLdt) : NoDupEpoch (l ++ m) ↔ NoDupEpoch l ∧ NoDupEpoch m ∧ ∀ x ∈ l, ∀ y ∈ m, x.epochId ≠ y.epochId := by
  induction l <;> first | grind [NoDupEpoch] | grind (splits := 20) [NoDupEpoch, Option.isSome]
theorem findDesc_gs (idx : Nat) (l : List LdtDesc) (x : LdtDesc) (h : findDesc idx l = some x) : x ∈ l ∧ (x.entryIdx == idx) := by
  induction l <;> first | grind [findDesc] | grind (splits := 20) [findDesc, Option.isSome]
theorem findDesc_gn (idx : Nat) (l : List LdtDesc) (h : findDesc idx l = none) : ∀ x ∈ l, ¬(x.entryIdx == idx) := by
  induction l <;> first | grind [findDesc] | grind (splits := 20) [findDesc, Option.isSome]
theorem removeDesc_gm (idx : Nat) (l : List LdtDesc) (x : LdtDesc) (h : x ∈ removeDesc idx l) : x ∈ l := by
  induction l <;> first | grind [removeDesc] | grind (splits := 20) [removeDesc, Option.isSome]
theorem removeDesc_gk (idx : Nat) (l : List LdtDesc) (x : LdtDesc) (h : x ∈ l) (hc : ¬(x.entryIdx == idx)) : x ∈ removeDesc idx l := by
  induction l <;> first | grind [removeDesc] | grind (splits := 20) [removeDesc, Option.isSome]
theorem removeDesc_findDesc_gl (idx : Nat) (l : List LdtDesc) (h : (findDesc idx l).isSome = true) : (removeDesc idx l).length + 1 = l.length := by
  induction l <;> first | grind [removeDesc, findDesc, Option.isSome] | grind (splits := 20) [removeDesc, findDesc, Option.isSome, Option.isSome]
theorem findRetired_gs (eid : Nat) (l : List RetiredLdt) (x : RetiredLdt) (h : findRetired eid l = some x) : x ∈ l ∧ (x.epochId == eid) := by
  induction l <;> first | grind [findRetired] | grind (splits := 20) [findRetired, Option.isSome]
theorem findRetired_gn (eid : Nat) (l : List RetiredLdt) (h : findRetired eid l = none) : ∀ x ∈ l, ¬(x.epochId == eid) := by
  induction l <;> first | grind [findRetired] | grind (splits := 20) [findRetired, Option.isSome]
theorem removeRetired_gm (eid : Nat) (l : List RetiredLdt) (x : RetiredLdt) (h : x ∈ removeRetired eid l) : x ∈ l := by
  induction l <;> first | grind [removeRetired] | grind (splits := 20) [removeRetired, Option.isSome]
theorem removeRetired_gk (eid : Nat) (l : List RetiredLdt) (x : RetiredLdt) (h : x ∈ l) (hc : ¬(x.epochId == eid)) : x ∈ removeRetired eid l := by
  induction l <;> first | grind [removeRetired] | grind (splits := 20) [removeRetired, Option.isSome]
theorem removeRetired_findRetired_gl (eid : Nat) (l : List RetiredLdt) (h : (findRetired eid l).isSome = true) : (removeRetired eid l).length + 1 = l.length := by
  induction l <;> first | grind [removeRetired, findRetired, Option.isSome] | grind (splits := 20) [removeRetired, findRetired, Option.isSome, Option.isSome]
theorem removeDesc_idn (k : Nat) (l : List LdtDesc) (h : ∀ e ∈ l, e.entryIdx ≠ k) : removeDesc k l = l := by
  induction l <;> first | grind [removeDesc] | grind (splits := 20) [removeDesc, Option.isSome]
theorem removeDesc_findDesc_l (k : Nat) (l : List LdtDesc) (e : LdtDesc) (h : NoDupDescIdx l) (h2 : findDesc k l = some e) : (removeDesc k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupDescIdx, removeDesc, findDesc, removeDesc_idn] | grind (splits := 20) [NoDupDescIdx, removeDesc, findDesc, removeDesc_idn, Option.isSome]
theorem removeRetired_idn (k : Nat) (l : List RetiredLdt) (h : ∀ e ∈ l, e.epochId ≠ k) : removeRetired k l = l := by
  induction l <;> first | grind [removeRetired] | grind (splits := 20) [removeRetired, Option.isSome]
theorem removeRetired_findRetired_l (k : Nat) (l : List RetiredLdt) (e : RetiredLdt) (h : NoDupEpoch l) (h2 : findRetired k l = some e) : (removeRetired k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupEpoch, removeRetired, findRetired, removeRetired_idn] | grind (splits := 20) [NoDupEpoch, removeRetired, findRetired, removeRetired_idn, Option.isSome]
theorem NoDupDescIdx_n_hh (l : List LdtDesc) : (NoDupDescIdx l) ↔ (l.map (·.entryIdx)).Nodup := by
  induction l with
  | nil => simp [NoDupDescIdx]
  | cons a0 t ih => simp only [NoDupDescIdx, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupEpoch_n_hh (l : List RetiredLdt) : (NoDupEpoch l) ↔ (l.map (·.epochId)).Nodup := by
  induction l with
  | nil => simp [NoDupEpoch]
  | cons a0 t ih => simp only [NoDupEpoch, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupDescIdx_ap_id (a : LdtDesc) (l : List LdtDesc) (h : NoDupDescIdx l) (h2 : ∀ x ∈ l, x.entryIdx ≠ a.entryIdx) : NoDupDescIdx (l ++ [a]) := by
  rw [NoDupDescIdx_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem upsertDesc_entryIdx_up_hh (idx baseAddr limit : Nat) (l : List LdtDesc) (x : Nat) (h : x ∈ (upsertDesc idx baseAddr limit l).map (·.entryIdx)) : x = idx ∨ x ∈ l.map (·.entryIdx) := by
  induction l with
  | nil => simpa [upsertDesc] using h
  | cons a0 t ih => simp only [upsertDesc] at h; (repeat' split at h) <;> simp only [List.map_cons, List.mem_cons] at h ⊢ <;> first | grind | (simp_all; done)
theorem upsertDesc_entryIdx_un_hh (idx baseAddr limit : Nat) (l : List LdtDesc) (h : (l.map (·.entryIdx)).Nodup) : ((upsertDesc idx baseAddr limit l).map (·.entryIdx)).Nodup := by
  induction l with
  | nil => simp [upsertDesc]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at h; have i := ih h.2
    have u := upsertDesc_entryIdx_up_hh idx baseAddr limit t
    simp only [upsertDesc]; (repeat' split) <;> simp only [List.map_cons, List.nodup_cons] <;> grind
theorem NoDupDescIdx_upsertDesc_id (idx baseAddr limit : Nat) (l : List LdtDesc) (h : NoDupDescIdx l) : NoDupDescIdx (upsertDesc idx baseAddr limit l) := by
  rw [NoDupDescIdx_n_hh] at h ⊢; exact upsertDesc_entryIdx_un_hh idx baseAddr limit l h
theorem removeDesc_entryIdx_s_hh (idx : Nat) (l : List LdtDesc) : ((removeDesc idx l).map (·.entryIdx)).Sublist (l.map (·.entryIdx)) := by
  induction l with
  | nil => simp [removeDesc]
  | cons a0 t ih =>
    simp only [removeDesc, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupDescIdx_removeDesc_id (idx : Nat) (l : List LdtDesc) (h : NoDupDescIdx l) : NoDupDescIdx (removeDesc idx l) := by
  rw [NoDupDescIdx_n_hh] at h ⊢; exact h.sublist (removeDesc_entryIdx_s_hh idx l)
theorem NoDupEpoch_ap_id (a : RetiredLdt) (l : List RetiredLdt) (h : NoDupEpoch l) (h2 : ∀ x ∈ l, x.epochId ≠ a.epochId) : NoDupEpoch (l ++ [a]) := by
  rw [NoDupEpoch_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeRetired_epochId_s_hh (eid : Nat) (l : List RetiredLdt) : ((removeRetired eid l).map (·.epochId)).Sublist (l.map (·.epochId)) := by
  induction l with
  | nil => simp [removeRetired]
  | cons a0 t ih =>
    simp only [removeRetired, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupEpoch_removeRetired_id (eid : Nat) (l : List RetiredLdt) (h : NoDupEpoch l) : NoDupEpoch (removeRetired eid l) := by
  rw [NoDupEpoch_n_hh] at h ⊢; exact h.sublist (removeRetired_epochId_s_hh eid l)
--w152
theorem dm (k : Nat) (l : List LdtDesc) : ∀ x ∈ removeDesc k l, x ∈ l := by
  induction l with
  | nil => simp [removeDesc]
  | cons a t ih => intro x hx; simp only [removeDesc] at hx; split at hx
                   · exact List.mem_cons_of_mem _ hx
                   · rcases List.mem_cons.1 hx with g | g
                     · rw [g]; exact List.mem_cons_self
                     · exact List.mem_cons_of_mem _ (ih x g)
theorem dn (k : Nat) (l : List LdtDesc) (h : NoDupDescIdx l) : NoDupDescIdx (removeDesc k l) := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [removeDesc]; split
                   · exact h.2
                   · exact ⟨fun x hx => h.1 x (dm k t x hx), ih h.2⟩
theorem dl (k : Nat) (l : List LdtDesc) (e : LdtDesc) (h : findDesc k l = some e) : (removeDesc k l).length + 1 = l.length := by
  induction l with
  | nil => simp [findDesc] at h
  | cons a t ih => simp only [findDesc] at h; simp only [removeDesc]; split at h
                   · rename_i c; rw [if_pos c]; rfl
                   · rename_i c; rw [if_neg c]; simp only [List.length_cons]; rw [ih h]
theorem rm (k : Nat) (l : List RetiredLdt) : ∀ x ∈ removeRetired k l, x ∈ l := by
  induction l with
  | nil => simp [removeRetired]
  | cons a t ih => intro x hx; simp only [removeRetired] at hx; split at hx
                   · exact List.mem_cons_of_mem _ hx
                   · rcases List.mem_cons.1 hx with g | g
                     · rw [g]; exact List.mem_cons_self
                     · exact List.mem_cons_of_mem _ (ih x g)
theorem rn (k : Nat) (l : List RetiredLdt) (h : NoDupEpoch l) : NoDupEpoch (removeRetired k l) := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [removeRetired]; split
                   · exact h.2
                   · exact ⟨fun x hx => h.1 x (rm k t x hx), ih h.2⟩
theorem rl (k : Nat) (l : List RetiredLdt) (e : RetiredLdt) (h : findRetired k l = some e) : (removeRetired k l).length + 1 = l.length := by
  induction l with
  | nil => simp [findRetired] at h
  | cons a t ih => simp only [findRetired] at h; simp only [removeRetired]; split at h
                   · rename_i c; rw [if_pos c]; rfl
                   · rename_i c; rw [if_neg c]; simp only [List.length_cons]; rw [ih h]
theorem uz (i b m : Nat) (l : List LdtDesc) : (∀ x ∈ upsertDesc i b m l, x.entryIdx = i ∨ ∃ y ∈ l, y.entryIdx = x.entryIdx) ∧ (NoDupDescIdx l → NoDupDescIdx (upsertDesc i b m l)) := by
  induction l with
  | nil => simp [upsertDesc, NoDupDescIdx]
  | cons a t ih => simp only [upsertDesc]; split
                   · refine ⟨fun x hx => ?_, fun h => ⟨h.1, h.2⟩⟩
                     rcases List.mem_cons.1 hx with g | g
                     · exact Or.inr ⟨a, by simp, by rw [g]⟩
                     · exact Or.inr ⟨x, by simp [g], rfl⟩
                   · rename_i c; simp at c; refine ⟨fun x hx => ?_, fun h => ⟨fun x hx => ?_, ih.2 h.2⟩⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact Or.inr ⟨a, by simp, by rw [g]⟩
                       · rcases ih.1 x g with q | ⟨y, y1, y2⟩
                         · exact Or.inl q
                         · exact Or.inr ⟨y, by simp [y1], y2⟩
                     · rcases ih.1 x hx with q | ⟨y, y1, y2⟩
                       · rw [q]; exact c
                       · rw [← y2]; exact h.1 y y1
theorem step_ok (s : LdtState) (op : LdtOp) (h : ValidLdt s) : ValidLdt (stepLdt s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have nq : NoDupEpoch ({ epochId := s.activeEpoch, entriesSize := s.activeEntries } :: s.retiredQueue) := ⟨fun x hx e => by have := h7 x hx; simp only at e; omega, h6⟩
  have lq : ∀ r ∈ ({ epochId := s.activeEpoch, entriesSize := s.activeEntries } : RetiredLdt) :: s.retiredQueue, r.epochId < s.activeEpoch + 1 := by
    intro r hr; rcases List.mem_cons.1 hr with g | g
    · rw [g]; exact Nat.lt_succ_self _
    · have := h7 r g; omega
  cases op with
  | writeDesc i b m =>
    have U : ∀ d ∈ upsertDesc i b m s.descs, d.entryIdx < max s.activeEntries (i+1) := by
      intro d hd; rcases (uz i b m s.descs).1 d hd with g | ⟨y, y1, y2⟩
      · omega
      · have := h4 y y1; omega
    simp only [stepLdt]; split
    · split
      · rename_i c1 c; exact ⟨h1, by simp only; omega, (uz _ _ _ _).2 h3, U, by simp [c], nq, lq, by simp [c] at h8 ⊢; omega⟩
      · rename_i c1 c; exact ⟨h1, by simp only; omega, (uz _ _ _ _).2 h3, U, by simp, h6, fun r hr => by have := h7 r hr; simp only; omega, by simp [c] at h8 ⊢; omega⟩
    · exact h0
  | clearDesc i =>
    simp only [stepLdt]; split
    · rename_i c; simp only [Bool.and_eq_true] at c
      exact ⟨h1, h2, dn _ _ h3, fun d hd => h4 d (dm _ _ d hd), by simp [c.1], nq, lq, by simp [c.1] at h8 ⊢; omega⟩
    · exact h0
  | flushIpi e =>
    simp only [stepLdt]; split
    · rename_i c; have := rl _ _ _ c
      exact ⟨h1, h2, h3, h4, h5, rn _ _ h6, fun r hr => h7 r (rm _ _ r hr), by simp only; omega⟩
    · exact h0
  | destroyLdt =>
    simp only [stepLdt]; split
    · rename_i c; exact ⟨h1, Nat.zero_le _, trivial, by simp, by simp, nq, lq, by simp [c] at h8 ⊢; omega⟩
    · exact h0
--nohint dm
--nohint dn
--nohint dl
--nohint rm
--nohint rn
--nohint rl
--nohint uz
--nohint step_ok


theorem run_ok (ops : List LdtOp) : ∀ s, ValidLdt s → ValidLdt (runLdt s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxE : Nat) : ValidLdt (initLdt maxE) := by
  first | (simp [ValidLdt, initLdt, findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]; done) | grind [ValidLdt, initLdt, findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id] | (simp [ValidLdt, initLdt, findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]; omega)
theorem reach_ok (maxE : Nat) (ops : List LdtOp) : ValidLdt (runLdt (initLdt maxE) ops) := run_ok ops _ (init_ok maxE)
grind_pattern reach_ok => runLdt (initLdt maxE) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLdt, initLdt, findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]; done) | grind [ValidLdt, initLdt, findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id] | (simp [ValidLdt, initLdt, findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | rfl | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | rfl | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | rfl | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | rfl | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | rfl | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | rfl | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLdt]) <;> (repeat' split) <;> first | rfl | grind [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]))
  · grind [ValidLdt, stepLdt, findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]
  · grind [ValidLdt, stepLdt, findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]
  · grind [ValidLdt, stepLdt, findDesc, upsertDesc, removeDesc, findRetired, removeRetired, NoDupDescIdx, NoDupEpoch, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]
  · (simp_all [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, initLdt, stepLdt, runLdt, NoDupDescIdx, NoDupEpoch, ValidLdt, ldtWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]; done)
  · (simp_all [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, initLdt, stepLdt, runLdt, NoDupDescIdx, NoDupEpoch, ValidLdt, ldtWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]; done)
  · (simp_all [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, initLdt, stepLdt, runLdt, NoDupDescIdx, NoDupEpoch, ValidLdt, ldtWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]; done)
  · (simp_all [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, initLdt, stepLdt, runLdt, NoDupDescIdx, NoDupEpoch, ValidLdt, ldtWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]; done)
  · (simp_all [findDesc, upsertDesc, removeDesc, findRetired, removeRetired, initLdt, stepLdt, runLdt, NoDupDescIdx, NoDupEpoch, ValidLdt, ldtWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, findDesc_uniq, removeDesc_len, findRetired_mem, findRetired_none, findRetired_isNone, findRetired_uniq, removeRetired_len, removeDesc_mem, NoDupDescIdx_removeDesc, removeDesc_ne, removeRetired_mem, NoDupEpoch_removeRetired, removeRetired_ne, NoDupDescIdx_append, NoDupEpoch_append, NoDupDescIdx_cat_entryIdx, NoDupEpoch_cat_epochId, findDesc_gs, findDesc_gn, removeDesc_gm, removeDesc_gk, removeDesc_findDesc_gl, findRetired_gs, findRetired_gn, removeRetired_gm, removeRetired_gk, removeRetired_findRetired_gl, removeDesc_idn, removeDesc_findDesc_l, removeRetired_idn, removeRetired_findRetired_l, NoDupDescIdx_ap_id, NoDupDescIdx_upsertDesc_id, NoDupDescIdx_removeDesc_id, NoDupEpoch_ap_id, NoDupEpoch_removeRetired_id]; done)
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
