/-
  AutoPrize (autoprize.org), problem linux-arch-x86-tlb-pcid-lazy-gen-fsm
  Accepted 2026-12-31, proof id 59952, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findMm_mem (k : Nat) (l : List MmCtx) (e : MmCtx) (h : findMm k l = some e) : e ∈ l ∧ e.ctxId = k := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_none (k : Nat) (l : List MmCtx) (h : findMm k l = none) : ∀ e ∈ l, e.ctxId ≠ k := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_isNone (k : Nat) (l : List MmCtx) (h : (findMm k l).isSome = false) : findMm k l = none := by
  induction l <;> first | grind [findMm, Option.isSome] | grind (splits := 20) [findMm, Option.isSome, Option.isSome]
theorem updateMm_mem (k : Nat) (fn : MmCtx → MmCtx) (l : List MmCtx) (x : MmCtx) (h : x ∈ updateMm k fn l) : x ∈ l ∨ ∃ e, findMm k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findMm, updateMm] | grind (splits := 20) [findMm, updateMm, Option.isSome]
theorem updateMm_same (k : Nat) (fn : MmCtx → MmCtx) (l : List MmCtx) (hf : ∀ e, (fn e).ctxId = e.ctxId) : findMm k (updateMm k fn l) = (findMm k l).map fn := by
  induction l <;> first | grind [findMm, updateMm] | grind (splits := 20) [findMm, updateMm, Option.isSome]
theorem updateMm_other (k j : Nat) (fn : MmCtx → MmCtx) (l : List MmCtx) (hf : ∀ e, (fn e).ctxId = e.ctxId) (h : j ≠ k) : findMm j (updateMm k fn l) = findMm j l := by
  induction l <;> first | grind [findMm, updateMm] | grind (splits := 20) [findMm, updateMm, Option.isSome]
theorem findSlotByCtx_mem (k : Nat) (l : List AsidSlot) (e : AsidSlot) (h : findSlotByCtx k l = some e) : e ∈ l ∧ e.ctxId = k := by
  induction l <;> first | grind [findSlotByCtx] | grind (splits := 20) [findSlotByCtx, Option.isSome]
theorem findSlotByCtx_none (k : Nat) (l : List AsidSlot) (h : findSlotByCtx k l = none) : ∀ e ∈ l, e.ctxId ≠ k := by
  induction l <;> first | grind [findSlotByCtx] | grind (splits := 20) [findSlotByCtx, Option.isSome]
theorem findSlotByCtx_isNone (k : Nat) (l : List AsidSlot) (h : (findSlotByCtx k l).isSome = false) : findSlotByCtx k l = none := by
  induction l <;> first | grind [findSlotByCtx, Option.isSome] | grind (splits := 20) [findSlotByCtx, Option.isSome, Option.isSome]
theorem findSlotByAsid_mem (k : Nat) (l : List AsidSlot) (e : AsidSlot) (h : findSlotByAsid k l = some e) : e ∈ l ∧ e.asid = k := by
  induction l <;> first | grind [findSlotByAsid] | grind (splits := 20) [findSlotByAsid, Option.isSome]
theorem findSlotByAsid_none (k : Nat) (l : List AsidSlot) (h : findSlotByAsid k l = none) : ∀ e ∈ l, e.asid ≠ k := by
  induction l <;> first | grind [findSlotByAsid] | grind (splits := 20) [findSlotByAsid, Option.isSome]
theorem findSlotByAsid_isNone (k : Nat) (l : List AsidSlot) (h : (findSlotByAsid k l).isSome = false) : findSlotByAsid k l = none := by
  induction l <;> first | grind [findSlotByAsid, Option.isSome] | grind (splits := 20) [findSlotByAsid, Option.isSome, Option.isSome]
theorem updateSlotByAsid_mem (k : Nat) (fn : AsidSlot → AsidSlot) (l : List AsidSlot) (x : AsidSlot) (h : x ∈ updateSlotByAsid k fn l) : x ∈ l ∨ ∃ e, findSlotByAsid k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSlotByAsid, updateSlotByAsid] | grind (splits := 20) [findSlotByAsid, updateSlotByAsid, Option.isSome]
theorem updateSlotByAsid_same (k : Nat) (fn : AsidSlot → AsidSlot) (l : List AsidSlot) (hf : ∀ e, (fn e).asid = e.asid) : findSlotByAsid k (updateSlotByAsid k fn l) = (findSlotByAsid k l).map fn := by
  induction l <;> first | grind [findSlotByAsid, updateSlotByAsid] | grind (splits := 20) [findSlotByAsid, updateSlotByAsid, Option.isSome]
theorem updateSlotByAsid_other (k j : Nat) (fn : AsidSlot → AsidSlot) (l : List AsidSlot) (hf : ∀ e, (fn e).asid = e.asid) (h : j ≠ k) : findSlotByAsid j (updateSlotByAsid k fn l) = findSlotByAsid j l := by
  induction l <;> first | grind [findSlotByAsid, updateSlotByAsid] | grind (splits := 20) [findSlotByAsid, updateSlotByAsid, Option.isSome]
theorem updateMm_length (k : Nat) (fn : MmCtx → MmCtx) (l : List MmCtx) : (updateMm k fn l).length = l.length := by
  induction l <;> first | grind [updateMm] | grind (splits := 20) [updateMm, Option.isSome]
theorem updateSlotByAsid_length (k : Nat) (fn : AsidSlot → AsidSlot) (l : List AsidSlot) : (updateSlotByAsid k fn l).length = l.length := by
  induction l <;> first | grind [updateSlotByAsid] | grind (splits := 20) [updateSlotByAsid, Option.isSome]
theorem findMm_gs (cid : Nat) (l : List MmCtx) (x : MmCtx) (h : findMm cid l = some x) : x ∈ l ∧ (x.ctxId == cid) := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_gn (cid : Nat) (l : List MmCtx) (h : findMm cid l = none) : ∀ x ∈ l, ¬(x.ctxId == cid) := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findSlotByCtx_gs (cid : Nat) (l : List AsidSlot) (x : AsidSlot) (h : findSlotByCtx cid l = some x) : x ∈ l ∧ (x.ctxId == cid) := by
  induction l <;> first | grind [findSlotByCtx] | grind (splits := 20) [findSlotByCtx, Option.isSome]
theorem findSlotByCtx_gn (cid : Nat) (l : List AsidSlot) (h : findSlotByCtx cid l = none) : ∀ x ∈ l, ¬(x.ctxId == cid) := by
  induction l <;> first | grind [findSlotByCtx] | grind (splits := 20) [findSlotByCtx, Option.isSome]
theorem findSlotByAsid_gs (a : Nat) (l : List AsidSlot) (x : AsidSlot) (h : findSlotByAsid a l = some x) : x ∈ l ∧ (x.asid == a) := by
  induction l <;> first | grind [findSlotByAsid] | grind (splits := 20) [findSlotByAsid, Option.isSome]
theorem findSlotByAsid_gn (a : Nat) (l : List AsidSlot) (h : findSlotByAsid a l = none) : ∀ x ∈ l, ¬(x.asid == a) := by
  induction l <;> first | grind [findSlotByAsid] | grind (splits := 20) [findSlotByAsid, Option.isSome]
theorem noDupMms_n_hh (l : List MmCtx) : (noDupMms l) ↔ (l.map (·.ctxId)).Nodup := by
  induction l with
  | nil => simp [noDupMms]
  | cons a0 t ih => simp only [noDupMms, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupMms_ap_id (a : MmCtx) (l : List MmCtx) (h : noDupMms l) (h2 : ∀ x ∈ l, x.ctxId ≠ a.ctxId) : noDupMms (l ++ [a]) := by
  rw [noDupMms_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateMm_ctxId_s_hh (cid : Nat) (f : MmCtx → MmCtx) (l : List MmCtx) (hf_f : ∀ x, (f x).ctxId = x.ctxId) : ((updateMm cid f l).map (·.ctxId)).Sublist (l.map (·.ctxId)) := by
  induction l with
  | nil => simp [updateMm]
  | cons a0 t ih =>
    simp only [updateMm, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupMms_updateMm_id (cid : Nat) (f : MmCtx → MmCtx) (l : List MmCtx) (hf_f : ∀ x, (f x).ctxId = x.ctxId) (h : noDupMms l) : noDupMms (updateMm cid f l) := by
  rw [noDupMms_n_hh] at h ⊢; exact h.sublist (updateMm_ctxId_s_hh cid f l hf_f)
theorem updateSlotByAsid_ctxId_s_hh (a : Nat) (f : AsidSlot → AsidSlot) (l : List AsidSlot) (hf_f : ∀ x, (f x).ctxId = x.ctxId) : ((updateSlotByAsid a f l).map (·.ctxId)).Sublist (l.map (·.ctxId)) := by
  induction l with
  | nil => simp [updateSlotByAsid]
  | cons a0 t ih =>
    simp only [updateSlotByAsid, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
--w144
theorem fm (k : Nat) (l : List MmCtx) : (findMm k l = none → ∀ x ∈ l, x.ctxId ≠ k) ∧ ∀ m, findMm k l = some m → m ∈ l ∧ m.ctxId = k := by
  induction l with
  | nil => simp [findMm]
  | cons a t ih => simp only [findMm]; split
                   · rename_i c; simp at c; exact ⟨by simp, fun m e => by cases e; exact ⟨by simp, c⟩⟩
                   · rename_i c; simp at c; exact ⟨fun h x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact c) (ih.1 h x), fun m e => ⟨by simp [(ih.2 m e).1], (ih.2 m e).2⟩⟩
theorem um (k : Nat) (f : MmCtx → MmCtx) (hf : ∀ x, (f x).ctxId = x.ctxId) (l : List MmCtx) (t : MmCtx) (h : findMm k l = some t) : (∀ x ∈ updateMm k f l, x ∈ l ∨ x = f t) ∧ (noDupMms l → noDupMms (updateMm k f l)) ∧ ∀ j, findMm j (updateMm k f l) = if j = k then some (f t) else findMm j l := by
  induction l with
  | nil => simp [findMm] at h
  | cons a r ih => simp only [findMm] at h; simp only [updateMm]; split at h
                   · rename_i c; rw [if_pos c]; cases h; simp at c; refine ⟨fun x hx => by rcases List.mem_cons.1 hx with g | g <;> simp [g], fun hn => ⟨fun x hx => by rw [hf]; exact hn.1 x hx, hn.2⟩, fun j => ?_⟩
                     simp only [findMm, hf, c]; by_cases z : j = k
                     · simp [z]
                     · simp [z, Ne.symm z]
                   · rename_i c; rw [if_neg c]; simp at c; obtain ⟨a1, a2, a3⟩ := ih h; have w := (fm _ _).2 _ h; refine ⟨fun x hx => ?_, fun hn => ⟨fun x hx => ?_, a2 hn.2⟩, fun j => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · rcases a1 x g with q | q <;> simp [q]
                     · rcases a1 x hx with q | q
                       · exact hn.1 x q
                       · rw [q, hf]; exact hn.1 t w.1
                     · simp only [findMm, a3]; by_cases z : j = k
                       · simp [z, c]
                       · simp [z]
theorem fa (k : Nat) (l : List AsidSlot) (m : AsidSlot) (h : findSlotByAsid k l = some m) : m ∈ l ∧ m.asid = k := by
  induction l with
  | nil => simp [findSlotByAsid] at h
  | cons a t ih => simp only [findSlotByAsid] at h; split at h
                   · rename_i c; simp at c; cases h; exact ⟨by simp, c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem fc (k : Nat) (l : List AsidSlot) : (findSlotByCtx k l = none → ∀ x ∈ l, x.ctxId ≠ k) ∧ ∀ m, findSlotByCtx k l = some m → m ∈ l ∧ m.ctxId = k := by
  induction l with
  | nil => simp [findSlotByCtx]
  | cons a t ih => simp only [findSlotByCtx]; split
                   · rename_i c; simp at c; exact ⟨by simp, fun m e => by cases e; exact ⟨by simp, c⟩⟩
                   · rename_i c; simp at c; exact ⟨fun h x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact c) (ih.1 h x), fun m e => ⟨by simp [(ih.2 m e).1], (ih.2 m e).2⟩⟩
theorem pg : ∀ n (l : List Nat), (∀ a, a < n → a ∈ l) → l.length = n → l.Nodup ∧ ∀ x ∈ l, x < n := by
  intro n; induction n with
  | zero => intro l _ h; have := List.eq_nil_of_length_eq_zero h; subst this; simp
  | succ n ih => intro l h1 h2; have p := List.perm_cons_erase (h1 n (by omega)); have L := p.length_eq; simp only [List.length_cons] at L
                 have q := ih (l.erase n) (fun a ha => (List.mem_erase_of_ne (by omega)).2 (h1 a (by omega))) (by omega)
                 refine ⟨p.nodup_iff.2 (List.nodup_cons.2 ⟨fun g => Nat.lt_irrefl _ (q.2 n g), q.1⟩), fun x hx => ?_⟩
                 rcases List.mem_cons.1 (p.subset hx) with g | g
                 · omega
                 · have := q.2 x g; omega
theorem uq (l : List AsidSlot) (hn : (l.map (fun x => x.asid)).Nodup) (x : AsidSlot) (hx : x ∈ l) : findSlotByAsid x.asid l = some x := by
  induction l with
  | nil => simp at hx
  | cons a t ih => rw [List.map_cons, List.nodup_cons] at hn; simp only [findSlotByAsid]; rcases List.mem_cons.1 hx with g | g
                   · subst g; simp
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact hn.1 (by rw [e]; exact List.mem_map.2 ⟨x, g, rfl⟩))]; exact ih hn.2 g
theorem up (k : Nat) (f : AsidSlot → AsidSlot) (hf : ∀ x, (f x).asid = x.asid) (l : List AsidSlot) (t : AsidSlot) (h : findSlotByAsid k l = some t) : (updateSlotByAsid k f l).length = l.length ∧ (∀ x ∈ updateSlotByAsid k f l, x ∈ l ∨ x = f t) ∧ (∀ j, findSlotByAsid j (updateSlotByAsid k f l) = if j = k then some (f t) else findSlotByAsid j l) ∧ (noDupSlotCtx l → ((f t).ctxId = t.ctxId ∨ ∀ x ∈ l, x.ctxId ≠ (f t).ctxId) → noDupSlotCtx (updateSlotByAsid k f l)) := by
  induction l with
  | nil => simp [findSlotByAsid] at h
  | cons a r ih => simp only [findSlotByAsid] at h; simp only [updateSlotByAsid]; split at h
                   · rename_i c; rw [if_pos c]; cases h; simp at c; refine ⟨rfl, fun x hx => by rcases List.mem_cons.1 hx with g | g <;> simp [g], fun j => ?_, fun hn e => ⟨fun g x hx => ?_, hn.2⟩⟩
                     · simp only [findSlotByAsid, hf, c]; by_cases z : j = k
                       · simp [z]
                       · simp [z, Ne.symm z]
                     · rcases e with e | e
                       · rw [e] at g ⊢; exact hn.1 g x hx
                       · exact e x (by simp [hx])
                   · rename_i c; rw [if_neg c]; simp at c; obtain ⟨a1, a2, a3, a4⟩ := ih h; have w := fa _ _ _ h; refine ⟨by simp [a1], fun x hx => ?_, fun j => ?_, fun hn e => ⟨fun g x hx => ?_, a4 hn.2 (e.imp id (fun e x hx => e x (by simp [hx])))⟩⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · rcases a2 x g with q | q <;> simp [q]
                     · simp only [findSlotByAsid, a3]; by_cases z : j = k
                       · simp [z, c]
                       · simp [z]
                     · rcases a2 x hx with q | q
                       · exact hn.1 g x q
                       · rw [q]; rcases e with e | e
                         · rw [e]; exact hn.1 g t w.1
                         · exact Ne.symm (e a (by simp))
def C (l : List AsidSlot) (ms : List MmCtx) : Prop := l.length = dynAsids ∧ noDupSlotCtx l ∧ (∀ a, a < dynAsids → ∃ sl, findSlotByAsid a l = some sl ∧ sl.asid = a ∧ sl.kernPcid = a + 1 ∧ sl.kernPcid < pcidMax) ∧ (∀ sl, sl ∈ l → sl.ctxId ≠ 0 → ∃ m, findMm sl.ctxId ms = some m ∧ sl.tlbGen ≤ m.tlbGen)
theorem cu (l : List AsidSlot) (ms : List MmCtx) (h : C l ms) (k : Nat) (hk : k < dynAsids) (f : AsidSlot → AsidSlot) (hf : ∀ x, (f x).asid = x.asid ∧ (f x).kernPcid = x.kernPcid) (t : AsidSlot) (ht : findSlotByAsid k l = some t) (he : (f t).ctxId = t.ctxId ∨ ∀ x ∈ l, x.ctxId ≠ (f t).ctxId) (m : MmCtx) (hm : findMm (f t).ctxId ms = some m) (hg : (f t).tlbGen ≤ m.tlbGen) : C (updateSlotByAsid k f l) ms ∧ findSlotByAsid k (updateSlotByAsid k f l) = some (f t) := by
  obtain ⟨b1, b2, b3, b4⟩ := h; obtain ⟨a1, a2, a3, a4⟩ := up k f (fun x => (hf x).1) l t ht
  refine ⟨⟨a1.trans b1, a4 b2 he, fun a ha => ?_, fun x hx h0 => ?_⟩, by rw [a3, if_pos rfl]⟩
  · obtain ⟨sl, c1, c2⟩ := b3 a ha; rw [a3]; split
    · rename_i z; subst z; rw [ht] at c1; cases c1; exact ⟨_, rfl, by rw [(hf t).1, (hf t).2]; exact c2⟩
    · exact ⟨sl, c1, c2⟩
  · rcases a2 x hx with g | g
    · exact b4 x g h0
    · rw [g]; exact ⟨m, hm, hg⟩
theorem sw (s : TlbState) (h : ValidTlb s) (x : AsidSlot) (hx : x ∈ s.ctxs) : x.asid < dynAsids ∧ findSlotByAsid x.asid s.ctxs = some x := by
  have p := pg dynAsids (s.ctxs.map (fun x => x.asid)) (fun a ha => by obtain ⟨y, y1, y2, _⟩ := h.2.2.2.2.2.2.1 a ha; exact List.mem_map.2 ⟨y, (fa _ _ _ y1).1, y2⟩) (by rw [List.length_map]; exact h.1)
  exact ⟨p.2 _ (List.mem_map.2 ⟨x, hx, rfl⟩), uq _ p.1 x hx⟩
theorem step_ok (s : TlbState) (op : TlbOp) (h : ValidTlb s) : ValidTlb (stepTlb s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; have hC : C s.ctxs s.mms := ⟨b1, b5, b7, b8⟩
  cases op with
  | createMm k => simp only [stepTlb]; split
                  · rename_i c; simp at c; have q := (fm _ _).1 c.2
                    have ff : ∀ j m, findMm j s.mms = some m → findMm j (⟨k, 1⟩ :: s.mms) = some m := fun j m e => by
                      have w := (fm _ _).2 _ e; simp only [findMm]; rw [if_neg (by simp only [beq_iff_eq]; intro z; exact q m w.1 (w.2.trans z.symm))]; exact e
                    refine ⟨b1, b2, b3, ⟨q, b4⟩, b5, fun m hm => ?_, b7, fun x hx h0 => ?_, fun h0 h1 => ?_⟩
                    · rcases List.mem_cons.1 hm with g | g
                      · rw [g]; exact ⟨c.1, Nat.le_refl _⟩
                      · exact b6 m g
                    · obtain ⟨m, m1, m2⟩ := b8 x hx h0; exact ⟨m, ff _ _ m1, m2⟩
                    · obtain ⟨m, x, m1, m2⟩ := b9 h0 h1; exact ⟨m, x, ff _ _ m1, m2⟩
                  · exact hh
  | enterLazyTlb => simp only [stepTlb]; split
                    · exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, fun _ g => by cases g⟩
                    · exact hh
  | leaveLazyTlb => simp only [stepTlb]; split
                    · exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, fun g => absurd rfl g⟩
                    · exact hh
  | bumpMmGen k => simp only [stepTlb]; split
                   · rename_i m e; have w := (fm _ _).2 _ e; obtain ⟨a1, a2, a3⟩ := um k (fun x => { x with tlbGen := m.tlbGen + 1 }) (fun _ => rfl) _ m e
                     have n6 : ∀ y, y ∈ updateMm k (fun x => { x with tlbGen := m.tlbGen + 1 }) s.mms → 0 < y.ctxId ∧ 1 ≤ y.tlbGen := fun y hy => by
                       rcases a1 y hy with g | g
                       · exact b6 y g
                       · rw [g]; exact ⟨(b6 m w.1).1, by dsimp only; omega⟩
                     have n8 : ∀ sl, sl ∈ s.ctxs → sl.ctxId ≠ 0 → ∃ m', findMm sl.ctxId (updateMm k (fun x => { x with tlbGen := m.tlbGen + 1 }) s.mms) = some m' ∧ sl.tlbGen ≤ m'.tlbGen := fun x hx h0 => by
                       obtain ⟨y, y1, y2⟩ := b8 x hx h0; rw [a3]; split
                       · rename_i z; rw [z, e] at y1; cases y1; exact ⟨_, rfl, by dsimp only; omega⟩
                       · exact ⟨y, y1, y2⟩
                     split
                     · rename_i c; simp at c; obtain ⟨y, x, y1, y2, y3, y4⟩ := b9 (by rw [c.1]; have := (b6 m w.1).1; omega) c.2
                       have q := cu s.ctxs _ ⟨b1, b5, b7, n8⟩ s.activeAsid b2 (fun sl => { sl with tlbGen := m.tlbGen + 1 }) (fun _ => ⟨rfl, rfl⟩) x y2 (Or.inl rfl) { m with tlbGen := m.tlbGen + 1 } (by dsimp only; rw [y3, c.1, a3, if_pos rfl]) (Nat.le_refl _)
                       exact ⟨q.1.1, b2, b3, a2 b4, q.1.2.1, n6, q.1.2.2.1, q.1.2.2.2, fun _ _ => ⟨_, _, by dsimp only; rw [c.1, a3, if_pos rfl], q.2, y3, rfl⟩⟩
                     · rename_i c; split
                       · rename_i d; simp at d; exact ⟨b1, b2, b3, a2 b4, b5, n6, b7, n8, fun _ g => absurd (g.symm.trans d.2) (by simp)⟩
                       · rename_i d; have z : s.loadedMm ≠ k := by intro z; cases v : s.isLazy <;> simp [z, v] at c d
                         refine ⟨b1, b2, b3, a2 b4, b5, n6, b7, n8, fun h0 h1 => ?_⟩; obtain ⟨y, x, y1, y2⟩ := b9 h0 h1; exact ⟨y, x, by dsimp only; rw [a3, if_neg z]; exact y1, y2⟩
                   · exact hh
  | switchMm k => simp only [stepTlb]; split
                  · rename_i m e; have w := (fm _ _).2 _ e; split
                    · rename_i x g; have v := (fc _ _).2 _ g; have u := sw s hh x v.1; split
                      · rename_i c; simp at c; exact ⟨b1, u.1, b3, b4, b5, b6, b7, b8, fun _ _ => ⟨m, x, e, u.2, v.2, c⟩⟩
                      · have q := cu _ _ hC x.asid u.1 (fun y => { y with tlbGen := m.tlbGen }) (fun _ => ⟨rfl, rfl⟩) x u.2 (Or.inl rfl) m (by dsimp only; rw [v.2]; exact e) (Nat.le_refl _)
                        exact ⟨q.1.1, u.1, b3, b4, q.1.2.1, b6, q.1.2.2.1, q.1.2.2.2, fun _ _ => ⟨m, _, e, q.2, v.2, rfl⟩⟩
                    · rename_i g; have v := (fc _ _).1 g; obtain ⟨t, t1, _⟩ := b7 _ b3
                      have q := cu _ _ hC s.nextEvict b3 (fun y => { y with ctxId := k, tlbGen := m.tlbGen }) (fun _ => ⟨rfl, rfl⟩) t t1 (Or.inr v) m e (Nat.le_refl _)
                      exact ⟨q.1.1, b3, Nat.mod_lt _ (by decide), b4, q.1.2.1, b6, q.1.2.2.1, q.1.2.2.2, fun _ _ => ⟨m, _, e, q.2, rfl, rfl⟩⟩
                  · exact hh

--nohint fm
--nohint um
--nohint fa
--nohint fc
--nohint pg
--nohint uq
--nohint up
--nohint cu
--nohint sw
--nohint step_ok
theorem foz (j k : Nat) (f : AsidSlot → AsidSlot) (hf : ∀ x, (f x).asid = x.asid) (l : List AsidSlot) (h : j ≠ k) : findSlotByAsid j (updateSlotByAsid k f l) = findSlotByAsid j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateSlotByAsid]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.asid == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findSlotByAsid, hf, if_neg z]
                   · simp only [findSlotByAsid, ih]
theorem fqz (k : Nat) (f : AsidSlot → AsidSlot) (hf : ∀ x, (f x).asid = x.asid) (l : List AsidSlot) (e : AsidSlot) (h : findSlotByAsid k l = some e) : findSlotByAsid k (updateSlotByAsid k f l) = some (f e) := by
  induction l with
  | nil => simp [findSlotByAsid] at h
  | cons a t ih => simp only [findSlotByAsid] at h; simp only [updateSlotByAsid]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findSlotByAsid, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findSlotByAsid, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem iz : ValidTlb initTlb := by
  refine ⟨rfl, by decide, by decide, trivial, by simp [initTlb, initSlots, noDupSlotCtx], by simp [initTlb], fun a ha => ?_, fun sl h hz => ?_, fun h => absurd rfl h⟩
  · have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by simp only [dynAsids] at ha; omega
    rcases this with g | g | g | g | g | g <;> subst g <;> exact ⟨_, rfl, rfl, rfl, by decide⟩
  · simp only [initTlb, initSlots, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with g | g | g | g | g | g <;> subst g <;> exact absurd rfl hz
--nohint iz


theorem run_ok (ops : List TlbOp) : ∀ s, ValidTlb s → ValidTlb (runTlb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List TlbOp) : ∀ s : TlbState, ValidTlb s → ValidTlb (runTlb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i ops
    exact rz ops _ iz
  · (simp_all [pcidMax, dynAsids, findMm, updateMm, findSlotByCtx, findSlotByAsid, updateSlotByAsid, noDupMms, noDupSlotCtx, initSlots, initTlb, stepTlb, runTlb, ValidTlb, tlbWitnessTrace, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, findSlotByCtx_mem, findSlotByCtx_none, findSlotByCtx_isNone, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateMm_length, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByCtx_gs, findSlotByCtx_gn, findSlotByAsid_gs, findSlotByAsid_gn, noDupMms_ap_id, noDupMms_updateMm_id]; done)
  · (simp_all [pcidMax, dynAsids, findMm, updateMm, findSlotByCtx, findSlotByAsid, updateSlotByAsid, noDupMms, noDupSlotCtx, initSlots, initTlb, stepTlb, runTlb, ValidTlb, tlbWitnessTrace, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, findSlotByCtx_mem, findSlotByCtx_none, findSlotByCtx_isNone, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateMm_length, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByCtx_gs, findSlotByCtx_gn, findSlotByAsid_gs, findSlotByAsid_gn, noDupMms_ap_id, noDupMms_updateMm_id]; done)
  · (simp_all [pcidMax, dynAsids, findMm, updateMm, findSlotByCtx, findSlotByAsid, updateSlotByAsid, noDupMms, noDupSlotCtx, initSlots, initTlb, stepTlb, runTlb, ValidTlb, tlbWitnessTrace, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, findSlotByCtx_mem, findSlotByCtx_none, findSlotByCtx_isNone, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateMm_length, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByCtx_gs, findSlotByCtx_gn, findSlotByAsid_gs, findSlotByAsid_gn, noDupMms_ap_id, noDupMms_updateMm_id]; done)
  · grind [ValidTlb, stepTlb, pcidMax, dynAsids, findMm, updateMm, findSlotByCtx, findSlotByAsid, updateSlotByAsid, noDupMms, noDupSlotCtx, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, findSlotByCtx_mem, findSlotByCtx_none, findSlotByCtx_isNone, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateMm_length, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByCtx_gs, findSlotByCtx_gn, findSlotByAsid_gs, findSlotByAsid_gn, noDupMms_ap_id, noDupMms_updateMm_id]
  · grind [ValidTlb, stepTlb, pcidMax, dynAsids, findMm, updateMm, findSlotByCtx, findSlotByAsid, updateSlotByAsid, noDupMms, noDupSlotCtx, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, findSlotByCtx_mem, findSlotByCtx_none, findSlotByCtx_isNone, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateMm_length, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByCtx_gs, findSlotByCtx_gn, findSlotByAsid_gs, findSlotByAsid_gn, noDupMms_ap_id, noDupMms_updateMm_id]
  · rename_i s k m sl h h1 h2 h3
    have q := (fc k s.ctxs).2 _ h2
    have w := (sw s h sl q.1).2
    simp only [stepTlb, h1, h2]; rw [if_neg (by simp only [beq_iff_eq]; omega)]
    exact ⟨_, fqz sl.asid (fun x => { x with tlbGen := m.tlbGen }) (fun _ => rfl) _ _ w, q.2, rfl⟩
  · (simp_all [pcidMax, dynAsids, findMm, updateMm, findSlotByCtx, findSlotByAsid, updateSlotByAsid, noDupMms, noDupSlotCtx, initSlots, initTlb, stepTlb, runTlb, ValidTlb, tlbWitnessTrace, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, findSlotByCtx_mem, findSlotByCtx_none, findSlotByCtx_isNone, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateMm_length, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByCtx_gs, findSlotByCtx_gn, findSlotByAsid_gs, findSlotByAsid_gn, noDupMms_ap_id, noDupMms_updateMm_id]; done)
  · (simp_all [pcidMax, dynAsids, findMm, updateMm, findSlotByCtx, findSlotByAsid, updateSlotByAsid, noDupMms, noDupSlotCtx, initSlots, initTlb, stepTlb, runTlb, ValidTlb, tlbWitnessTrace, findMm_mem, findMm_none, findMm_isNone, updateMm_mem, updateMm_same, updateMm_other, findSlotByCtx_mem, findSlotByCtx_none, findSlotByCtx_isNone, findSlotByAsid_mem, findSlotByAsid_none, findSlotByAsid_isNone, updateSlotByAsid_mem, updateSlotByAsid_same, updateSlotByAsid_other, updateMm_length, updateSlotByAsid_length, findMm_gs, findMm_gn, findSlotByCtx_gs, findSlotByCtx_gn, findSlotByAsid_gs, findSlotByAsid_gn, noDupMms_ap_id, noDupMms_updateMm_id]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
