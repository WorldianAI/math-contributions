/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-mmu-bbm-dsb-tlbi-fsm
  Accepted 2026-12-31, proof id 59941, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSlot_mem (k : Nat) (l : List PteSlot) (e : PteSlot) (h : findSlot k l = some e) : e ∈ l ∧ e.va = k := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_none (k : Nat) (l : List PteSlot) (h : findSlot k l = none) : ∀ e ∈ l, e.va ≠ k := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_isNone (k : Nat) (l : List PteSlot) (h : (findSlot k l).isSome = false) : findSlot k l = none := by
  induction l <;> first | grind [findSlot, Option.isSome] | grind (splits := 20) [findSlot, Option.isSome, Option.isSome]
theorem updateSlot_mem (k : Nat) (fn : PteSlot → PteSlot) (l : List PteSlot) (x : PteSlot) (h : x ∈ updateSlot k fn l) : x ∈ l ∨ ∃ e, findSlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSlot, updateSlot] | grind (splits := 20) [findSlot, updateSlot, Option.isSome]
theorem updateSlot_same (k : Nat) (fn : PteSlot → PteSlot) (l : List PteSlot) (hf : ∀ e, (fn e).va = e.va) : findSlot k (updateSlot k fn l) = (findSlot k l).map fn := by
  induction l <;> first | grind [findSlot, updateSlot] | grind (splits := 20) [findSlot, updateSlot, Option.isSome]
theorem updateSlot_other (k j : Nat) (fn : PteSlot → PteSlot) (l : List PteSlot) (hf : ∀ e, (fn e).va = e.va) (h : j ≠ k) : findSlot j (updateSlot k fn l) = findSlot j l := by
  induction l <;> first | grind [findSlot, updateSlot] | grind (splits := 20) [findSlot, updateSlot, Option.isSome]
theorem updateSlot_length (k : Nat) (fn : PteSlot → PteSlot) (l : List PteSlot) : (updateSlot k fn l).length = l.length := by
  induction l <;> first | grind [updateSlot] | grind (splits := 20) [updateSlot, Option.isSome]
theorem findSlot_gs (va : Nat) (l : List PteSlot) (x : PteSlot) (h : findSlot va l = some x) : x ∈ l ∧ (x.va == va) := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_gn (va : Nat) (l : List PteSlot) (h : findSlot va l = none) : ∀ x ∈ l, ¬(x.va == va) := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem noDupVa_n_hh (l : List PteSlot) : (noDupVa l) ↔ (l.map (·.va)).Nodup := by
  induction l with
  | nil => simp [noDupVa]
  | cons a0 t ih => simp only [noDupVa, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupVa_ap_id (a : PteSlot) (l : List PteSlot) (h : noDupVa l) (h2 : ∀ x ∈ l, x.va ≠ a.va) : noDupVa (l ++ [a]) := by
  rw [noDupVa_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateSlot_va_s_hh (va : Nat) (f : PteSlot → PteSlot) (l : List PteSlot) (hf_f : ∀ x, (f x).va = x.va) : ((updateSlot va f l).map (·.va)).Sublist (l.map (·.va)) := by
  induction l with
  | nil => simp [updateSlot]
  | cons a0 t ih =>
    simp only [updateSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupVa_updateSlot_id (va : Nat) (f : PteSlot → PteSlot) (l : List PteSlot) (hf_f : ∀ x, (f x).va = x.va) (h : noDupVa l) : noDupVa (updateSlot va f l) := by
  rw [noDupVa_n_hh] at h ⊢; exact h.sublist (updateSlot_va_s_hh va f l hf_f)
--w133
def P (p : PteSlot) : Prop := (p.valid = true → p.bbmPhase = .clean) ∧ ((p.bbmPhase = .broken ∨ p.bbmPhase = .storeSynced) → p.valid = false) ∧ ((p.bbmPhase = .tlbiIssued ∨ p.bbmPhase = .readyToMake) → p.valid = false ∧ p.tlbEntries = []) ∧ NoTlbConflict p
theorem ff (k : Nat) (l : List PteSlot) : (∀ t, findSlot k l = some t → t ∈ l ∧ t.va = k) ∧ (findSlot k l = none → ∀ x ∈ l, x.va ≠ k) := by
  induction l with
  | nil => simp [findSlot]
  | cons a r ih => simp only [findSlot]; split
                   · rename_i c; simp at c; exact ⟨fun t e => by cases e; exact ⟨by simp, c⟩, by simp⟩
                   · rename_i c; simp at c; exact ⟨fun t e => ⟨by simp [(ih.1 t e).1], (ih.1 t e).2⟩, fun e x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact c) (ih.2 e x)⟩
theorem uu (k : Nat) (f : PteSlot → PteSlot) (hf : ∀ x, (f x).va = x.va) (l : List PteSlot) (hn : noDupVa l) (t : PteSlot) (ht : t ∈ l) (hk : t.va = k) : (∀ x ∈ updateSlot k f l, x ∈ l ∨ x = f t) ∧ noDupVa (updateSlot k f l) := by
  induction l with
  | nil => simp at ht
  | cons a r ih => simp only [updateSlot]; split
                   · rename_i c; simp at c; have e : t = a := by rcases List.mem_cons.1 ht with g | g
                                                                 · exact g
                                                                 · exact absurd (hk.trans c.symm) (hn.1 t g)
                     subst e; refine ⟨fun x hx => ?_, fun x hx => by rw [hf]; exact hn.1 x hx, hn.2⟩
                     rcases List.mem_cons.1 hx with g | g <;> simp [g]
                   · rename_i c; simp at c; have ht2 := (List.mem_cons.1 ht).resolve_left (fun e => c (e ▸ hk))
                     obtain ⟨a3, a4⟩ := ih hn.2 ht2; refine ⟨fun x hx => ?_, fun x hx => ?_, a4⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · rcases a3 x g with r | r <;> simp [r]
                     · rcases a3 x hx with r | r
                       · exact hn.1 x r
                       · rw [r, hf, hk]; exact fun e => c e.symm
theorem v0 (s : BbmState) (k : Nat) (f : PteSlot → PteSlot) (t : PteSlot) (h : ValidBbm s) (e : findSlot k s.slots = some t) (hf : ∀ x, (f x).va = x.va) (hp : P t → P (f t)) (a b c d g i : Nat) : ValidBbm ⟨updateSlot k f s.slots, a, b, c, d, g, i⟩ := by
  have q := (ff _ _).1 _ e; have u := uu k f hf _ h.1 t q.1 q.2
  exact ⟨u.2, fun x hx => (u.1 x hx).elim (fun g => h.2 x g) (fun g => by rw [g]; exact hp (h.2 t q.1))⟩
theorem nm (f : PteSlot → PteSlot) (hf : ∀ x, (f x).va = x.va) (l : List PteSlot) (h : noDupVa l) : noDupVa (l.map f) := by
  induction l with
  | nil => trivial
  | cons a t ih => refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx; rw [← h2, hf, hf]; exact h.1 y h1
theorem v9 (s : BbmState) (f : PteSlot → PteSlot) (h : ValidBbm s) (hf : ∀ x, (f x).va = x.va) (hp : ∀ t, P t → P (f t)) : ValidBbm { s with slots := s.slots.map f } := by
  refine ⟨nm f hf _ h.1, fun x hx => ?_⟩; obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx; rw [← h2]; exact hp y (h.2 y h1)
theorem v1 (s : BbmState) (k p a : Nat) (h : ValidBbm s) (e : (findSlot k s.slots == none) = true) : ValidBbm { s with slots := ⟨k, p, a, true, .clean, []⟩ :: s.slots } := by
  simp at e; refine ⟨⟨(ff _ _).2 e, h.1⟩, fun x hx => (List.mem_cons.1 hx).elim (fun g => ?_) (h.2 x)⟩
  rw [g]; simp [NoTlbConflict]
theorem v2 (s : BbmState) (k n : Nat) (t : PteSlot) (h : ValidBbm s) (e : findSlot k s.slots = some t) (c : t.valid = true) : ValidBbm { s with slots := updateSlot k (fun x => { x with tlbEntries := t.tlbEntries }) s.slots, tlbFillCount := n } := v0 s k (fun x => { x with tlbEntries := t.tlbEntries }) t h e (fun _ => rfl) (fun q => q) _ _ _ _ _ _
theorem v3 (s : BbmState) (k n : Nat) (t : PteSlot) (h : ValidBbm s) (e : findSlot k s.slots = some t) (c : t.valid = true) (d : ¬ t.tlbEntries.contains (t.pfn, t.attr) = true) : ValidBbm { s with slots := updateSlot k (fun x => { x with tlbEntries := (t.pfn, t.attr) :: t.tlbEntries }) s.slots, tlbFillCount := n } := by
  refine v0 s k (fun x => { x with tlbEntries := (t.pfn, t.attr) :: t.tlbEntries }) t h e (fun _ => rfl) (fun q => ?_) _ _ _ _ _ _
  obtain ⟨p1, p2, p3, p4, p5⟩ := q; have z : t.tlbEntries = [] := by
    cases w : t.tlbEntries with
    | nil => rfl
    | cons a r => have := p5 c a (by rw [w]; simp); rw [w, this] at d; simp at d
  have y := p1 c; rw [z]; simp [P, NoTlbConflict, c, y]
theorem v4 (s : BbmState) (k n : Nat) (t : PteSlot) (h : ValidBbm s) (e : findSlot k s.slots = some t) : ValidBbm { s with slots := updateSlot k (fun x => { x with valid := false, bbmPhase := .broken }) s.slots, breakCount := n } := by
  refine v0 s k (fun x => { x with valid := false, bbmPhase := .broken }) t h e (fun _ => rfl) (fun q => ?_) _ _ _ _ _ _
  obtain ⟨p1, p2, p3, p4, p5⟩ := q; simp [P, NoTlbConflict, p4]
theorem v5 (s : BbmState) (k n : Nat) (t : PteSlot) (h : ValidBbm s) (e : findSlot k s.slots = some t) (c : (t.bbmPhase == .storeSynced) = true) : ValidBbm { s with slots := updateSlot k (fun x => { x with tlbEntries := [], bbmPhase := .tlbiIssued }) s.slots, tlbiCount := n } := by
  refine v0 s k (fun x => { x with tlbEntries := [], bbmPhase := .tlbiIssued }) t h e (fun _ => rfl) (fun q => ?_) _ _ _ _ _ _
  obtain ⟨p1, p2, p3, p4, p5⟩ := q; simp at c; simp [P, NoTlbConflict, p2 (Or.inr c)]
theorem v6 (s : BbmState) (k n a b : Nat) (t : PteSlot) (h : ValidBbm s) (e : findSlot k s.slots = some t) (c : (!t.valid && t.bbmPhase == .readyToMake) = true) : ValidBbm { s with slots := updateSlot k (fun x => { x with pfn := a, attr := b, valid := true, bbmPhase := .clean }) s.slots, makeCount := n } := by
  refine v0 s k (fun x => { x with pfn := a, attr := b, valid := true, bbmPhase := .clean }) t h e (fun _ => rfl) (fun q => ?_) _ _ _ _ _ _
  obtain ⟨p1, p2, p3, p4, p5⟩ := q; simp at c; simp [P, NoTlbConflict, (p3 (Or.inr c.2)).2]
theorem v7 (s : BbmState) (h : ValidBbm s) : ValidBbm { s with slots := s.slots.map (fun p => if p.bbmPhase == .broken then { p with bbmPhase := .storeSynced } else p) } := by
  refine v9 s _ h (fun x => by split <;> rfl) (fun t q => ?_); (try dsimp only); split
  · rename_i c; simp at c; obtain ⟨p1, p2, p3, p4, p5⟩ := q; have := p2 (Or.inl c); simp [P, NoTlbConflict, this, p4]
  · exact q
theorem v8 (s : BbmState) (h : ValidBbm s) : ValidBbm { s with slots := s.slots.map (fun p => if p.bbmPhase == .tlbiIssued then { p with bbmPhase := .readyToMake } else p) } := by
  refine v9 s _ h (fun x => by split <;> rfl) (fun t q => ?_); (try dsimp only); split
  · rename_i c; simp at c; obtain ⟨p1, p2, p3, p4, p5⟩ := q; have := p3 (Or.inl c); simp [P, NoTlbConflict, this]
  · exact q
--nohint P
--stepalt have q := v1 s _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v3 s _ _ _ hv0 (by assumption) (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v4 s _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v5 s _ _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v6 s _ _ _ _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v7 s hv0; first | exact q.1 | exact q.2
--stepalt have q := v8 s hv0; first | exact q.1 | exact q.2

--nohint ff
--nohint uu
--nohint v0
--nohint nm
--nohint v9
--nohint v1
--nohint v2
--nohint v3
--nohint v4
--nohint v5
--nohint v6
--nohint v7
--nohint v8
theorem foz (j k : Nat) (f : PteSlot → PteSlot) (hf : ∀ x, (f x).va = x.va) (l : List PteSlot) (h : j ≠ k) : findSlot j (updateSlot k f l) = findSlot j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateSlot]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.va == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findSlot, hf, if_neg z]
                   · simp only [findSlot, ih]
theorem fqz (k : Nat) (f : PteSlot → PteSlot) (hf : ∀ x, (f x).va = x.va) (l : List PteSlot) (e : PteSlot) (h : findSlot k l = some e) : findSlot k (updateSlot k f l) = some (f e) := by
  induction l with
  | nil => simp [findSlot] at h
  | cons a t ih => simp only [findSlot] at h; simp only [updateSlot]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findSlot, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findSlot, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fim (k : Nat) (g : PteSlot → PteSlot) (hg : ∀ x, (g x).va = x.va) (l : List PteSlot) (e : PteSlot) (h : findSlot k l = some e) : findSlot k (l.map g) = some (g e) := by
  induction l with
  | nil => simp [findSlot] at h
  | cons a t ih => simp only [List.map_cons, findSlot, hg] at h ⊢; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; rfl
                   · rename_i c; rw [if_neg c]; exact ih h
--nohint fim
--genstep
theorem step_ok (s : BbmState) (op : BbmOp) (h : ValidBbm s) : ValidBbm (stepBbm s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepBbm]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ hv0 (by assumption)) | (exact v3 s _ _ _ hv0 (by assumption) (by assumption) (by assumption)) | (exact v2 s _ _ _ hv0 (by assumption) (by assumption)) | (exact v4 s _ _ _ hv0 (by assumption)) | (exact v5 s _ _ _ hv0 (by assumption) (by assumption)) | (exact v6 s _ _ _ _ _ hv0 (by assumption) (by assumption)) | (exact v7 s hv0) | (exact v8 s hv0) | (simp only [ValidBbm] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [findSlot, updateSlot, noDupVa, NoTlbConflict] | simp_all [findSlot, updateSlot, noDupVa, NoTlbConflict] | skip)
--endgenstep


theorem run_ok (ops : List BbmOp) : ∀ s, ValidBbm s → ValidBbm (runBbm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidBbm (initBbm ) := by
  first | (simp [ValidBbm, initBbm, findSlot, updateSlot, noDupVa, NoTlbConflict, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupVa_ap_id, noDupVa_updateSlot_id]; done) | grind [ValidBbm, initBbm, findSlot, updateSlot, noDupVa, NoTlbConflict, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupVa_ap_id, noDupVa_updateSlot_id] | (simp [ValidBbm, initBbm, findSlot, updateSlot, noDupVa, NoTlbConflict, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupVa_ap_id, noDupVa_updateSlot_id]; omega)
theorem reach_ok  (ops : List BbmOp) : ValidBbm (runBbm (initBbm ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runBbm (initBbm ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBbm, initBbm, findSlot, updateSlot, noDupVa, NoTlbConflict, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupVa_ap_id, noDupVa_updateSlot_id]; done) | grind [ValidBbm, initBbm, findSlot, updateSlot, noDupVa, NoTlbConflict, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupVa_ap_id, noDupVa_updateSlot_id] | (simp [ValidBbm, initBbm, findSlot, updateSlot, noDupVa, NoTlbConflict, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupVa_ap_id, noDupVa_updateSlot_id]; omega))
  · grind [ValidBbm, stepBbm, findSlot, updateSlot, noDupVa, NoTlbConflict, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupVa_ap_id, noDupVa_updateSlot_id]
  · grind [ValidBbm, stepBbm, findSlot, updateSlot, noDupVa, NoTlbConflict, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupVa_ap_id, noDupVa_updateSlot_id]
  · (simp_all [findSlot, updateSlot, noDupVa, NoTlbConflict, initBbm, stepBbm, runBbm, ValidBbm, bbmWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupVa_ap_id, noDupVa_updateSlot_id]; done)
  · (simp_all [findSlot, updateSlot, noDupVa, NoTlbConflict, initBbm, stepBbm, runBbm, ValidBbm, bbmWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, updateSlot_mem, updateSlot_same, updateSlot_other, updateSlot_length, findSlot_gs, findSlot_gn, noDupVa_ap_id, noDupVa_updateSlot_id]; done)
  · rename_i s k p a b h h1 h2 E
    have hc := (h.2 p ((ff _ _).1 _ h1).1).1 h2
    have e1 : findSlot k (stepBbm s (.breakPte k)).slots = some { p with valid := false, bbmPhase := .broken } := by
      simp only [stepBbm, h1]; rw [if_pos (by simp [h2, hc])]; exact fqz k (fun x => { x with valid := false, bbmPhase := .broken }) (fun _ => rfl) _ _ h1
    show ∃ p', findSlot k (stepBbm (stepBbm (stepBbm (stepBbm (stepBbm s (.breakPte k)) .dsbIshst) (.tlbiVa k)) .dsbIsh) (.makePte k a b)).slots = some p' ∧ _
    clear E; generalize stepBbm s (.breakPte k) = s1 at e1 ⊢
    have e2 : findSlot k (stepBbm s1 .dsbIshst).slots = some { p with valid := false, bbmPhase := .storeSynced } := fim k _ (fun x => by split <;> rfl) _ _ e1
    generalize stepBbm s1 .dsbIshst = s2 at e2 ⊢
    have e3 : findSlot k (stepBbm s2 (.tlbiVa k)).slots = some { p with valid := false, bbmPhase := .tlbiIssued, tlbEntries := [] } := by
      simp only [stepBbm, e2]; rw [if_pos (by simp)]; exact fqz k (fun x => { x with tlbEntries := [], bbmPhase := .tlbiIssued }) (fun _ => rfl) _ _ e2
    generalize stepBbm s2 (.tlbiVa k) = s3 at e3 ⊢
    have e4 : findSlot k (stepBbm s3 .dsbIsh).slots = some { p with valid := false, bbmPhase := .readyToMake, tlbEntries := [] } := fim k _ (fun x => by split <;> rfl) _ _ e3
    generalize stepBbm s3 .dsbIsh = s4 at e4 ⊢
    refine ⟨{ p with pfn := a, attr := b, valid := true, bbmPhase := .clean, tlbEntries := [] }, ?_, rfl, rfl, rfl, rfl, rfl⟩
    simp only [stepBbm, e4]; rw [if_pos (by simp)]; exact fqz k (fun x => { x with pfn := a, attr := b, valid := true, bbmPhase := .clean }) (fun _ => rfl) _ _ e4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
