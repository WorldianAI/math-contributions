/-
  AutoPrize (autoprize.org), problem linux-bpf-dispatcher-bsearch-rcu-law
  Accepted 2026-12-31, proof id 59953, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem linearLookup_mem (k : Nat) (l : List DispSlot) (e : DispSlot) (h : linearLookup k l = some e) : e ∈ l ∧ e.progId = k := by
  induction l <;> first | grind [linearLookup] | grind (splits := 20) [linearLookup, Option.isSome]
theorem linearLookup_none (k : Nat) (l : List DispSlot) (h : linearLookup k l = none) : ∀ e ∈ l, e.progId ≠ k := by
  induction l <;> first | grind [linearLookup] | grind (splits := 20) [linearLookup, Option.isSome]
theorem linearLookup_isNone (k : Nat) (l : List DispSlot) (h : (linearLookup k l).isSome = false) : linearLookup k l = none := by
  induction l <;> first | grind [linearLookup, Option.isSome] | grind (splits := 20) [linearLookup, Option.isSome, Option.isSome]
theorem removeSortedSlot_len_le (pid : Nat) (l : List DispSlot) : (removeSortedSlot pid l).length ≤ l.length := by
  induction l <;> first | grind [removeSortedSlot] | grind (splits := 20) [removeSortedSlot, Option.isSome]
theorem linearLookup_gs (pid : Nat) (l : List DispSlot) (x : DispSlot) (h : linearLookup pid l = some x) : x ∈ l ∧ (x.progId == pid) := by
  induction l <;> first | grind [linearLookup] | grind (splits := 20) [linearLookup, Option.isSome]
theorem linearLookup_gn (pid : Nat) (l : List DispSlot) (h : linearLookup pid l = none) : ∀ x ∈ l, ¬(x.progId == pid) := by
  induction l <;> first | grind [linearLookup] | grind (splits := 20) [linearLookup, Option.isSome]
theorem StrictlySortedSlots_so (a : DispSlot) (l : List DispSlot) : StrictlySortedSlots (a :: l) ↔ (∀ x ∈ l, a.progId < x.progId) ∧ StrictlySortedSlots l := by
  induction l generalizing a <;> first | grind [StrictlySortedSlots] | grind (splits := 20) [StrictlySortedSlots, Option.isSome]
theorem StrictlySortedSlots_st (a : DispSlot) (l : List DispSlot) (h : StrictlySortedSlots (a :: l)) : StrictlySortedSlots l := by
  induction l <;> first | grind [StrictlySortedSlots] | grind (splits := 20) [StrictlySortedSlots, Option.isSome]
theorem StrictlySortedSlots_sa (b : DispSlot) (l : List DispSlot) (h : StrictlySortedSlots l) (h2 : ∀ x ∈ l, x.progId < b.progId) : StrictlySortedSlots (l ++ [b]) := by
  induction l <;> first | grind [StrictlySortedSlots, StrictlySortedSlots_so] | grind (splits := 20) [StrictlySortedSlots, StrictlySortedSlots_so, Option.isSome]
--w135
theorem sp (l : List DispSlot) : StrictlySortedSlots l ↔ l.Pairwise (fun a b => a.progId < b.progId) := by
  induction l with
  | nil => simp [StrictlySortedSlots]
  | cons a t ih => cases t with
    | nil => simp [StrictlySortedSlots]
    | cons b r => simp only [StrictlySortedSlots, ih]; rw [List.pairwise_cons (a := a)]; constructor
                  · intro h; refine ⟨fun x hx => ?_, h.2⟩; rcases List.mem_cons.1 hx with g | g
                    · rw [g]; exact h.1
                    · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 h.2).1 x g)
                  · intro h; exact ⟨h.1 b (by simp), h.2⟩
theorem ll (k : Nat) (l : List DispSlot) (x : DispSlot) (h : linearLookup k l = some x) : x ∈ l ∧ x.progId = k := by
  induction l with
  | nil => simp [linearLookup] at h
  | cons a t ih => simp only [linearLookup] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have q := ih h; exact ⟨by simp [q.1], q.2⟩
theorem im (k : Nat) (l : List DispSlot) : (∀ x ∈ insertSortedSlot k l, x.progId = k ∨ ∃ y ∈ l, x.progId = y.progId) ∧ (insertSortedSlot k l).length ≤ l.length + 1 ∧ ((∀ e ∈ l, 0 < e.users) → ∀ e ∈ insertSortedSlot k l, 0 < e.users) := by
  induction l with
  | nil => simp [insertSortedSlot]
  | cons a t ih => obtain ⟨p, q, r⟩ := ih; simp only [insertSortedSlot]; split
                   · refine ⟨fun x hx => ?_, by simp, fun h e he => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact Or.inl (by rw [g])
                       · exact Or.inr ⟨x, g, rfl⟩
                     · rcases List.mem_cons.1 he with g | g
                       · rw [g]; exact Nat.one_pos
                       · exact h e g
                   · split
                     · refine ⟨fun x hx => ?_, by simp, fun h e he => ?_⟩
                       · rcases List.mem_cons.1 hx with g | g
                         · exact Or.inr ⟨a, by simp, by rw [g]⟩
                         · exact Or.inr ⟨x, by simp [g], rfl⟩
                       · rcases List.mem_cons.1 he with g | g
                         · rw [g]; exact Nat.succ_pos _
                         · exact h e (by simp [g])
                     · refine ⟨fun x hx => ?_, by simp only [List.length_cons]; omega, fun h e he => ?_⟩
                       · rcases List.mem_cons.1 hx with g | g
                         · exact Or.inr ⟨a, by simp, by rw [g]⟩
                         · rcases p x g with z | ⟨y, y1, y2⟩
                           · exact Or.inl z
                           · exact Or.inr ⟨y, by simp [y1], y2⟩
                       · rcases List.mem_cons.1 he with g | g
                         · rw [g]; exact h a (by simp)
                         · exact r (fun e he => h e (by simp [he])) e g
theorem is (k : Nat) (l : List DispSlot) (h : l.Pairwise (fun a b => a.progId < b.progId)) : (insertSortedSlot k l).Pairwise (fun a b => a.progId < b.progId) ∧ ∀ x, linearLookup k l = some x → (insertSortedSlot k l).length = l.length := by
  induction l with
  | nil => simp [insertSortedSlot, linearLookup]
  | cons a t ih => rw [List.pairwise_cons] at h; have q := ih h.2; simp only [insertSortedSlot]; split
                   · rename_i c; refine ⟨List.pairwise_cons.2 ⟨fun x hx => ?_, List.pairwise_cons.2 h⟩, fun x hx => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · rw [g]; exact c
                       · exact Nat.lt_trans c (h.1 x g)
                     · have z := ll _ _ _ hx; rcases List.mem_cons.1 z.1 with g | g
                       · rw [g] at z; omega
                       · have := h.1 x g; omega
                   · split
                     · exact ⟨List.pairwise_cons.2 ⟨h.1, h.2⟩, fun _ _ => rfl⟩
                     · rename_i c d; simp at d; refine ⟨List.pairwise_cons.2 ⟨fun x hx => ?_, q.1⟩, fun x hx => ?_⟩
                       · rcases (im k t).1 x hx with g | ⟨y, y1, y2⟩
                         · omega
                         · rw [y2]; exact h.1 y y1
                       · simp only [linearLookup] at hx; rw [if_neg (by simp; omega)] at hx; simp [q.2 x hx]
theorem rm (k : Nat) (l : List DispSlot) : (∀ x ∈ removeSortedSlot k l, ∃ y ∈ l, x.progId = y.progId) ∧ (removeSortedSlot k l).length ≤ l.length ∧ ((∀ e ∈ l, 0 < e.users) → ∀ e ∈ removeSortedSlot k l, 0 < e.users) ∧ (l.Pairwise (fun a b => a.progId < b.progId) → (removeSortedSlot k l).Pairwise (fun a b => a.progId < b.progId)) := by
  induction l with
  | nil => simp [removeSortedSlot]
  | cons a t ih => obtain ⟨p, q, r, u⟩ := ih; simp only [removeSortedSlot]; split
                   · split
                     · exact ⟨fun x hx => ⟨x, by simp [hx], rfl⟩, by simp, fun h e he => h e (by simp [he]), fun h => (List.pairwise_cons.1 h).2⟩
                     · refine ⟨fun x hx => ?_, by simp, fun h e he => ?_, fun h => ?_⟩
                       · rcases List.mem_cons.1 hx with g | g
                         · exact ⟨a, by simp, by rw [g]⟩
                         · exact ⟨x, by simp [g], rfl⟩
                       · rcases List.mem_cons.1 he with g | g
                         · rw [g]; dsimp only; omega
                         · exact h e (by simp [g])
                       · rw [List.pairwise_cons] at h; exact List.pairwise_cons.2 ⟨h.1, h.2⟩
                   · refine ⟨fun x hx => ?_, by simp only [List.length_cons]; omega, fun h e he => ?_, fun h => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨a, by simp, by rw [g]⟩
                       · obtain ⟨y, y1, y2⟩ := p x g; exact ⟨y, by simp [y1], y2⟩
                     · rcases List.mem_cons.1 he with g | g
                       · rw [g]; exact h a (by simp)
                       · exact r (fun e he => h e (by simp [he])) e g
                     · rw [List.pairwise_cons] at h; refine List.pairwise_cons.2 ⟨fun x hx => ?_, u h.2⟩; obtain ⟨y, y1, y2⟩ := p x hx; rw [y2]; exact h.1 y y1
theorem v1 (s : DispatcherState) (k : Nat) (h : ValidDisp s) (e : (∃ x, linearLookup k s.stagedSlots = some x) ∨ s.stagedSlots.length < BPF_DISPATCHER_MAX) : ValidDisp { s with stagedSlots := insertSortedSlot k s.stagedSlots } := by
  obtain ⟨b1, b2, b3, b4⟩ := h; have q := is k _ ((sp _).1 b1); have r := im k s.stagedSlots
  refine ⟨(sp _).2 q.1, ?_, r.2.2 b3, b4⟩; dsimp only; rcases e with ⟨x, e⟩ | e
  · rw [q.2 x e]; exact b2
  · omega
theorem v2 (s : DispatcherState) (k : Nat) (h : ValidDisp s) : ValidDisp { s with stagedSlots := removeSortedSlot k s.stagedSlots } := by
  obtain ⟨b1, b2, b3, b4⟩ := h; have r := rm k s.stagedSlots; exact ⟨(sp _).2 (r.2.2.2 ((sp _).1 b1)), Nat.le_trans r.2.1 b2, r.2.2.1 b3, b4⟩
theorem v3 (s : DispatcherState) (h : ValidDisp s) : ValidDisp { s with activeImg := { imgGen := s.activeImg.imgGen + 1, slots := s.stagedSlots }, retiredImgs := s.activeImg :: s.retiredImgs } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; refine ⟨b1, b2, b3, b1, b2, b3, fun i hi => ?_, by simp only [List.length_cons]; omega⟩
  rcases List.mem_cons.1 hi with g | g
  · rw [g]; exact ⟨b4, b5, Nat.lt_succ_self _⟩
  · have := b7 i g; exact ⟨this.1, this.2.1, Nat.lt_succ_of_lt this.2.2⟩
theorem v4 (s : DispatcherState) (h : ValidDisp s) : ValidDisp { s with retiredImgs := [], freedImgs := s.freedImgs + s.retiredImgs.length } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; exact ⟨b1, b2, b3, b4, b5, b6, by simp, by simp only [List.length_nil]; omega⟩
--stepalt have q := v1 s _ hv0 (Or.inl ⟨_, by assumption⟩); first | exact q.1 | exact q.2
--stepalt have q := v1 s _ hv0 (Or.inr (by assumption)); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ hv0; first | exact q.1 | exact q.2
--stepalt have q := v3 s hv0; first | exact q.1 | exact q.2
--stepalt have q := v4 s hv0; first | exact q.1 | exact q.2

--nohint sp
--nohint ll
--nohint im
--nohint is
--nohint rm
--nohint v1
--nohint v2
--nohint v3
--nohint v4
theorem pmz (l : List DispSlot) (hs : l.Pairwise (fun a b => a.progId < b.progId)) (i j : Nat) (a b : DispSlot) (h : i < j) (ha : l[i]? = some a) (hb : l[j]? = some b) : a.progId < b.progId := by
  obtain ⟨p, p1⟩ := List.getElem?_eq_some_iff.1 ha; obtain ⟨q, q1⟩ := List.getElem?_eq_some_iff.1 hb
  have := List.pairwise_iff_getElem.1 hs i j p q h; rw [p1, q1] at this; exact this
theorem lnz (k : Nat) (l : List DispSlot) (h : ∀ e ∈ l, e.progId ≠ k) : linearLookup k l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [linearLookup]; rw [if_neg (by simpa using h a (by simp))]; exact ih (fun e he => h e (by simp [he]))
theorem lsz (l : List DispSlot) (hs : l.Pairwise (fun a b => a.progId < b.progId)) (e : DispSlot) (h : e ∈ l) : linearLookup e.progId l = some e := by
  induction l with
  | nil => simp at h
  | cons a t ih => rw [List.pairwise_cons] at hs; simp only [linearLookup]; rcases List.mem_cons.1 h with g | g
                   · rw [g]; simp
                   · have := hs.1 e g; rw [if_neg (by simp only [beq_iff_eq]; omega)]; exact ih hs.2 g
theorem bsz (l : List DispSlot) (k : Nat) (hs : l.Pairwise (fun a b => a.progId < b.progId)) : ∀ n lo hi, hi ≤ l.length → hi < lo + n → (∀ (i : Nat) (e : DispSlot), l[i]? = some e → i < lo → e.progId < k) → (∀ (i : Nat) (e : DispSlot), l[i]? = some e → hi ≤ i → k < e.progId) → bsearchAux l k n lo hi = linearLookup k l := by
  have N : ∀ lo hi, hi ≤ lo → (∀ (i : Nat) (e : DispSlot), l[i]? = some e → i < lo → e.progId < k) → (∀ (i : Nat) (e : DispSlot), l[i]? = some e → hi ≤ i → k < e.progId) → linearLookup k l = none := by
    intro lo hi h h1 h2; refine lnz _ _ fun e he => ?_; obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
    rcases Nat.lt_or_ge i lo with g | g
    · have := h1 i e hi g; omega
    · have := h2 i e hi (by omega); omega
  intro n; induction n with
  | zero => intro lo hi _ h h1 h2; exact (N lo hi (by omega) h1 h2).symm
  | succ n ih => intro lo hi hl h h1 h2; simp only [bsearchAux]; split
                 · rename_i c; have hm : (lo + hi) / 2 < l.length := by omega
                   have he := List.getElem?_eq_getElem hm; generalize l[(lo + hi) / 2] = e at he; rw [he]; dsimp only; split
                   · rename_i d; simp only [beq_iff_eq] at d; subst d; exact (lsz l hs e (List.mem_iff_getElem?.2 ⟨_, he⟩)).symm
                   · rename_i d; simp only [beq_iff_eq] at d; split
                     · rename_i f; refine ih _ _ (by omega) (by omega) h1 (fun i a ha hi' => ?_); rcases Nat.lt_or_eq_of_le hi' with g | g
                       · have := pmz l hs _ _ _ _ g he ha; omega
                       · rw [← g, he] at ha; cases ha; exact f
                     · refine ih _ _ hl (by omega) (fun i a ha hi' => ?_) h2; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with g | g
                       · have := pmz l hs _ _ _ _ g ha he; omega
                       · rw [g, he] at ha; cases ha; omega
                 · exact (N lo hi (by omega) h1 h2).symm
--nohint pmz
--nohint lnz
--nohint lsz
--nohint bsz
--genstep
theorem step_ok (s : DispatcherState) (op : DispOp) (h : ValidDisp s) : ValidDisp (stepDisp s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ hv0 (Or.inl ⟨_, by assumption⟩)) | (exact v1 s _ hv0 (Or.inr (by assumption))) | (exact v2 s _ hv0) | (exact v3 s hv0) | (exact v4 s hv0) | (simp only [ValidDisp] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots] | simp_all [BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots] | skip)
--endgenstep


theorem run_ok (ops : List DispOp) : ∀ s, ValidDisp s → ValidDisp (runDisp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDisp (initDisp ) := by
  first | (simp [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; done) | grind [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa] | (simp [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; omega)
theorem reach_ok  (ops : List DispOp) : ValidDisp (runDisp (initDisp ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDisp (initDisp ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; done) | grind [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa] | (simp [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; omega))
  · rename_i s k h
    exact bsz _ k ((sp _).1 h.2.2.2.1) _ _ _ (Nat.le_refl _) (by omega) (fun i e _ h => by omega) (fun i e h1 h2 => by have := (List.getElem?_eq_some_iff.1 h1).1; omega)
  · (simp_all [BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, initDisp, stepDisp, runDisp, StrictlySortedSlots, ValidDisp, wDispOps, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; done)
  · grind [ValidDisp, stepDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]
  · (simp_all [BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, initDisp, stepDisp, runDisp, StrictlySortedSlots, ValidDisp, wDispOps, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; done)
  · grind [ValidDisp, stepDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]
  · rfl
  · (simp_all [BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, initDisp, stepDisp, runDisp, StrictlySortedSlots, ValidDisp, wDispOps, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; done)
  · (with_reducible apply run_ok; first | (simp [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; done) | grind [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa] | (simp [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; done) | grind [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa] | (simp [ValidDisp, initDisp, BPF_DISPATCHER_MAX, linearLookup, bsearchAux, bsearchLookup, insertSortedSlot, removeSortedSlot, StrictlySortedSlots, linearLookup_mem, linearLookup_none, linearLookup_isNone, removeSortedSlot_len_le, linearLookup_gs, linearLookup_gn, StrictlySortedSlots_so, StrictlySortedSlots_st, StrictlySortedSlots_sa]; omega))
  · decide +kernel
  · decide +kernel
