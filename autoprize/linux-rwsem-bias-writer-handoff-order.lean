/-
  AutoPrize (autoprize.org), problem linux-rwsem-bias-writer-handoff-order
  Accepted 2026-12-31, proof id 61193, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNat_removeNat (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : RwsemWaiter) (l : List RwsemWaiter) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem NoDupNat_RwsemWaiter_tid_uq_hh (l : List RwsemWaiter) (hn : NoDupNat (l.map (·.tid))) (x y : RwsemWaiter) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_RwsemWaiter_tid_ax_hh (l : List RwsemWaiter) (a : RwsemWaiter) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
--auto
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
def B (s : RwsemState) : Prop := NoDupNat s.activeReaders ∧ NoDupNat (s.waitQueue.map (·.tid)) ∧ (s.writerLocked = true → s.activeReaders = [] ∧ s.writerOwner.isSome = true) ∧ (s.writerLocked = false → s.writerOwner = none) ∧ (∀ r ∈ s.activeReaders, s.writerOwner ≠ some r ∧ ∀ w ∈ s.waitQueue, w.tid ≠ r) ∧ (∀ o, s.writerOwner = some o → ∀ w ∈ s.waitQueue, w.tid ≠ o) ∧ (s.handoff = true → s.waitQueue ≠ []) ∧ (s.waitQueue ≠ [] → s.writerLocked = true ∨ s.activeReaders ≠ [])
theorem ec (a b c : Bool) (n : Nat) : encodeCount a b c n / rwsemReaderBias = n ∧ encodeCount a b c n % 2 = (if a then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> simp only [encodeCount, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, if_true, Bool.false_eq_true, if_false] <;> omega
theorem sy (s : RwsemState) (h : B s) : ValidRwsem (syncCount s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; have e := ec s.writerLocked (!s.waitQueue.isEmpty) s.handoff s.activeReaders.length
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, e.1, e.2⟩
theorem tl (l : List RwsemWaiter) : (takeLeadingReaders l).1 ++ (takeLeadingReaders l).2.map (·.tid) = l.map (·.tid) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [takeLeadingReaders]; split
                   · rfl
                   · exact congrArg (a.tid :: ·) ih
theorem mw (s : RwsemState) (n : NoDupNat (s.waitQueue.map (·.tid))) (a : s.activeReaders = []) (b : s.writerLocked = false) (c : s.writerOwner = none) : ValidRwsem (markWake s) := by
  simp only [markWake]; split
  · rename_i e; exact sy _ ⟨by rw [a]; trivial, by dsimp only; rw [e]; trivial, fun k => absurd (b.symm.trans k) (by decide), fun _ => c, fun r m => (by dsimp only at m; rw [a] at m; cases m), fun o k => (by dsimp only at k; rw [c] at k; cases k), fun k => (by cases k), fun k => absurd e k⟩
  · rename_i w r e; rw [e] at n; split
    · exact sy _ ⟨by rw [a]; trivial, n.2, fun _ => ⟨a, rfl⟩, fun k => (by cases k), fun x m => (by dsimp only at m; rw [a] at m; cases m), fun o k x m q => by cases k; exact n.1 (List.mem_map.2 ⟨x, m, q⟩), fun k => (by cases k), fun _ => Or.inl rfl⟩
    · rename_i t; have T := tl (w :: r); have ne : (takeLeadingReaders (w :: r)).1 ≠ [] := by simp only [takeLeadingReaders, t]; exact fun k => (by cases k)
      revert T ne; rcases takeLeadingReaders (w :: r) with ⟨x, y⟩; intro T ne; dsimp only at T ne ⊢
      have p := (nd _).1 n; rw [← T] at p; have p := List.pairwise_append.1 p
      exact sy _ ⟨(nd _).2 p.1, (nd _).2 p.2.1, fun k => absurd (b.symm.trans k) (by decide), fun _ => c, fun z m => ⟨by dsimp only; rw [c]; exact fun k => (by cases k), fun u v q => p.2.2 z m u.tid (List.mem_map.2 ⟨u, v, rfl⟩) q.symm⟩, fun o k => (by dsimp only at k; rw [c] at k; cases k), fun k => (by cases k), fun _ => Or.inr ne⟩
theorem ip (i : Nat) (s : RwsemState) (h : ¬ isParticipant i s = true) : i ∉ s.activeReaders ∧ s.writerOwner ≠ some i ∧ ∀ w ∈ s.waitQueue, w.tid ≠ i := by
  simp only [isParticipant, Bool.or_eq_true, not_or, List.any_eq_true, beq_iff_eq, not_exists, not_and] at h; exact ⟨fun m => h.1.1 i m rfl, h.1.2, h.2⟩
theorem rn (i : Nat) (l : List Nat) : (removeNat i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeNat]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem qa (s : RwsemState) (h : ValidRwsem s) (i : Nat) (t : RwsemWaitType) (p : i ∉ s.activeReaders ∧ s.writerOwner ≠ some i ∧ ∀ w ∈ s.waitQueue, w.tid ≠ i) (k : s.waitQueue = [] → s.writerLocked = true ∨ s.activeReaders ≠ []) : ValidRwsem (syncCount { s with waitQueue := s.waitQueue ++ [{ tid := i, wtype := t }] }) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  refine sy _ ⟨h1, by dsimp only; rw [List.map_append]; refine na _ _ h2 fun m => ?_; obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact p.2.2 x m q, h3, h4, fun r m => ⟨(h5 r m).1, fun w n => ?_⟩, fun o e w n => ?_, fun _ => by simp, fun _ => ?_⟩
  · rcases List.mem_append.1 n with n | n
    · exact (h5 r m).2 w n
    · rw [List.mem_singleton.1 n]; exact fun e => p.1 (by dsimp only at e; rw [e]; exact m)
  · rcases List.mem_append.1 n with n | n
    · exact h6 o e w n
    · rw [List.mem_singleton.1 n]; exact fun q => p.2.1 (by dsimp only at q; rw [q]; exact e)
  · by_cases z : s.waitQueue = []
    · exact k z
    · exact h8 z
theorem step_ok (s : RwsemState) (o : RwsemOp) (h : ValidRwsem s) : ValidRwsem (stepRwsem s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := h
  cases o with
  | downRead i =>
    simp only [stepRwsem]; split
    · exact h
    · rename_i z; have p := ip _ _ z; split
      · rename_i y; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at y; obtain ⟨⟨y1, y2⟩, y3⟩ := y
        refine sy _ ⟨na _ _ h1 p.1, h2, fun k => absurd (y1.symm.trans k) (by decide), h4, fun r m => ⟨by dsimp only; rw [h4 y1]; exact fun k => (by cases k), fun w n => by dsimp only at n; rw [y3] at n; cases n⟩, h6, h7, fun _ => Or.inr (by simp)⟩
      · rename_i y; refine qa s h i _ p fun z => ?_; cases l : s.writerLocked with
        | true => exact Or.inl rfl
        | false => cases f : s.handoff with
                   | true => exact absurd z (h7 f)
                   | false => exact absurd (by simp [l, f, z]) y
  | upRead i =>
    simp only [stepRwsem]; split
    · exact h
    · rename_i z; have z : i ∈ s.activeReaders := by simpa using z
      have l : s.writerLocked = false := by cases l : s.writerLocked with
        | false => rfl
        | true => rw [(h3 l).1] at z; cases z
      split
      · exact mw _ h2 rfl l (h4 l)
      · rename_i y; have r := rn i s.activeReaders
        refine sy _ ⟨ns _ _ h1 r, h2, fun k => absurd (l.symm.trans k) (by decide), h4, fun x m => h5 x (r.subset m), h6, h7, fun k => Or.inr fun q => y ?_⟩
        dsimp only at k q; rw [q]; simpa using k
  | downWrite i =>
    simp only [stepRwsem]; split
    · exact h
    · rename_i z; have p := ip _ _ z; split
      · rename_i y; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at y; obtain ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩ := y
        exact sy _ ⟨h1, h2, fun _ => ⟨y2, rfl⟩, fun k => (by cases k), fun r m => (by dsimp only at m; rw [y2] at m; cases m), fun o _ w n => (by dsimp only at n; rw [y4] at n; cases n), h7, fun _ => Or.inl rfl⟩
      · rename_i y; refine qa s h i _ p fun z => ?_; cases l : s.writerLocked with
        | true => exact Or.inl rfl
        | false => cases f : s.handoff with
                   | true => exact absurd z (h7 f)
                   | false => exact Or.inr fun q => y (by simp [l, f, z, q])
  | upWrite i =>
    simp only [stepRwsem]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at z; exact mw _ h2 (h3 z.1).1 rfl rfl
  | setHandoff =>
    simp only [stepRwsem]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, List.isEmpty_iff] at z; exact sy _ ⟨h1, h2, h3, h4, h5, h6, fun _ => z.1, h8⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint B
--nohint ec
--nohint sy
--nohint tl
--nohint mw
--nohint ip
--nohint rn
--nohint qa



theorem run_ok (ops : List RwsemOp) : ∀ s, ValidRwsem s → ValidRwsem (runRwsem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRwsem (initRwsem ) := by
  first | (simp [ValidRwsem, initRwsem, NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, rejRw, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done) | grind [ValidRwsem, initRwsem, NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, rejRw, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id] | (simp [ValidRwsem, initRwsem, NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, rejRw, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; omega)
theorem reach_ok  (ops : List RwsemOp) : ValidRwsem (runRwsem (initRwsem ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRwsem (initRwsem ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRwsem, initRwsem, NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, rejRw, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done) | grind [ValidRwsem, initRwsem, NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, rejRw, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id] | (simp [ValidRwsem, initRwsem, NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, rejRw, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; omega))
  · grind [ValidRwsem, stepRwsem, NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, rejRw, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind [ValidRwsem, stepRwsem, NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, rejRw, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind [ValidRwsem, stepRwsem, NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, rejRw, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · (simp_all [NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, initRwsem, rejRw, stepRwsem, runRwsem, ValidRwsem, rwsemWitness, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done)
  · (simp_all [NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, initRwsem, rejRw, stepRwsem, runRwsem, ValidRwsem, rwsemWitness, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done)
  · (simp_all [NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, initRwsem, rejRw, stepRwsem, runRwsem, ValidRwsem, rwsemWitness, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done)
  · (simp_all [NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, initRwsem, rejRw, stepRwsem, runRwsem, ValidRwsem, rwsemWitness, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done)
  · (simp_all [NoDupNat, rwsemWriterLockedBit, rwsemFlagWaitersBit, rwsemFlagHandoffBit, rwsemReaderBias, encodeCount, removeNat, isParticipant, takeLeadingReaders, syncCount, markWake, initRwsem, rejRw, stepRwsem, runRwsem, ValidRwsem, rwsemWitness, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done)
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
  · decide +kernel
