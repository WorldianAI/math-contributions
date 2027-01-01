/-
  AutoPrize (autoprize.org), problem linux-ipc-mqueue-prio-fifo-notify-once
  Accepted 2026-12-30, proof id 59622, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_f (k : Nat) (l : List Nat) (h : memNat k l = false) : k ∉ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app (k : Nat) (l m : List Nat) : memNat k (l ++ m) = (memNat k l || memNat k m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem sumSizes_append (l m : List MqMsg) : sumSizes (l ++ m) = sumSizes l + sumSizes m := by
  induction l <;> first | grind [sumSizes] | grind (splits := 20) [sumSizes, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem insertByPrio_ins_len (m : MqMsg) (l : List MqMsg) : (insertByPrio m l).length = l.length + 1 := by
  induction l <;> first | grind [insertByPrio] | grind (splits := 20) [insertByPrio, Option.isSome]
theorem insertByPrio_ins (m : MqMsg) (l : List MqMsg) (x : MqMsg) : x ∈ insertByPrio m l ↔ x = m ∨ x ∈ l := by
  induction l <;> first | grind [insertByPrio] | grind (splits := 20) [insertByPrio, Option.isSome]
theorem sumSizes_insertByPrio (m : MqMsg) (l : List MqMsg) : sumSizes (insertByPrio m l) = sumSizes l + (m.size) := by
  induction l <;> first | grind [insertByPrio, sumSizes] | grind (splits := 20) [insertByPrio, sumSizes, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem SortedDescPrio_so (a : MqMsg) (l : List MqMsg) : SortedDescPrio (a :: l) ↔ (∀ x ∈ l, x.prio ≤ a.prio) ∧ SortedDescPrio l := by
  induction l generalizing a <;> first | grind [SortedDescPrio] | grind (splits := 20) [SortedDescPrio, Option.isSome]
theorem SortedDescPrio_st (a : MqMsg) (l : List MqMsg) (h : SortedDescPrio (a :: l)) : SortedDescPrio l := by
  induction l <;> first | grind [SortedDescPrio] | grind (splits := 20) [SortedDescPrio, Option.isSome]
theorem SortedDescPrio_sa (b : MqMsg) (l : List MqMsg) (h : SortedDescPrio l) (h2 : ∀ x ∈ l, b.prio ≤ x.prio) : SortedDescPrio (l ++ [b]) := by
  induction l <;> first | grind [SortedDescPrio, SortedDescPrio_so] | grind (splits := 20) [SortedDescPrio, SortedDescPrio_so, Option.isSome]
theorem insertByPrio_mem (r x : MqMsg) (l : List MqMsg) (h : x ∈ insertByPrio r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertByPrio] | grind (splits := 20) [insertByPrio, Option.isSome]
theorem insertByPrio_SortedDescPrio_si (r : MqMsg) (l : List MqMsg) (h : SortedDescPrio l) : SortedDescPrio (insertByPrio r l) := by
  induction l <;> first | grind [insertByPrio, SortedDescPrio, SortedDescPrio_so, insertByPrio_mem] | grind (splits := 20) [insertByPrio, SortedDescPrio, SortedDescPrio_so, insertByPrio_mem, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem sumSizes_app_add  (l m : List MqMsg) : sumSizes  (l ++ m) = sumSizes  l + sumSizes  m := by
  induction l <;> first | grind [sumSizes] | grind (splits := 20) [sumSizes, Option.isSome]
theorem im (m x : MqMsg) (l : List MqMsg) : x ∈ insertByPrio m l ↔ x = m ∨ x ∈ l := by
  induction l with
  | nil => simp [insertByPrio]
  | cons a t ih => simp only [insertByPrio]; split <;> simp_all <;> grind
theorem il (m : MqMsg) (l : List MqMsg) : (insertByPrio m l).length = l.length + 1 ∧ sumSizes (insertByPrio m l) = m.size + sumSizes l := by
  induction l with
  | nil => simp [insertByPrio, sumSizes]
  | cons a t ih => simp only [insertByPrio]; split <;> simp only [List.length_cons, sumSizes] <;> refine ⟨?_, ?_⟩ <;> first | trivial | omega
theorem ip (m : MqMsg) (l : List MqMsg) (h : NoDupNat (l.map (fun m => m.mid))) (h2 : m.mid ∉ l.map (fun m => m.mid)) : NoDupNat ((insertByPrio m l).map (fun m => m.mid)) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih =>
    simp only [insertByPrio]; split
    · exact ⟨h2, h⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at h2
      refine ⟨?_, ih h.2 h2.2⟩
      intro hc; obtain ⟨x, hx, e⟩ := List.mem_map.1 hc
      rcases (im _ _ _).1 hx with rfl | hx
      · exact h2.1 e
      · exact h.1 (List.mem_map.2 ⟨x, hx, e⟩)
theorem sc (a : MqMsg) (l : List MqMsg) : SortedDescPrio (a :: l) ↔ (∀ x ∈ l, x.prio ≤ a.prio) ∧ SortedDescPrio l := by
  induction l generalizing a with
  | nil => simp [SortedDescPrio]
  | cons b r ih =>
    constructor
    · intro h; refine ⟨?_, h.2⟩; intro x hx; have := ((ih b).1 h.2).1; have h1 := h.1
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact Nat.le_trans (this x hx) h1
    · intro h; exact ⟨h.1 b (by simp), h.2⟩
theorem iso (m : MqMsg) (l : List MqMsg) (h : SortedDescPrio l) : SortedDescPrio (insertByPrio m l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    simp only [insertByPrio]; split
    · exact ⟨by omega, h⟩
    · rw [sc] at h ⊢; refine ⟨?_, ih h.2⟩
      intro x hx; rcases (im _ _ _).1 hx with rfl | hx
      · omega
      · exact h.1 x hx
theorem ub (M : Nat) (l : List MqMsg) (h : ∀ m ∈ l, m.prio < MQ_PRIO_MAX ∧ m.size ≤ M) : sumSizes l ≤ l.length * M := by
  induction l with
  | nil => simp [sumSizes]
  | cons a t ih =>
    have := ih (fun m hm => h m (List.mem_cons_of_mem _ hm)); have := (h a (by simp)).2
    simp only [sumSizes, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
theorem mm (x : Nat) (l : List Nat) (h : memNat x l = false) : x ∉ l := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [memNat] at h; split at h <;> simp_all
theorem step_ok (s : MqState) (op : MqOp) (h : ValidMq s) : ValidMq (stepMq s op) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases op with
  | send mid prio size =>
    simp only [stepMq]; split
    · exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · rename_i hc; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Bool.not_eq_true] at hc
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
      have hl := il { mid := mid, prio := prio, size := size } s.msgs
      have hu := ub s.maxMsgSize _ h6
      have hm : (s.msgs.length + 1) * s.maxMsgSize ≤ s.maxMsg * s.maxMsgSize := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      refine ⟨ip _ _ h1 (mm _ _ c4), iso _ _ h2, ?_, ?_, ?_, ?_, ?_⟩
      · show (insertByPrio _ _).length ≤ s.maxMsg; omega
      · show s.usedBytes + size = sumSizes (insertByPrio _ _); rw [hl.2]; dsimp only; omega
      · show s.usedBytes + size ≤ s.maxMsg * s.maxMsgSize; omega
      · intro m hm; rcases (im _ _ _).1 hm with rfl | hm
        · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · exact h6 m hm
      · show (insertByPrio _ _).length + s.recvTotal = s.sentTotal + 1; omega
  | recv =>
    simp only [stepMq]; split
    · exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · rename_i m r e
      rw [e] at h1 h2 h3 h4 h6 h7
      simp only [sumSizes, List.length_cons] at h3 h4 h7
      refine ⟨h1.2, ((sc _ _).1 h2).2, ?_, ?_, ?_, fun x hx => h6 x (List.mem_cons_of_mem _ hx), ?_⟩ <;> dsimp only <;> omega
  | registerNotify pid => simp only [stepMq]; split <;> exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  | unregisterNotify pid => simp only [stepMq]; split <;> exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
--nohint im
--nohint il
--nohint ip
--nohint sc
--nohint iso
--nohint ub
--nohint mm


theorem run_ok (ops : List MqOp) : ∀ s, ValidMq s → ValidMq (runMq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxMsg maxMsgSize : Nat) : ValidMq (initMq maxMsg maxMsgSize) := by
  first | (simp [ValidMq, initMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]; done) | grind [ValidMq, initMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add] | (simp [ValidMq, initMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]; omega)
theorem reach_ok (maxMsg maxMsgSize : Nat) (ops : List MqOp) : ValidMq (runMq (initMq maxMsg maxMsgSize) ops) := run_ok ops _ (init_ok maxMsg maxMsgSize)
grind_pattern reach_ok => runMq (initMq maxMsg maxMsgSize) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMq, initMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]; done) | grind [ValidMq, initMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add] | (simp [ValidMq, initMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]; omega))
  · (simp_all [MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, initMq, stepMq, runMq, ValidMq, mqWitnessTrace, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]; done)
  · (simp_all [MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, initMq, stepMq, runMq, ValidMq, mqWitnessTrace, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]; done)
  · grind [ValidMq, stepMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]
  · (simp_all [MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, initMq, stepMq, runMq, ValidMq, mqWitnessTrace, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]; done)
  · grind [ValidMq, stepMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]
  · grind [ValidMq, stepMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]
  · grind [ValidMq, stepMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]
  · grind [ValidMq, stepMq, MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [MQ_PRIO_MAX, NoDupNat, memNat, sumSizes, insertByPrio, SortedDescPrio, memNat_iff, memNat_f, memNat_app, sumSizes_append, NoDupNat_append, insertByPrio_ins_len, insertByPrio_ins, sumSizes_insertByPrio, NoDupNat_app, NoDupNat_cat, SortedDescPrio_so, SortedDescPrio_st, SortedDescPrio_sa, insertByPrio_mem, insertByPrio_SortedDescPrio_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumSizes_app_add]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
