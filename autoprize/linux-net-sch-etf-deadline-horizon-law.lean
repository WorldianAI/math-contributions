/-
  AutoPrize (autoprize.org), problem linux-net-sch-etf-deadline-horizon-law
  Accepted 2026-12-31, proof id 59673, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NonDecreasing_so (a : Nat) (l : List Nat) : NonDecreasing (a :: l) ↔ (∀ x ∈ l, a ≤ x) ∧ NonDecreasing l := by
  induction l generalizing a <;> first | grind [NonDecreasing] | grind (splits := 20) [NonDecreasing, Option.isSome]
theorem NonDecreasing_st (a : Nat) (l : List Nat) (h : NonDecreasing (a :: l)) : NonDecreasing l := by
  induction l <;> first | grind [NonDecreasing] | grind (splits := 20) [NonDecreasing, Option.isSome]
theorem NonDecreasing_sa (b : Nat) (l : List Nat) (h : NonDecreasing l) (h2 : ∀ x ∈ l, x ≤ b) : NonDecreasing (l ++ [b]) := by
  induction l <;> first | grind [NonDecreasing, NonDecreasing_so] | grind (splits := 20) [NonDecreasing, NonDecreasing_so, Option.isSome]
theorem hm (a b : Nat) (h : EtfHeap) (hab : a ≤ b) : HeapLe b h → HeapLe a h := by
  induction h with
  | empty => intro _; trivial
  | node p l r i1 i2 => intro h; exact ⟨Nat.le_trans hab h.1, i1 h.2.1, i2 h.2.2⟩
theorem hg (t : Nat) : ∀ f h1 h2, HeapLe t h1 → HeapLe t h2 → HeapLe t (heapMergeGo f h1 h2) := by
  intro f
  induction f with
  | zero => intro h1 h2 a _; simpa [heapMergeGo] using a
  | succ f ih =>
    intro h1 h2 a b
    cases h1 with
    | empty => simpa [heapMergeGo] using b
    | node p1 l1 r1 =>
      cases h2 with
      | empty => simpa [heapMergeGo] using a
      | node p2 l2 r2 =>
        simp only [heapMergeGo]; split
        · exact ⟨a.1, ih _ _ a.2.2 b, a.2.1⟩
        · exact ⟨b.1, ih _ _ b.2.2 a, b.2.1⟩
theorem mg : ∀ f h1 h2, IsMinHeap h1 → IsMinHeap h2 → IsMinHeap (heapMergeGo f h1 h2) := by
  intro f
  induction f with
  | zero => intro h1 h2 a _; simpa [heapMergeGo] using a
  | succ f ih =>
    intro h1 h2 a b
    cases h1 with
    | empty => simpa [heapMergeGo] using b
    | node p1 l1 r1 =>
      cases h2 with
      | empty => simpa [heapMergeGo] using a
      | node p2 l2 r2 =>
        simp only [heapMergeGo]; split
        · rename_i hc
          exact ⟨hg _ _ _ _ a.2.1 ⟨hc, hm _ _ _ hc b.1, hm _ _ _ hc b.2.1⟩, a.1, ih _ _ a.2.2.2 b, a.2.2.1⟩
        · rename_i hc
          have hc : p2.txtime ≤ p1.txtime := by omega
          exact ⟨hg _ _ _ _ b.2.1 ⟨hc, hm _ _ _ hc a.1, hm _ _ _ hc a.2.1⟩, b.1, ih _ _ b.2.2.2 a, b.2.2.1⟩
theorem in1 (p : EtfPkt) (h : EtfHeap) (a : IsMinHeap h) : IsMinHeap (heapInsert p h) := mg _ _ _ ⟨trivial, trivial, trivial, trivial⟩ a
theorem in2 (t : Nat) (p : EtfPkt) (h : EtfHeap) (a : HeapLe t h) (b : t ≤ p.txtime) : HeapLe t (heapInsert p h) := hg _ _ _ _ ⟨b, trivial, trivial⟩ a
theorem po (t : Nat) (h h' : EtfHeap) (p : EtfPkt) (a : IsMinHeap h) (b : HeapLe t h) (e : heapPopMin h = some (p, h')) : IsMinHeap h' ∧ HeapLe t h' ∧ HeapLe p.txtime h' ∧ t ≤ p.txtime := by
  cases h with
  | empty => simp [heapPopMin] at e
  | node q l r =>
    simp only [heapPopMin, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨mg _ _ _ a.2.2.1 a.2.2.2, hg _ _ _ _ b.2.1 b.2.2, hg _ _ _ _ a.1 a.2.1, b.1⟩
theorem nda (x : Nat) (l : List Nat) (h : NonDecreasing l) (h2 : ∀ y ∈ l, y ≤ x) : NonDecreasing (l ++ [x]) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => exact ⟨h2 a (by simp), trivial⟩
    | cons b r => exact ⟨h.1, ih h.2 (fun y hy => h2 y (List.mem_cons_of_mem _ hy))⟩
theorem step_ok (s : EtfState) (op : EtfOp) (h : ValidEtf s) : ValidEtf (stepEtf s op) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases op with
  | enqueue p =>
    simp only [stepEtf]; split
    · exact ⟨h1, h2, h3, h4⟩
    · rename_i hc; simp at hc
      exact ⟨in1 _ _ h1, in2 _ _ _ h2 hc.2, h3, h4⟩
  | advanceClock dt => exact ⟨h1, h2, h3, h4⟩
  | dequeue =>
    simp only [stepEtf]; split
    · exact ⟨h1, h2, h3, h4⟩
    · rename_i p h' e
      have hp := po _ _ _ _ h1 h2 e
      split
      · exact ⟨hp.1, hp.2.1, h3, h4⟩
      · refine ⟨hp.1, hp.2.2.1, ?_, ?_⟩
        · show NonDecreasing ((s.dequeued ++ [p]).map (·.txtime))
          rw [List.map_append]
          refine nda _ _ h3 ?_
          intro y hy; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
          exact Nat.le_trans (h4 q hq) hp.2.2.2
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · exact Nat.le_trans (h4 q hq) hp.2.2.2
          · simp at hq; subst hq; exact Nat.le_refl _
--nohint hm
--nohint hg
--nohint mg
--nohint in1
--nohint in2
--nohint po
--nohint nda


theorem run_ok (ops : List EtfOp) : ∀ s, ValidEtf s → ValidEtf (runEtf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (delta : Nat) : ValidEtf (initEtf delta) := by
  first | (simp [ValidEtf, initEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; done) | grind [ValidEtf, initEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa] | (simp [ValidEtf, initEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; omega)
theorem reach_ok (delta : Nat) (ops : List EtfOp) : ValidEtf (runEtf (initEtf delta) ops) := run_ok ops _ (init_ok delta)
grind_pattern reach_ok => runEtf (initEtf delta) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEtf, initEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; done) | grind [ValidEtf, initEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa] | (simp [ValidEtf, initEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; omega))
  · exact mg _ _ _ ‹_› ‹_›
  · (simp_all [heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, initEtf, stepEtf, runEtf, ValidEtf, wEtfOps, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; done)
  · (simp_all [heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, initEtf, stepEtf, runEtf, ValidEtf, wEtfOps, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; done)
  · (simp_all [heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, initEtf, stepEtf, runEtf, ValidEtf, wEtfOps, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; done)
  · (simp_all [heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, initEtf, stepEtf, runEtf, ValidEtf, wEtfOps, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; done)
  · (simp_all [heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, initEtf, stepEtf, runEtf, ValidEtf, wEtfOps, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; done)
  · ((try simp only [stepEtf]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidEtf, stepEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa])
  · grind [ValidEtf, stepEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]
  · (with_reducible apply run_ok; first | (simp [ValidEtf, initEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; done) | grind [ValidEtf, initEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa] | (simp [ValidEtf, initEtf, heapSize, heapMergeGo, heapMerge, heapInsert, heapPopMin, HeapLe, IsMinHeap, NonDecreasing, NonDecreasing_so, NonDecreasing_st, NonDecreasing_sa]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
