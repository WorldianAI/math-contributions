/-
  AutoPrize (autoprize.org), problem linux-bpf-map-in-map-outer-slot-ref-fsm
  Accepted 2026-12-31, proof id 60184, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
--auto
theorem sl (l : List (Option Nat)) : ∀ i v, (setSlot l i v).length = l.length := by
  induction l with
  | nil => intro i v; rfl
  | cons a t ih => intro i v; cases i with
    | zero => rfl
    | succ i => simp only [setSlot, List.length_cons, ih]
theorem gs (l : List (Option Nat)) : ∀ i v, i < l.length → getSlot (setSlot l i v) i = v := by
  induction l with
  | nil => intro i v h; cases h
  | cons a t ih => intro i v h; cases i with
    | zero => rfl
    | succ i => exact ih i v (Nat.lt_of_succ_lt_succ h)
theorem cn (l : List (Option Nat)) : ∀ i x, i < l.length → getSlot l i = none → countOccupied (setSlot l i (some x)) = countOccupied l + 1 := by
  induction l with
  | nil => intro i v h; cases h
  | cons a t ih => intro i x h g; cases i with
    | zero => have g : a = none := g
              subst g; simp only [setSlot, countOccupied]; omega
    | succ i => have := ih i x (Nat.lt_of_succ_lt_succ h) g; cases a <;> simp only [setSlot, countOccupied] <;> omega
theorem cs (l : List (Option Nat)) (c x : Nat) : ∀ i, getSlot l i = some c → countOccupied (setSlot l i (some x)) = countOccupied l ∧ countOccupied (setSlot l i none) + 1 = countOccupied l := by
  induction l with
  | nil => intro i g; cases g
  | cons a t ih => intro i g; cases i with
    | zero => have g : a = some c := g
              subst g; simp only [setSlot, countOccupied]; exact ⟨trivial, by omega⟩
    | succ i => have := ih i g; cases a <;> simp only [setSlot, countOccupied] <;> omega
theorem cl (l : List (Option Nat)) : countOccupied l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => cases a <;> simp only [countOccupied, List.length_cons] <;> omega
theorem cr (n : Nat) : countOccupied (List.replicate n none) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih
--nohint sl
--nohint gs
--nohint cn
--nohint cs
--nohint cl
--nohint cr

set_option maxHeartbeats 0 in
theorem step_ok (s : OuterMapState) (op : OuterMapOp) (h : ValidOuterMap s) : ValidOuterMap (stepOuterMap s op) := by
  simp only [ValidOuterMap] at h
  cases op <;> (try simp only [stepOuterMap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidOuterMap]); (repeat' apply And.intro)))
  · omega
  · omega
  · exact (sl _ _ _).trans h.2.2.1
  · rename_i i x _ _ _ _ c _ _ g; have := cn s.slots i x (by have := h.2.2.1; omega) g; have := h.2.2.2.1; omega
  · rename_i i x _ _ _ _ c _ _ g; have a := cn s.slots i x (by have := h.2.2.1; omega) g; have b := cl (setSlot s.slots i (some x)); rw [sl] at b; have := h.2.2.2.1; have := h.2.2.1; omega
  · omega
  · grind [getSlot]
  · omega
  · omega
  · exact (sl _ _ _).trans h.2.2.1
  · rename_i g; exact h.2.2.2.1.trans (cs _ _ _ _ g).1.symm
  · omega
  · omega
  · grind [getSlot]
  · omega
  · omega
  · exact (sl _ _ _).trans h.2.2.1
  · rename_i g; have := (cs _ _ 0 _ g).2; have := h.2.2.2.1; omega
  · omega
  · rename_i g; have := (cs _ _ 0 _ g).2; have := h.2.2.2.1; have := h.2.2.2.2.2.1; omega
  · grind [getSlot]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
theorem run_ok (ops : List OuterMapOp) : ∀ s, ValidOuterMap s → ValidOuterMap (runOuterMap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ⟨by simp only [initOuterMap]; omega, by simp only [initOuterMap]; omega, List.length_replicate, (cr _).symm, Nat.zero_le _, rfl, fun z => (by cases z)⟩
  · exact sl _ _ _
  · exact gs _ _ _ (by assumption)
  · exact cn _ _ _ (by assumption) (by assumption)
  · exact (cs _ _ _ _ (by assumption)).1
  · exact (cs _ _ 0 _ (by assumption)).2
  · grind [ValidOuterMap, stepOuterMap, getSlot, setSlot, countOccupied]
  · grind [ValidOuterMap, stepOuterMap, getSlot, setSlot, countOccupied]
  · grind [ValidOuterMap, stepOuterMap, getSlot, setSlot, countOccupied]
  · rename_i s i o n h p l g; have e : (stepOuterMap s (.updateSlot i n s.metaKeySize s.metaValSize s.metaMaxEntries)).slots = setSlot s.slots i (some n) := by
      simp [stepOuterMap, p, Nat.not_le.2 l, g]
    rw [e]; exact gs _ _ _ (by rw [h.2.2.1]; exact l)
  · grind [ValidOuterMap, stepOuterMap, getSlot, setSlot, countOccupied]
  · grind [ValidOuterMap, stepOuterMap, getSlot, setSlot, countOccupied]
  · grind [ValidOuterMap, stepOuterMap, getSlot, setSlot, countOccupied]
  · grind [ValidOuterMap, stepOuterMap, getSlot, setSlot, countOccupied]
  · (simp_all [getSlot, setSlot, countOccupied, initOuterMap, stepOuterMap, runOuterMap, ValidOuterMap, outerMapWitnessOps]; done)
  · (simp_all [getSlot, setSlot, countOccupied, initOuterMap, stepOuterMap, runOuterMap, ValidOuterMap, outerMapWitnessOps]; done)
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runOuterMap, getSlot, setSlot, countOccupied]
       | cons op t ih =>
         simp only [runOuterMap] at *
         have h1 := ih (stepOuterMap s op)
         cases op <;> simp only [stepOuterMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidOuterMap, getSlot, setSlot, countOccupied])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runOuterMap, getSlot, setSlot, countOccupied]
       | cons op t ih =>
         simp only [runOuterMap] at *
         have h1 := ih (stepOuterMap s op)
         cases op <;> simp only [stepOuterMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidOuterMap, getSlot, setSlot, countOccupied])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runOuterMap, getSlot, setSlot, countOccupied]
       | cons op t ih =>
         simp only [runOuterMap] at *
         have h1 := ih (stepOuterMap s op)
         cases op <;> simp only [stepOuterMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidOuterMap, getSlot, setSlot, countOccupied])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
