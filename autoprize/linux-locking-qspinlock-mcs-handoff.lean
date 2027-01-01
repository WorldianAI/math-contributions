/-
  AutoPrize (autoprize.org), problem linux-locking-qspinlock-mcs-handoff
  Accepted 2026-12-31, proof id 59777, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNode_iff (k : McsNode) (l : List McsNode) : memNode k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNode] | grind (splits := 20) [memNode, Option.isSome]
theorem memNode_f (k : McsNode) (l : List McsNode) (h : memNode k l = false) : k ∉ l := by
  induction l <;> first | grind [memNode] | grind (splits := 20) [memNode, Option.isSome]
theorem memNode_app (k : McsNode) (l m : List McsNode) : memNode k (l ++ m) = (memNode k l || memNode k m) := by
  induction l <;> first | grind [memNode] | grind (splits := 20) [memNode, Option.isSome]
theorem memNode_app_or (x : McsNode) (l m : List McsNode) : memNode x (l ++ m) = (memNode x l || memNode x m) := by
  induction l <;> first | grind [memNode] | grind (splits := 20) [memNode, Option.isSome]
--w114
theorem ndi (l : List McsNode) : NoDupNode l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNode]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem ndp (x : McsNode) (l m : List McsNode) (p : m.Perm (x :: l)) (h : NoDupNode l) (hx : x ∉ l) : NoDupNode m := by
  rw [ndi, p.nodup_iff, List.nodup_cons, ← ndi]; exact ⟨hx, h⟩
--nohint ndi
--nohint ndp

theorem mm (k : McsNode) (l : List McsNode) : memNode k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [memNode]
  | cons a t ih => simp only [memNode]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, c]
theorem lt (n : McsNode) (l : List McsNode) : lastTailCode (l ++ [n]) = encodeTail n.cpu n.idx := by
  induction l with
  | nil => rfl
  | cons a t ih => cases t with
    | nil => rfl
    | cons b r => exact ih
theorem eq1 (s t : QspinState) (n : McsNode) (h1 : t.locked = s.locked) (h2 : t.pending = s.pending) (h3 : t.queue = s.queue ++ [n]) (h : NoDupNode (allNodes s)) (hm : ¬ memNode n (allNodes s) = true) : NoDupNode (allNodes t) := by
  refine ndp n (allNodes s) _ ?_ h (fun q => hm ((mm _ _).2 q))
  simp only [allNodes, h1, h2, h3, ← List.append_assoc]; exact List.perm_append_singleton _ _
--nohint lt
--nohint eq1
--stepalt exact eq1 s _ _ rfl rfl rfl h.1 (by simp_all)
--stepalt exact (lt ⟨_, _⟩ _).symm
--stepalt rw [lt]


theorem step_ok (s : QspinState) (op : QspinOp) (h : ValidQspin s) : ValidQspin (stepQspin s op) := by
  simp only [ValidQspin] at h
  cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidQspin]); (repeat' apply And.intro) <;> first | omega | (exact eq1 s _ _ rfl rfl rfl h.1 (by simp_all)) | (exact (lt ⟨_, _⟩ _).symm) | (rw [lt]) | grind [ValidQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm] | grind (splits := 20) [ValidQspin, Option.isSome, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm] | (simp_all; done) | ((cases hq0 : s.locked <;> cases hq1 : s.pending) <;> simp_all [Option.isSome] <;> grind [ValidQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]) | ((cases hq0 : s.locked <;> cases hq1 : s.pending) <;> grind [ValidQspin, Option.isSome, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]) | (simp_all [Option.isSome]; grind [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]) | grind (splits := 25) (ematch := 10) [ValidQspin, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]))
theorem run_ok (ops : List QspinOp) : ∀ s, ValidQspin s → ValidQspin (runQspin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidQspin (initQspin ) := by
  first | (simp [ValidQspin, initQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]; done) | grind [ValidQspin, initQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm] | (simp [ValidQspin, initQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]; omega)
theorem reach_ok  (ops : List QspinOp) : ValidQspin (runQspin (initQspin ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runQspin (initQspin ) ops

theorem lp (l : List McsNode) (h : l ≠ []) : lastTailCode l ≠ 0 := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih => cases t with
    | nil => simp only [lastTailCode, encodeTail]; omega
    | cons b r => exact ih (by simp)
--nohint lp

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [ValidQspin, stepQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]
  · grind [ValidQspin, stepQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]
  · (with_reducible apply run_ok; first | (simp [ValidQspin, initQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]; done) | grind [ValidQspin, initQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm] | (simp [ValidQspin, initQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]; omega))
  · (simp_all [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, initQspin, stepQspin, runQspin, ValidQspin, qspinWitnessTrace, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]; done)
  · (simp_all [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, initQspin, stepQspin, runQspin, ValidQspin, qspinWitnessTrace, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]; done)
  · (simp_all [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, initQspin, stepQspin, runQspin, ValidQspin, qspinWitnessTrace, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]; done)
  · (simp_all [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, initQspin, stepQspin, runQspin, ValidQspin, qspinWitnessTrace, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]; done)
  · (simp_all [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, initQspin, stepQspin, runQspin, ValidQspin, qspinWitnessTrace, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]; done)
  · ((try simp only [stepQspin]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidQspin, stepQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm])
  · ((try simp only [stepQspin]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidQspin, stepQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm])
  · rename_i a s h r hv h1 h2 h3
    have t := hv.2.2.2.1; rw [h3] at t
    cases r with
    | nil => simp [stepQspin, h1, h2, h3]
    | cons b r => have := lp (h :: b :: r) (by simp); simp [stepQspin, h1, h2, h3, t, this]
  · ((try simp only [stepQspin]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidQspin, stepQspin, encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQspin]) <;> (repeat' split) <;> first | rfl | grind [encodeTail, decodeTail, NoDupNode, memNode, lastTailCode, allNodes, memNode_iff, memNode_f, memNode_app, memNode_app_or, mm]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
