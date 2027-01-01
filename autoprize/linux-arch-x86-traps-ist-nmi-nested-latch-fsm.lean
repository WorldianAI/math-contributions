/-
  AutoPrize (autoprize.org), problem linux-arch-x86-traps-ist-nmi-nested-latch-fsm
  Accepted 2026-12-31, proof id 59735, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memStack_iff (k : StackKind) (l : List StackKind) : memStack k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memStack] | grind (splits := 20) [memStack, Option.isSome]
theorem memStack_gx (k : StackKind) (l : List StackKind) : memStack k l = true ↔ ∃ x ∈ l, ((x == k)) := by
  induction l <;> first | grind [memStack] | grind (splits := 20) [memStack, Option.isSome]
theorem memStack_app_or (k : StackKind) (l m : List StackKind) : memStack k (l ++ m) = (memStack k l || memStack k m) := by
  induction l <;> first | grind [memStack] | grind (splits := 20) [memStack, Option.isSome]
--w87
--nostep
def LK : List StackKind → Prop
  | [] => True
  | [x] => x = .kernelStack
  | x :: y :: r => x ≠ .kernelStack ∧ LK (y :: r)
theorem mk (k : StackKind) (l : List StackKind) : memStack k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [memStack]
  | cons a t ih => simp only [memStack, Bool.or_eq_true, ih, beq_iff_eq, List.mem_cons]; exact or_congr eq_comm Iff.rfl
theorem sj (s : X86TrapState) (o : X86TrapOp) (h : ValidX86Trap s ∧ LK s.istFrameStack) : ValidX86Trap (stepX86Trap s o) ∧ LK (stepX86Trap s o).istFrameStack := by
  obtain ⟨h, k⟩ := h
  cases o with
  | enterIst v => cases v <;> cases q : s.istFrameStack <;> cases a : s.activeStack <;> cases n : s.nmiState <;> grind [ValidX86Trap, stepX86Trap, noDupStacks, mk, memStack, istVecStack, LK, nmiPending]
  | enterPageFault => grind [ValidX86Trap, stepX86Trap, noDupStacks, memStack, istVecStack, LK, nmiPending]
  | exitPageFault => grind [ValidX86Trap, stepX86Trap, noDupStacks, memStack, istVecStack, LK, nmiPending]
  | exitIst => cases q : s.istFrameStack with
               | nil => grind [ValidX86Trap, stepX86Trap, noDupStacks, LK, nmiPending]
               | cons a t => cases t <;> grind [ValidX86Trap, stepX86Trap, noDupStacks, LK, nmiPending]
  | raiseNmi => cases q : s.istFrameStack <;> cases n : s.nmiState <;> grind [ValidX86Trap, stepX86Trap, noDupStacks, LK, nmiPending]
  | completeNmiBody => cases n : s.nmiState <;> cases q : s.istFrameStack with
               | nil => grind [ValidX86Trap, stepX86Trap, noDupStacks, LK, nmiPending]
               | cons a t => cases t <;> grind [ValidX86Trap, stepX86Trap, noDupStacks, LK, nmiPending]
theorem rj (ops : List X86TrapOp) : ∀ s, ValidX86Trap s ∧ LK s.istFrameStack → ValidX86Trap (runX86Trap s ops) := by
  induction ops with
  | nil => intro s h; exact h.1
  | cons a t ih => intro s h; exact ih _ (sj s a h)
--nohint mk
--nohint sj
--nohint rj


theorem run_ok (ops : List X86TrapOp) (s : X86TrapState) (h : ValidX86Trap s) (hf : False) : ValidX86Trap (runX86Trap s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · refine rj _ _ ⟨?_, by simp [initX86Trap, LK]⟩
    simp [initX86Trap, ValidX86Trap, noDupStacks, nmiPending]
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
  · (simp_all [istVecStack, nmiPending, memStack, noDupStacks, initX86Trap, stepX86Trap, runX86Trap, ValidX86Trap, x86TrapWitnessTrace, memStack_iff, memStack_gx, memStack_app_or]; done)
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
