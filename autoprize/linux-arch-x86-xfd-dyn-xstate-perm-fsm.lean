/-
  AutoPrize (autoprize.org), problem linux-arch-x86-xfd-dyn-xstate-perm-fsm
  Accepted 2026-12-30, proof id 59624, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem x1 (d g p m : Nat) (h2 : MaskSubset p g) : MaskSubset p (g ||| m &&& d) := by
  unfold MaskSubset at *
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun z => Nat.testBit z i) h2
  simp only [Nat.testBit_and, Nat.testBit_or] at *
  cases h : p.testBit i <;> simp_all
theorem x2 (d g m : Nat) (h2 : MaskSubset g d) : g ||| m &&& d ||| clearBits d (g ||| m &&& d) = d := by
  unfold MaskSubset clearBits at *
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun z => Nat.testBit z i) h2
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at *
  cases h : g.testBit i <;> cases h3 : d.testBit i <;> cases h4 : m.testBit i <;> simp_all
theorem mt (a b c : Nat) (h : MaskSubset a b) (h2 : MaskSubset b c) : MaskSubset a c := by
  unfold MaskSubset at *; rw [← h, Nat.and_assoc, h2]
theorem mo (a b : Nat) : MaskSubset a (a ||| b) := by
  unfold MaskSubset; apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or]; cases a.testBit i <;> simp
theorem mr (a : Nat) : MaskSubset a a := Nat.and_self a
theorem x3 (d g x m : Nat) (h : g ||| x = d) : MaskSubset (clearBits d (g ||| m &&& d)) x := by
  subst h; unfold MaskSubset clearBits; apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases g.testBit i <;> cases x.testBit i <;> cases m.testBit i <;> simp
theorem sg (s : XfdState) (op : XfdOp) : MaskSubset s.grantedPerm (stepXfd s op).grantedPerm ∧ MaskSubset s.guestPerm (stepXfd s op).guestPerm := by
  cases op <;> simp only [stepXfd] <;> (repeat' split) <;> exact ⟨by first | exact mr _ | exact mo _ _, by first | exact mr _ | exact mo _ _⟩
theorem rg (ops : List XfdOp) : ∀ s, MaskSubset s.grantedPerm (runXfd s ops).grantedPerm ∧ MaskSubset s.guestPerm (runXfd s ops).guestPerm := by
  induction ops with
  | nil => intro s; exact ⟨mr _, mr _⟩
  | cons a t ih => intro s; exact ⟨mt _ _ _ (sg s a).1 (ih _).1, mt _ _ _ (sg s a).2 (ih _).2⟩
theorem sx (s : XfdState) (op : XfdOp) (h : ValidXfd s) : MaskSubset (stepXfd s op).xfdMask s.xfdMask := by
  cases op <;> simp only [stepXfd] <;> (repeat' split) <;> first | exact mr _ | exact x3 _ _ _ _ h.2.2.2.2.2.1
--nohint mt
--nohint mo
--nohint mr
--nohint x3
--nohint sg
--nohint rg
--nohint sx

theorem step_ok (s : XfdState) (op : XfdOp) (h : ValidXfd s) : ValidXfd (stepXfd s op) := by
  simp only [ValidXfd] at h
  cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidXfd]); (repeat' apply And.intro) <;> first | omega | grind [ValidXfd, clearBits, MaskSubset, x1, x2] | grind (splits := 20) [ValidXfd, Option.isSome, clearBits, MaskSubset, x1, x2] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidXfd, clearBits, MaskSubset, x1, x2]) | ((skip) <;> grind [ValidXfd, Option.isSome, clearBits, MaskSubset, x1, x2]) | (simp_all [Option.isSome]; grind [clearBits, MaskSubset, x1, x2]) | grind (splits := 25) (ematch := 10) [ValidXfd, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, clearBits, MaskSubset, x1, x2]))
theorem run_ok (ops : List XfdOp) : ∀ s, ValidXfd s → ValidXfd (runXfd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (dm : Nat) : ValidXfd (initXfd dm) := by
  first | (simp [ValidXfd, initXfd, clearBits, MaskSubset, x1, x2]; done) | grind [ValidXfd, initXfd, clearBits, MaskSubset, x1, x2] | (simp [ValidXfd, initXfd, clearBits, MaskSubset, x1, x2]; omega)
theorem reach_ok (dm : Nat) (ops : List XfdOp) : ValidXfd (runXfd (initXfd dm) ops) := run_ok ops _ (init_ok dm)
grind_pattern reach_ok => runXfd (initXfd dm) ops

theorem rx (ops : List XfdOp) : ∀ s, ValidXfd s → MaskSubset (runXfd s ops).xfdMask s.xfdMask := by
  induction ops with
  | nil => intro s _; exact mr _
  | cons a t ih => intro s h; exact mt _ _ _ (ih _ (step_ok _ _ h)) (sx s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidXfd, initXfd, clearBits, MaskSubset, x1, x2]; done) | grind [ValidXfd, initXfd, clearBits, MaskSubset, x1, x2] | (simp [ValidXfd, initXfd, clearBits, MaskSubset, x1, x2]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset, x1, x2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset, x1, x2]))
  · exact (rg _ _).1
  · exact (rg _ _).2
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runXfd, clearBits, MaskSubset, x1, x2]
       | cons op t ih =>
         simp only [runXfd] at *
         have h1 := ih (stepXfd s op)
         cases op <;> simp only [stepXfd] at * <;> (repeat' split at *) <;> first | omega | grind [ValidXfd, clearBits, MaskSubset, x1, x2])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset, x1, x2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset, x1, x2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset, x1, x2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset, x1, x2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset, x1, x2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset, x1, x2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset, x1, x2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset, x1, x2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset, x1, x2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepXfd]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset, x1, x2]))
  · exact rx _ _ ‹_›
  · (simp_all [clearBits, MaskSubset, initXfd, stepXfd, runXfd, ValidXfd, xfdWitnessTrace, x1, x2]; done)
  · (simp_all [clearBits, MaskSubset, initXfd, stepXfd, runXfd, ValidXfd, xfdWitnessTrace, x1, x2]; done)
  · (simp_all [clearBits, MaskSubset, initXfd, stepXfd, runXfd, ValidXfd, xfdWitnessTrace, x1, x2]; done)
  · (simp_all [clearBits, MaskSubset, initXfd, stepXfd, runXfd, ValidXfd, xfdWitnessTrace, x1, x2]; done)
  · (simp_all [clearBits, MaskSubset, initXfd, stepXfd, runXfd, ValidXfd, xfdWitnessTrace, x1, x2]; done)
  · (simp_all [clearBits, MaskSubset, initXfd, stepXfd, runXfd, ValidXfd, xfdWitnessTrace, x1, x2]; done)
  · (simp_all [clearBits, MaskSubset, initXfd, stepXfd, runXfd, ValidXfd, xfdWitnessTrace, x1, x2]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
