/-
  AutoPrize (autoprize.org), problem linux-arch-x86-kvm-tdp-mmu-root-zap-fsm
  Accepted 2026-12-31, proof id 59743, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--w90
theorem ln (g v : Nat) (l : List (Nat × Nat)) (h : (g, v) ∈ l) : l.length = (removeGpa g l).length + 1 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    obtain ⟨k, w⟩ := a; simp only [removeGpa]; split
    · rfl
    · rename_i c; rcases List.mem_cons.1 h with q | q
      · cases q; simp at c
      · simp only [List.length_cons, ← ih q]
theorem mr (g : Nat) (l : List (Nat × Nat)) : ∀ x ∈ removeGpa g l, x ∈ l := by
  induction l with
  | nil => simp [removeGpa]
  | cons a t ih => obtain ⟨k, w⟩ := a; intro x hx; simp only [removeGpa] at hx; split at hx <;> grind
theorem uk (g : Nat) (l : List (Nat × Nat)) (h : uniqueKeys l) : uniqueKeys (removeGpa g l) := by
  induction l with
  | nil => exact h
  | cons a t ih => obtain ⟨k, w⟩ := a; simp only [removeGpa]; split
                   · exact h.2
                   · exact ⟨fun p hp => h.1 p (mr _ _ p hp), ih h.2⟩
theorem uv (g : Nat) (l : List (Nat × Nat)) (h : uniqueVals l) : uniqueVals (removeGpa g l) := by
  induction l with
  | nil => exact h
  | cons a t ih => obtain ⟨k, w⟩ := a; simp only [removeGpa]; split
                   · exact h.2
                   · exact ⟨fun p hp => h.1 p (mr _ _ p hp), ih h.2⟩

theorem step_ok (s : TdpState) (op : TdpOp) (h : ValidTdp s) : ValidTdp (stepTdp s op) := by
  simp only [ValidTdp] at h
  cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTdp]); (repeat' apply And.intro) <;> first | omega | grind [ValidTdp, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv] | grind (splits := 20) [ValidTdp, Option.isSome, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidTdp, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]) | ((skip) <;> grind [ValidTdp, Option.isSome, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]) | (simp_all [Option.isSome]; grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]) | grind (splits := 25) (ematch := 10) [ValidTdp, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]))
theorem run_ok (ops : List TdpOp) : ∀ s, ValidTdp s → ValidTdp (runTdp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTdp (initTdp ) := by
  first | (simp [ValidTdp, initTdp, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]; done) | grind [ValidTdp, initTdp, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv] | (simp [ValidTdp, initTdp, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]; omega)
theorem reach_ok  (ops : List TdpOp) : ValidTdp (runTdp (initTdp ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTdp (initTdp ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTdp, initTdp, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]; done) | grind [ValidTdp, initTdp, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv] | (simp [ValidTdp, initTdp, hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | rfl | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | rfl | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | rfl | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | rfl | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | rfl | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | rfl | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | rfl | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | rfl | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTdp]) <;> (repeat' split) <;> first | rfl | grind [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, ln, mr, uk, uv]))
  · (simp_all [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, initTdp, stepTdp, runTdp, ValidTdp, tdpWitnessTrace, ln, mr, uk, uv]; done)
  · (simp_all [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, initTdp, stepTdp, runTdp, ValidTdp, tdpWitnessTrace, ln, mr, uk, uv]; done)
  · (simp_all [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, initTdp, stepTdp, runTdp, ValidTdp, tdpWitnessTrace, ln, mr, uk, uv]; done)
  · (simp_all [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, initTdp, stepTdp, runTdp, ValidTdp, tdpWitnessTrace, ln, mr, uk, uv]; done)
  · (simp_all [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, initTdp, stepTdp, runTdp, ValidTdp, tdpWitnessTrace, ln, mr, uk, uv]; done)
  · (simp_all [hasGpa, hasHpa, removeGpa, uniqueKeys, uniqueVals, initTdp, stepTdp, runTdp, ValidTdp, tdpWitnessTrace, ln, mr, uk, uv]; done)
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
  · decide +kernel
