/-
  AutoPrize (autoprize.org), problem linux-arch-riscv-asid-rollover-pin-sfence-fsm
  Accepted 2026-12-31, proof id 59805, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem asidNoDup_append (l : List Nat) (a : Nat) (h : asidNoDup l) (h2 : a ∉ l) : asidNoDup (l ++ [a]) := by
  induction l <;> first | grind [asidNoDup] | grind (splits := 20) [asidNoDup, Option.isSome]
theorem asidNoDup_app (l : List Nat) (m : List Nat) (h : asidNoDup (l ++ m)) : asidNoDup l := by
  induction l <;> first | grind [asidNoDup] | grind (splits := 20) [asidNoDup, Option.isSome]
theorem asidNoDup_cat (l m : List Nat) : asidNoDup (l ++ m) ↔ asidNoDup l ∧ asidNoDup m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [asidNoDup] | grind (splits := 20) [asidNoDup, Option.isSome]
theorem asidNoDup_nap (l m : List Nat) : asidNoDup (l ++ m) ↔ asidNoDup l ∧ asidNoDup m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [asidNoDup] | grind (splits := 20) [asidNoDup, Option.isSome]
theorem asidNoDup_nfi (p : Nat → Bool) (l : List Nat) (h : asidNoDup l) : asidNoDup (l.filter p) := by
  induction l <;> first | grind [asidNoDup, List.mem_filter, List.filter_cons] | grind (splits := 20) [asidNoDup, List.mem_filter, List.filter_cons, Option.isSome]
theorem asidNoDup_ner (x : Nat) (l : List Nat) (h : asidNoDup l) : asidNoDup (l.erase x) := by
  induction l <;> first | grind [asidNoDup, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [asidNoDup, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem asidNoDup_nfl (k : Nat) (l : List Nat) (h : asidNoDup l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [asidNoDup, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [asidNoDup, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem asidNoDup_n_hh (l : List Nat) : (asidNoDup l) ↔ l.Nodup := by
  induction l with
  | nil => simp [asidNoDup]
  | cons a0 t ih => first | (simp only [asidNoDup, List.nodup_cons, ih]; done) | grind [asidNoDup, List.nodup_cons]
--w133
theorem fa (u : List Nat) : ∀ m k a, findFreeAux k m u = some a → k ≤ a ∧ a < k + m ∧ a ∉ u := by
  intro m; induction m with
  | zero => intro k a h; simp [findFreeAux] at h
  | succ m ih => intro k a h; simp only [findFreeAux] at h; split at h
                 · rename_i c; cases h; simp at c; exact ⟨Nat.le_refl _, by omega, c⟩
                 · have q := ih _ _ h; exact ⟨by omega, by omega, q.2.2⟩
theorem v1 (s : RiscvAsidState) (a : Nat) (h : ValidRiscvAsid s) (e : findFreeAsid s.numAsids s.allocated = some a) : ValidRiscvAsid { s with cpu0Asid := a, cpu0Gen := s.curGen, allocated := a :: s.allocated, asidsAssigned := s.asidsAssigned + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; have q := fa _ _ _ _ e
  refine ⟨b1, b2, ⟨q.2.2, b3⟩, fun x hx => (List.mem_cons.1 hx).elim (fun g => by dsimp only; omega) (b4 x), fun g => by dsimp only at g; omega, b6, fun _ => ⟨by simp, rfl⟩, fun g => ⟨by simp [(b8 g).1], (b8 g).2⟩, fun _ g w => q.2.2 ?_⟩
  dsimp only at w g; rw [w]; exact (b8 g).1
theorem v2 (s : RiscvAsidState) (a : Nat) (h : ValidRiscvAsid s) (e : findFreeAsid s.numAsids s.allocated = some a) : ValidRiscvAsid { s with cpu1Asid := a, cpu1Gen := s.curGen, allocated := a :: s.allocated, asidsAssigned := s.asidsAssigned + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; have q := fa _ _ _ _ e
  refine ⟨b1, b2, ⟨q.2.2, b3⟩, fun x hx => (List.mem_cons.1 hx).elim (fun g => by dsimp only; omega) (b4 x), b5, fun g => by dsimp only at g; omega, fun g => ⟨by simp [(b7 g).1], (b7 g).2⟩, fun _ => ⟨by simp, rfl⟩, fun g _ w => q.2.2 ?_⟩
  dsimp only at w g; rw [← w]; exact (b7 g).1
--stepalt have q := v1 s _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ hv0 (by assumption); first | exact q.1 | exact q.2

--nohint fa
--nohint v1
--nohint v2
--genstep
theorem step_ok (s : RiscvAsidState) (op : RiscvAsidOp) (h : ValidRiscvAsid s) : ValidRiscvAsid (stepRiscvAsid s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ hv0 (by assumption)) | (exact v2 s _ hv0 (by assumption)) | (simp only [ValidRiscvAsid] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [asidNoDup, findFreeAux, findFreeAsid] | simp_all [asidNoDup, findFreeAux, findFreeAsid] | skip)
--endgenstep


theorem run_ok (ops : List RiscvAsidOp) : ∀ s, ValidRiscvAsid s → ValidRiscvAsid (runRiscvAsid s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (spaceSize : Nat) : ValidRiscvAsid (initRiscvAsid spaceSize) := by
  first | (simp [ValidRiscvAsid, initRiscvAsid, asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; done) | grind [ValidRiscvAsid, initRiscvAsid, asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl] | (simp [ValidRiscvAsid, initRiscvAsid, asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; omega)
theorem reach_ok (spaceSize : Nat) (ops : List RiscvAsidOp) : ValidRiscvAsid (runRiscvAsid (initRiscvAsid spaceSize) ops) := run_ok ops _ (init_ok spaceSize)
grind_pattern reach_ok => runRiscvAsid (initRiscvAsid spaceSize) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRiscvAsid, initRiscvAsid, asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; done) | grind [ValidRiscvAsid, initRiscvAsid, asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl] | (simp [ValidRiscvAsid, initRiscvAsid, asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | rfl | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | rfl | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | rfl | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | rfl | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | rfl | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | rfl | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvAsid]) <;> (repeat' split) <;> first | rfl | grind [asidNoDup, findFreeAux, findFreeAsid, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]))
  · (simp_all [asidNoDup, findFreeAux, findFreeAsid, initRiscvAsid, stepRiscvAsid, runRiscvAsid, ValidRiscvAsid, riscvAsidWitnessTrace, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; done)
  · (simp_all [asidNoDup, findFreeAux, findFreeAsid, initRiscvAsid, stepRiscvAsid, runRiscvAsid, ValidRiscvAsid, riscvAsidWitnessTrace, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; done)
  · (simp_all [asidNoDup, findFreeAux, findFreeAsid, initRiscvAsid, stepRiscvAsid, runRiscvAsid, ValidRiscvAsid, riscvAsidWitnessTrace, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; done)
  · (simp_all [asidNoDup, findFreeAux, findFreeAsid, initRiscvAsid, stepRiscvAsid, runRiscvAsid, ValidRiscvAsid, riscvAsidWitnessTrace, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; done)
  · (simp_all [asidNoDup, findFreeAux, findFreeAsid, initRiscvAsid, stepRiscvAsid, runRiscvAsid, ValidRiscvAsid, riscvAsidWitnessTrace, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; done)
  · (simp_all [asidNoDup, findFreeAux, findFreeAsid, initRiscvAsid, stepRiscvAsid, runRiscvAsid, ValidRiscvAsid, riscvAsidWitnessTrace, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; done)
  · (simp_all [asidNoDup, findFreeAux, findFreeAsid, initRiscvAsid, stepRiscvAsid, runRiscvAsid, ValidRiscvAsid, riscvAsidWitnessTrace, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; done)
  · (simp_all [asidNoDup, findFreeAux, findFreeAsid, initRiscvAsid, stepRiscvAsid, runRiscvAsid, ValidRiscvAsid, riscvAsidWitnessTrace, asidNoDup_append, asidNoDup_app, asidNoDup_cat, asidNoDup_nap, asidNoDup_nfi, asidNoDup_ner, asidNoDup_nfl]; done)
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
