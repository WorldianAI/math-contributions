/-
  AutoPrize (autoprize.org), problem linux-locking-qspinlock-mcs-pending-fifo-handoff
  Accepted 2026-12-31, proof id 59794, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
--w125
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem nda (l : List Nat) (x : Nat) (h : NoDupNat l) (hx : x ∉ l) : NoDupNat (l ++ [x]) := by
  rw [ndi] at *; rw [List.nodup_append]; exact ⟨h, by simp, fun a ha b hb e => hx (by simp at hb; rw [← hb, ← e]; exact ha)⟩
theorem ad (s t : QslState) (c : Nat) (h : ValidQsl s) (hp : ¬ isParticipant c s = true) (e : participants t = participants s ++ [c]) (e2 : t.owner ≠ none) (e3 : t.unlockTotal = s.unlockTotal) (e4 : t.fastAcquireTotal + t.trylockOkTotal + t.pendingTakeTotal + t.mcsEnqueueTotal = s.fastAcquireTotal + s.trylockOkTotal + s.pendingTakeTotal + s.mcsEnqueueTotal + 1) : ValidQsl t := by
  refine ⟨by rw [e]; exact nda _ _ h.1 (by simpa [isParticipant] using hp), fun g => absurd g e2, ?_⟩
  have := h.2.2; rw [e, e3, e4, List.length_append, List.length_singleton]; omega
theorem sb (s t : QslState) (c : Nat) (h : ValidQsl s) (e : participants s = c :: participants t) (e2 : t.owner = none → t.pending = none ∧ t.mcsQueue = []) (e3 : t.unlockTotal = s.unlockTotal + 1) (e4 : t.fastAcquireTotal + t.trylockOkTotal + t.pendingTakeTotal + t.mcsEnqueueTotal = s.fastAcquireTotal + s.trylockOkTotal + s.pendingTakeTotal + s.mcsEnqueueTotal) : ValidQsl t := by
  have a := h.1; have b := h.2.2; rw [e] at a b; refine ⟨a.2, e2, ?_⟩; rw [e3, e4]; simp only [List.length_cons] at b; omega
theorem step_ok (s : QslState) (op : QslOp) (h : ValidQsl s) : ValidQsl (stepQsl s op) := by
  cases op with
  | lock c => simp only [stepQsl]; split
              · exact h
              · rename_i hp; split
                · rename_i o; have z := h.2.1 o; exact ad s _ c h hp (by simp [participants, optList, o, z.1, z.2]) (by simp) rfl (by dsimp only; omega)
                · rename_i x o; split
                  · rename_i a b; exact ad s _ c h hp (by simp [participants, optList, o, a, b]) (by simp [o]) rfl (by dsimp only; omega)
                  · exact ad s _ c h hp (by simp [participants]) (by simp [o]) rfl (by dsimp only; omega)
  | trylock c => simp only [stepQsl]; split
                 · exact h
                 · rename_i hp; split
                   · rename_i a b d; exact ad s _ c h hp (by simp [participants, optList, a, b, d]) (by simp) rfl (by dsimp only; omega)
                   · exact h
  | unlock c => simp only [stepQsl]; split
                · exact h
                · rename_i o; simp at o; split
                  · rename_i p e; exact sb s _ c h (by simp [participants, optList, o, e]) (by simp) rfl rfl
                  · rename_i e; split
                    · rename_i a r g; exact sb s _ c h (by simp [participants, optList, o, e, g]) (by simp) rfl rfl
                    · rename_i g; exact sb s _ c h (by simp [participants, optList, o, e, g]) (fun _ => ⟨e, g⟩) rfl rfl

--nohint ndi
--nohint nda
--nohint ad
--nohint sb
--nohint stp


theorem run_ok (ops : List QslOp) : ∀ s, ValidQsl s → ValidQsl (runQsl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidQsl (initQsl ) := by
  first | (simp [ValidQsl, initQsl, NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidQsl, initQsl, NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidQsl, initQsl, NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega)
theorem reach_ok  (ops : List QslOp) : ValidQsl (runQsl (initQsl ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runQsl (initQsl ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQsl, initQsl, NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidQsl, initQsl, NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidQsl, initQsl, NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega))
  · (simp_all [NoDupNat, optList, participants, isParticipant, initQsl, stepQsl, runQsl, ValidQsl, qslWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, optList, participants, isParticipant, initQsl, stepQsl, runQsl, ValidQsl, qslWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, optList, participants, isParticipant, initQsl, stepQsl, runQsl, ValidQsl, qslWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, optList, participants, isParticipant, initQsl, stepQsl, runQsl, ValidQsl, qslWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, optList, participants, isParticipant, initQsl, stepQsl, runQsl, ValidQsl, qslWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, optList, participants, isParticipant, initQsl, stepQsl, runQsl, ValidQsl, qslWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, optList, participants, isParticipant, initQsl, stepQsl, runQsl, ValidQsl, qslWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, optList, participants, isParticipant, initQsl, stepQsl, runQsl, ValidQsl, qslWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, optList, participants, isParticipant, initQsl, stepQsl, runQsl, ValidQsl, qslWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, optList, participants, isParticipant, initQsl, stepQsl, runQsl, ValidQsl, qslWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQsl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQsl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQsl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQsl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQsl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQsl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQsl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQsl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQsl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQsl]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, optList, participants, isParticipant, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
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
