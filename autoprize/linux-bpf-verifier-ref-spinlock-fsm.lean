/-
  AutoPrize (autoprize.org), problem linux-bpf-verifier-ref-spinlock-fsm
  Accepted 2026-12-31, proof id 59639, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeRef_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeRef k l) : x ∈ l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeRef k l).length + 1 = l.length := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeRef k l = l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeRef k l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem memRef_iff (k : Nat) (l : List Nat) : memRef k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memRef] | grind (splits := 20) [memRef, Option.isSome]
theorem idsDistinctLt_mono (k j : Nat) (l : List Nat) (h : idsDistinctLt k l) (hj : k ≤ j) : idsDistinctLt j l := by
  induction l <;> first | grind [idsDistinctLt] | grind (splits := 20) [idsDistinctLt, Option.isSome]
theorem idsDistinctLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : idsDistinctLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [idsDistinctLt] | grind (splits := 20) [idsDistinctLt, Option.isSome]
theorem memRef_gx (id : Nat) (l : List Nat) : memRef id l = true ↔ ∃ x ∈ l, ((x == id)) := by
  induction l <;> first | grind [memRef] | grind (splits := 20) [memRef, Option.isSome]
theorem removeRef_gm (id : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeRef id l) : x ∈ l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_gk (id : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hc : ¬(x == id)) : x ∈ removeRef id l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem memRef_app_or (id : Nat) (l m : List Nat) : memRef id (l ++ m) = (memRef id l || memRef id m) := by
  induction l <;> first | grind [memRef] | grind (splits := 20) [memRef, Option.isSome]
theorem mm (x : Nat) (l : List Nat) : memRef x l = true ↔ x ∈ l := by
  induction l <;> grind [memRef]
theorem ids (b : Nat) (l : List Nat) (h : idsDistinctLt b l) : ∀ x ∈ l, x < b := by
  induction l <;> grind [idsDistinctLt]
theorem idapp (b : Nat) (l : List Nat) (h : idsDistinctLt b l) : idsDistinctLt (b + 1) (l ++ [b]) := by
  induction l with
  | nil => simp [idsDistinctLt, memRef]
  | cons a t ih =>
    refine ⟨Nat.lt_succ_of_lt h.1, ?_, ih h.2.2⟩
    have h1 := h.1
    cases hx : memRef a (t ++ [b]) with
    | false => first | rfl | exact hx
    | true =>
      have h3 := (mm _ _).1 hx
      simp at h3
      rcases h3 with h3 | h3
      · have := (mm _ _).2 h3; rw [h.2.1] at this; cases this
      · omega
theorem rsu (x y : Nat) (l : List Nat) (h : y ∈ removeRef x l) : y ∈ l := by
  induction l <;> grind [removeRef]
theorem ru (b x : Nat) (l : List Nat) (h : idsDistinctLt b l) : idsDistinctLt b (removeRef x l) := by
  induction l <;> grind [removeRef, idsDistinctLt, mm, rsu]
theorem rap (x : Nat) (l : List Nat) (h : x ∉ l) : removeRef x (l ++ [x]) = l := by
  induction l <;> grind [removeRef]
--nohint ids
--nohint rsu
--nohint rap

theorem step_ok (s : BpfRefState) (op : BpfRefOp) (h : ValidBpfRefState s) : ValidBpfRefState (stepBpfRef s op) := by
  simp only [ValidBpfRefState] at h
  cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBpfRefState]); (repeat' apply And.intro) <;> first | omega | grind [ValidBpfRefState, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru] | grind (splits := 20) [ValidBpfRefState, Option.isSome, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidBpfRefState, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]) | ((skip) <;> grind [ValidBpfRefState, Option.isSome, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]) | (simp_all [Option.isSome]; grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]) | grind (splits := 25) (ematch := 10) [ValidBpfRefState, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]))
theorem run_ok (ops : List BpfRefOp) : ∀ s, ValidBpfRefState s → ValidBpfRefState (runBpfRef s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidBpfRefState (initBpfRef ) := by
  first | (simp [ValidBpfRefState, initBpfRef, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; done) | grind [ValidBpfRefState, initBpfRef, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru] | (simp [ValidBpfRefState, initBpfRef, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; omega)
theorem reach_ok  (ops : List BpfRefOp) : ValidBpfRefState (runBpfRef (initBpfRef ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runBpfRef (initBpfRef ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBpfRefState, initBpfRef, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; done) | grind [ValidBpfRefState, initBpfRef, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru] | (simp [ValidBpfRefState, initBpfRef, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; omega))
  · (simp_all [memRef, removeRef, idsDistinctLt, initBpfRef, stepBpfRef, runBpfRef, ValidBpfRefState, refWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; done)
  · (simp_all [memRef, removeRef, idsDistinctLt, initBpfRef, stepBpfRef, runBpfRef, ValidBpfRefState, refWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; done)
  · (simp_all [memRef, removeRef, idsDistinctLt, initBpfRef, stepBpfRef, runBpfRef, ValidBpfRefState, refWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; done)
  · (simp_all [memRef, removeRef, idsDistinctLt, initBpfRef, stepBpfRef, runBpfRef, ValidBpfRefState, refWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; done)
  · (simp_all [memRef, removeRef, idsDistinctLt, initBpfRef, stepBpfRef, runBpfRef, ValidBpfRefState, refWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; done)
  · (simp_all [memRef, removeRef, idsDistinctLt, initBpfRef, stepBpfRef, runBpfRef, ValidBpfRefState, refWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; done)
  · grind [ValidBpfRefState, stepBpfRef, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]
  · grind [ValidBpfRefState, stepBpfRef, memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]
  · rename_i s h hl
    have h0 := ids _ _ h.1
    simp only [stepBpfRef, hl]
    have h2 : memRef s.nextRefId (s.liveRefs ++ [s.nextRefId]) = true := (mm _ _).2 (by simp)
    simp [h2]
    exact rap _ _ (fun hm => absurd (h0 _ hm) (Nat.lt_irrefl _))
  · (simp_all [memRef, removeRef, idsDistinctLt, initBpfRef, stepBpfRef, runBpfRef, ValidBpfRefState, refWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; done)
  · (simp_all [memRef, removeRef, idsDistinctLt, initBpfRef, stepBpfRef, runBpfRef, ValidBpfRefState, refWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | rfl | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | rfl | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | rfl | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | rfl | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | rfl | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | rfl | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | rfl | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfRef]) <;> (repeat' split) <;> first | rfl | grind [memRef, removeRef, idsDistinctLt, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, memRef_iff, idsDistinctLt_mono, idsDistinctLt_lt, memRef_gx, removeRef_gm, removeRef_gk, memRef_app_or, mm, idapp, ru]))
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
