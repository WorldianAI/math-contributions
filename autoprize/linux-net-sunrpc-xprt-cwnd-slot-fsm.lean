/-
  AutoPrize (autoprize.org), problem linux-net-sunrpc-xprt-cwnd-slot-fsm
  Accepted 2026-12-31, proof id 59846, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeXid_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeXid k l) : x ∈ l := by
  induction l <;> first | grind [removeXid] | grind (splits := 20) [removeXid, Option.isSome]
theorem removeXid_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeXid k l).length + 1 = l.length := by
  induction l <;> first | grind [removeXid] | grind (splits := 20) [removeXid, Option.isSome]
theorem removeXid_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeXid k l = l := by
  induction l <;> first | grind [removeXid] | grind (splits := 20) [removeXid, Option.isSome]
theorem removeXid_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeXid k l := by
  induction l <;> first | grind [removeXid] | grind (splits := 20) [removeXid, Option.isSome]
theorem memXid_iff (k : Nat) (l : List Nat) : memXid k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memXid] | grind (splits := 20) [memXid, Option.isSome]
theorem idsDistinctLt_mono (k j : Nat) (l : List Nat) (h : idsDistinctLt k l) (hj : k ≤ j) : idsDistinctLt j l := by
  induction l <;> first | grind [idsDistinctLt] | grind (splits := 20) [idsDistinctLt, Option.isSome]
theorem idsDistinctLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : idsDistinctLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [idsDistinctLt] | grind (splits := 20) [idsDistinctLt, Option.isSome]
theorem memXid_app_or (x : Nat) (l m : List Nat) : memXid x (l ++ m) = (memXid x l || memXid x m) := by
  induction l <;> first | grind [memXid] | grind (splits := 20) [memXid, Option.isSome]
theorem mm (x : Nat) (l : List Nat) : memXid x l = true ↔ x ∈ l := by
  induction l <;> grind [memXid]
theorem ids (b : Nat) (l : List Nat) (h : idsDistinctLt b l) : ∀ x ∈ l, x < b := by
  induction l <;> grind [idsDistinctLt]
theorem idapp (b : Nat) (l : List Nat) (h : idsDistinctLt b l) : idsDistinctLt (b + 1) (l ++ [b]) := by
  induction l with
  | nil => simp [idsDistinctLt, memXid]
  | cons a t ih =>
    refine ⟨Nat.lt_succ_of_lt h.1, ?_, ih h.2.2⟩
    have h1 := h.1
    cases hx : memXid a (t ++ [b]) with
    | false => first | rfl | exact hx
    | true =>
      have h3 := (mm _ _).1 hx
      simp at h3
      rcases h3 with h3 | h3
      · have := (mm _ _).2 h3; rw [h.2.1] at this; cases this
      · omega
theorem rsu (x y : Nat) (l : List Nat) (h : y ∈ removeXid x l) : y ∈ l := by
  induction l <;> grind [removeXid]
theorem ru (b x : Nat) (l : List Nat) (h : idsDistinctLt b l) : idsDistinctLt b (removeXid x l) := by
  induction l <;> grind [removeXid, idsDistinctLt, mm, rsu]
theorem rap (x : Nat) (l : List Nat) (h : x ∉ l) : removeXid x (l ++ [x]) = l := by
  induction l <;> grind [removeXid]
--nohint ids
--nohint rsu
--nohint rap

theorem step_ok (s : SunrpcXprtState) (op : SunrpcXprtOp) (h : ValidSunrpcXprt s) : ValidSunrpcXprt (stepSunrpcXprt s op) := by
  simp only [ValidSunrpcXprt] at h
  cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSunrpcXprt]); (repeat' apply And.intro) <;> first | omega | grind [ValidSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru] | grind (splits := 20) [ValidSunrpcXprt, Option.isSome, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]) | ((skip) <;> grind [ValidSunrpcXprt, Option.isSome, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]) | (simp_all [Option.isSome]; grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]) | grind (splits := 25) (ematch := 10) [ValidSunrpcXprt, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]))
theorem run_ok (ops : List SunrpcXprtOp) : ∀ s, ValidSunrpcXprt s → ValidSunrpcXprt (runSunrpcXprt s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (slots : Nat) : ValidSunrpcXprt (initSunrpcXprt slots) := by
  first | (simp [ValidSunrpcXprt, initSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]; done) | grind [ValidSunrpcXprt, initSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru] | (simp [ValidSunrpcXprt, initSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]; omega)
theorem reach_ok (slots : Nat) (ops : List SunrpcXprtOp) : ValidSunrpcXprt (runSunrpcXprt (initSunrpcXprt slots) ops) := run_ok ops _ (init_ok slots)
grind_pattern reach_ok => runSunrpcXprt (initSunrpcXprt slots) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSunrpcXprt, initSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]; done) | grind [ValidSunrpcXprt, initSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru] | (simp [ValidSunrpcXprt, initSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]; omega))
  · grind [ValidSunrpcXprt, stepSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]
  · grind [ValidSunrpcXprt, stepSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]
  · grind [ValidSunrpcXprt, stepSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]
  · grind [ValidSunrpcXprt, stepSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]
  · grind [ValidSunrpcXprt, stepSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]
  · grind [ValidSunrpcXprt, stepSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]
  · grind [ValidSunrpcXprt, stepSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]
  · grind [ValidSunrpcXprt, stepSunrpcXprt, cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]
  · (simp_all [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, initSunrpcXprt, stepSunrpcXprt, runSunrpcXprt, ValidSunrpcXprt, xprtWitnessOps, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]; done)
  · (simp_all [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, initSunrpcXprt, stepSunrpcXprt, runSunrpcXprt, ValidSunrpcXprt, xprtWitnessOps, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]; done)
  · (simp_all [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, initSunrpcXprt, stepSunrpcXprt, runSunrpcXprt, ValidSunrpcXprt, xprtWitnessOps, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]; done)
  · (simp_all [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, initSunrpcXprt, stepSunrpcXprt, runSunrpcXprt, ValidSunrpcXprt, xprtWitnessOps, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | rfl | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | rfl | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | rfl | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | rfl | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | rfl | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | rfl | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSunrpcXprt]) <;> (repeat' split) <;> first | rfl | grind [cwndScale, maxXprtSlots, memXid, removeXid, idsDistinctLt, removeXid_mem, removeXid_len, removeXid_len0, removeXid_memne, memXid_iff, idsDistinctLt_mono, idsDistinctLt_lt, memXid_app_or, mm, idapp, ru]))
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
