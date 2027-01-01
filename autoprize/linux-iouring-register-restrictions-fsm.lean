/-
  AutoPrize (autoprize.org), problem linux-iouring-register-restrictions-fsm
  Accepted 2026-12-31, proof id 59792, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasOp_iff (k : Nat) (l : List Nat) : hasOp k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasOp] | grind (splits := 20) [hasOp, Option.isSome]
theorem hasOp_f (k : Nat) (l : List Nat) (h : hasOp k l = false) : k ∉ l := by
  induction l <;> first | grind [hasOp] | grind (splits := 20) [hasOp, Option.isSome]
theorem hasOp_app (k : Nat) (l m : List Nat) : hasOp k (l ++ m) = (hasOp k l || hasOp k m) := by
  induction l <;> first | grind [hasOp] | grind (splits := 20) [hasOp, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, hasOp_iff] | grind (splits := 20) [NoDupNat, hasOp_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, hasOp_iff] | grind (splits := 20) [NoDupNat, hasOp_iff, Option.isSome]
theorem AllOpsValid_cat (k : Nat) (l m : List Nat) : AllOpsValid k (l ++ m) ↔ AllOpsValid k l ∧ AllOpsValid k m := by
  induction l <;> first | grind [AllOpsValid] | grind (splits := 20) [AllOpsValid, Option.isSome]
theorem AllOpsValid_mono (k j : Nat) (l : List Nat) (h : AllOpsValid k l) (hj : k ≤ j) : AllOpsValid j l := by
  induction l <;> first | grind [AllOpsValid] | grind (splits := 20) [AllOpsValid, Option.isSome]
theorem AllOpsValid_lt (k : Nat) (l : List Nat) (e : Nat) (h : AllOpsValid k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [AllOpsValid] | grind (splits := 20) [AllOpsValid, Option.isSome]
theorem allBelowOp_ga (bound : Nat) (l : List Nat) : allBelowOp bound l = true ↔ ∀ x ∈ l, ((x < bound)) := by
  induction l <;> first | grind [allBelowOp] | grind (splits := 20) [allBelowOp, Option.isSome]
theorem AllOpsValid_gp (bound : Nat) (l : List Nat) : AllOpsValid bound l ↔ ∀ x ∈ l, (x < bound) := by
  induction l <;> first | grind [AllOpsValid] | grind (splits := 20) [AllOpsValid, Option.isSome]
theorem hasOp_app_or (x : Nat) (l m : List Nat) : hasOp x (l ++ m) = (hasOp x l || hasOp x m) := by
  induction l <;> first | grind [hasOp] | grind (splits := 20) [hasOp, Option.isSome]
theorem allBelowOp_app_and (bound : Nat) (l m : List Nat) : allBelowOp bound (l ++ m) = (allBelowOp bound l && allBelowOp bound m) := by
  induction l <;> first | grind [allBelowOp] | grind (splits := 20) [allBelowOp, Option.isSome]
theorem hasOp_m_hh (k : Nat) (l : List Nat) : hasOp k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasOp]
  | cons a0 t ih => simp only [hasOp]; first | grind | (split <;> grind)
theorem noDupOpBool_n_hh (l : List Nat) : (noDupOpBool l = true) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupOpBool]
  | cons a0 t ih => first | (simp only [noDupOpBool, List.nodup_cons, ih, hasOp_m_hh]; done) | grind [noDupOpBool, List.nodup_cons, hasOp_m_hh]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--w95
theorem ab (b : Nat) (l : List Nat) (h : allBelowOp b l = true) : AllOpsValid b l := by
  induction l with
  | nil => trivial
  | cons a t ih => simp [allBelowOp] at h; exact ⟨h.1, ih h.2⟩
theorem hm (x : Nat) (l : List Nat) (h : hasOp x l = false) : ∀ y ∈ l, x ≠ y := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [hasOp] at h; split at h
                   · cases h
                   · rename_i c; simp at c; intro y hy; rcases List.mem_cons.1 hy with q | q
                     · omega
                     · exact ih h y q
theorem nb (l : List Nat) (h : noDupOpBool l = true) : NoDupNat l := by
  induction l with
  | nil => trivial
  | cons a t ih => simp [noDupOpBool] at h; exact ⟨hm _ _ h.1, ih h.2⟩
--nohint hm

theorem step_ok (s : RestrictState) (op : RestrictOp) (h : ValidRestrict s) : ValidRestrict (stepRestrict s op) := by
  simp only [ValidRestrict] at h
  cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRestrict]); (repeat' apply And.intro) <;> first | omega | grind [ValidRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb] | grind (splits := 20) [ValidRestrict, Option.isSome, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]) | ((skip) <;> grind [ValidRestrict, Option.isSome, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]) | (simp_all [Option.isSome]; grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]) | grind (splits := 25) (ematch := 10) [ValidRestrict, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]))
theorem run_ok (ops : List RestrictOp) : ∀ s, ValidRestrict s → ValidRestrict (runRestrict s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ms mr : Nat) : ValidRestrict (initRestrict ms mr) := by
  first | (simp [ValidRestrict, initRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]; done) | grind [ValidRestrict, initRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb] | (simp [ValidRestrict, initRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]; omega)
theorem reach_ok (ms mr : Nat) (ops : List RestrictOp) : ValidRestrict (runRestrict (initRestrict ms mr) ops) := run_ok ops _ (init_ok ms mr)
grind_pattern reach_ok => runRestrict (initRestrict ms mr) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRestrict, initRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]; done) | grind [ValidRestrict, initRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb] | (simp [ValidRestrict, initRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | rfl | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | rfl | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]
       | cons op t ih =>
         simp only [runRestrict] at *
         have h1 := ih (stepRestrict s op)
         cases op <;> simp only [stepRestrict] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]
       | cons op t ih =>
         simp only [runRestrict] at *
         have h1 := ih (stepRestrict s op)
         cases op <;> simp only [stepRestrict] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]
       | cons op t ih =>
         simp only [runRestrict] at *
         have h1 := ih (stepRestrict s op)
         cases op <;> simp only [stepRestrict] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]
       | cons op t ih =>
         simp only [runRestrict] at *
         have h1 := ih (stepRestrict s op)
         cases op <;> simp only [stepRestrict] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | rfl | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | rfl | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | rfl | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | rfl | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrict]) <;> (repeat' split) <;> first | rfl | grind [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]))
  · grind [ValidRestrict, stepRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]
  · grind [ValidRestrict, stepRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]
  · grind [ValidRestrict, stepRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]
  · (simp_all [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, initRestrict, stepRestrict, runRestrict, ValidRestrict, restrictWitnessTrace, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]; done)
  · (simp_all [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, initRestrict, stepRestrict, runRestrict, ValidRestrict, restrictWitnessTrace, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]; done)
  · (simp_all [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, initRestrict, stepRestrict, runRestrict, ValidRestrict, restrictWitnessTrace, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]; done)
  · (simp_all [hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, initRestrict, stepRestrict, runRestrict, ValidRestrict, restrictWitnessTrace, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]; done)
  · grind [ValidRestrict, stepRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]
  · grind [ValidRestrict, stepRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]
  · grind [ValidRestrict, stepRestrict, hasOp, allBelowOp, noDupOpBool, AllOpsValid, NoDupNat, hasOp_iff, hasOp_f, hasOp_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllOpsValid_cat, AllOpsValid_mono, AllOpsValid_lt, allBelowOp_ga, AllOpsValid_gp, hasOp_app_or, allBelowOp_app_and, ab, nb]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
