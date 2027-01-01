/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-gmem-folio-bind-fsm
  Accepted 2026-12-31, proof id 59747, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasGfn_iff (k : Nat) (l : List Nat) : hasGfn k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasGfn] | grind (splits := 20) [hasGfn, Option.isSome]
theorem hasGfn_f (k : Nat) (l : List Nat) (h : hasGfn k l = false) : k ∉ l := by
  induction l <;> first | grind [hasGfn] | grind (splits := 20) [hasGfn, Option.isSome]
theorem hasGfn_app (k : Nat) (l m : List Nat) : hasGfn k (l ++ m) = (hasGfn k l || hasGfn k m) := by
  induction l <;> first | grind [hasGfn] | grind (splits := 20) [hasGfn, Option.isSome]
theorem NoDupGfn_append (l : List Nat) (a : Nat) (h : NoDupGfn l) (h2 : a ∉ l) : NoDupGfn (l ++ [a]) := by
  induction l <;> first | grind [NoDupGfn, hasGfn_iff] | grind (splits := 20) [NoDupGfn, hasGfn_iff, Option.isSome]
theorem removeGfn_len_le (g : Nat) (l : List Nat) : (removeGfn g l).length ≤ l.length := by
  induction l <;> first | grind [removeGfn] | grind (splits := 20) [removeGfn, Option.isSome]
theorem removeGfn_sub (g : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeGfn g l) : x ∈ l := by
  induction l <;> first | grind [removeGfn] | grind (splits := 20) [removeGfn, Option.isSome]
theorem NoDupGfn_removeGfn_p (g : Nat) (l : List Nat) (h : NoDupGfn l) : NoDupGfn (removeGfn g l) := by
  induction l <;> first | grind [removeGfn, NoDupGfn, removeGfn_sub] | grind (splits := 20) [removeGfn, NoDupGfn, removeGfn_sub, Option.isSome]
theorem NoDupGfn_app (l : List Nat) (m : List Nat) (h : NoDupGfn (l ++ m)) : NoDupGfn l := by
  induction l <;> first | grind [NoDupGfn] | grind (splits := 20) [NoDupGfn, Option.isSome]
theorem NoDupGfn_cat (l m : List Nat) : NoDupGfn (l ++ m) ↔ NoDupGfn l ∧ NoDupGfn m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupGfn, hasGfn_iff] | grind (splits := 20) [NoDupGfn, hasGfn_iff, Option.isSome]
theorem hasGfn_gx (g : Nat) (l : List Nat) : hasGfn g l = true ↔ ∃ x ∈ l, (x == g) := by
  induction l <;> first | grind [hasGfn] | grind (splits := 20) [hasGfn, Option.isSome]
theorem removeGfn_gm (g : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeGfn g l) : x ∈ l := by
  induction l <;> first | grind [removeGfn] | grind (splits := 20) [removeGfn, Option.isSome]
theorem removeGfn_gi (g : Nat) (l : List Nat) (x : Nat) : x ∈ removeGfn g l ↔ x ∈ l ∧ ¬(x == g) := by
  induction l <;> first | grind [removeGfn] | grind (splits := 20) [removeGfn, Option.isSome]
theorem AllGfnsInRange_gp (base np : Nat) (l : List Nat) : AllGfnsInRange base np l ↔ ∀ x ∈ l, (base ≤ x ∧ x < base + np) := by
  induction l <;> first | grind [AllGfnsInRange] | grind (splits := 20) [AllGfnsInRange, Option.isSome]
theorem hasGfn_app_or (g : Nat) (l m : List Nat) : hasGfn g (l ++ m) = (hasGfn g l || hasGfn g m) := by
  induction l <;> first | grind [hasGfn] | grind (splits := 20) [hasGfn, Option.isSome]
theorem NoDupGfn_n_hh (l : List Nat) : (NoDupGfn l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupGfn]
  | cons a0 t ih => first | (simp only [NoDupGfn, List.nodup_cons, ih]; done) | grind [NoDupGfn, List.nodup_cons]
--w90
theorem rm (k x : Nat) (l : List Nat) : x ∈ removeGfn k l ↔ x ∈ l ∧ x ≠ k := by
  induction l with
  | nil => simp [removeGfn]
  | cons a t ih => simp only [removeGfn]; split <;> grind
theorem hg (k : Nat) (l : List Nat) : hasGfn k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [hasGfn]
  | cons a t ih => simp only [hasGfn]; split <;> grind
theorem ra (b n k : Nat) (l : List Nat) (h : AllGfnsInRange b n l) : AllGfnsInRange b n (removeGfn k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [removeGfn]; split
                   · exact ih h.2.2
                   · exact ⟨h.1, h.2.1, ih h.2.2⟩
theorem su (k : Nat) (a b : List Nat) (h : SubsetGfn a b) (hk : hasGfn k a = false) : SubsetGfn a (removeGfn k b) := by
  intro g hg2; refine (rm _ _ _).2 ⟨h g hg2, fun e => ?_⟩; rw [e] at hg2; rw [(hg _ _).2 hg2] at hk; cases hk
theorem rz (k : Nat) (l : List Nat) (h : k ∉ l) : removeGfn k l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [removeGfn]; rw [if_neg (by simp at h ⊢; exact fun e => h.1 e.symm), ih (fun q => h (by simp [q]))]
theorem ln (k : Nat) (l : List Nat) (h : NoDupGfn l) (hk : hasGfn k l = true) : l.length = (removeGfn k l).length + 1 := by
  induction l with
  | nil => simp [hasGfn] at hk
  | cons a t ih =>
    simp only [hasGfn] at hk; simp only [removeGfn]; split at hk
    · rename_i c; simp only [c, if_true]; simp at c; rw [rz _ _ (fun q => h.1 k q c)]; rfl
    · rename_i c; simp only [c, Bool.false_eq_true, if_false, List.length_cons, ← ih h.2 hk]
--nohint rz
--nohint hg

theorem step_ok (s : GmemState) (op : GmemOp) (h : ValidGmem s) : ValidGmem (stepGmem s op) := by
  simp only [ValidGmem] at h
  cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidGmem]); (repeat' apply And.intro) <;> first | omega | grind [ValidGmem, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln] | grind (splits := 20) [ValidGmem, Option.isSome, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidGmem, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]) | ((skip) <;> grind [ValidGmem, Option.isSome, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]) | (simp_all [Option.isSome]; grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]) | grind (splits := 25) (ematch := 10) [ValidGmem, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]))
theorem run_ok (ops : List GmemOp) : ∀ s, ValidGmem s → ValidGmem (runGmem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidGmem (initGmem ) := by
  first | (simp [ValidGmem, initGmem, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]; done) | grind [ValidGmem, initGmem, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln] | (simp [ValidGmem, initGmem, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]; omega)
theorem reach_ok  (ops : List GmemOp) : ValidGmem (runGmem (initGmem ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runGmem (initGmem ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidGmem, initGmem, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]; done) | grind [ValidGmem, initGmem, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln] | (simp [ValidGmem, initGmem, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]))
  · (simp_all [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, initGmem, stepGmem, runGmem, ValidGmem, gmemWitnessTrace, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]; done)
  · (simp_all [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, initGmem, stepGmem, runGmem, ValidGmem, gmemWitnessTrace, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]; done)
  · (simp_all [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, initGmem, stepGmem, runGmem, ValidGmem, gmemWitnessTrace, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]; done)
  · grind [ValidGmem, stepGmem, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]
  · grind [ValidGmem, stepGmem, hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]
  · (simp_all [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, initGmem, stepGmem, runGmem, ValidGmem, gmemWitnessTrace, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]; done)
  · (simp_all [hasGfn, removeGfn, AllGfnsInRange, NoDupGfn, SubsetGfn, initGmem, stepGmem, runGmem, ValidGmem, gmemWitnessTrace, hasGfn_iff, hasGfn_f, hasGfn_app, NoDupGfn_append, removeGfn_len_le, removeGfn_sub, NoDupGfn_removeGfn_p, NoDupGfn_app, NoDupGfn_cat, hasGfn_gx, removeGfn_gm, removeGfn_gi, AllGfnsInRange_gp, hasGfn_app_or, rm, ra, su, ln]; done)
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
