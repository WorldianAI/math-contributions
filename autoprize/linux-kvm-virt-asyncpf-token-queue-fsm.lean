/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-asyncpf-token-queue-fsm
  Accepted 2026-12-31, proof id 59653, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasTok_iff (k : Nat) (l : List Nat) : hasTok k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasTok] | grind (splits := 20) [hasTok, Option.isSome]
theorem hasTok_f (k : Nat) (l : List Nat) (h : hasTok k l = false) : k ∉ l := by
  induction l <;> first | grind [hasTok] | grind (splits := 20) [hasTok, Option.isSome]
theorem hasTok_app (k : Nat) (l m : List Nat) : hasTok k (l ++ m) = (hasTok k l || hasTok k m) := by
  induction l <;> first | grind [hasTok] | grind (splits := 20) [hasTok, Option.isSome]
theorem removeTok_hasTok_len (k : Nat) (l : List Nat) (h : hasTok k l = true) : (removeTok k l).length + 1 = l.length := by
  induction l <;> first | grind [hasTok, removeTok] | grind (splits := 20) [hasTok, removeTok, Option.isSome]
theorem removeTok_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeTok k l) : x ∈ l := by
  induction l <;> first | grind [removeTok] | grind (splits := 20) [removeTok, Option.isSome]
theorem removeTok_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeTok k l).length + 1 = l.length := by
  induction l <;> first | grind [removeTok] | grind (splits := 20) [removeTok, Option.isSome]
theorem removeTok_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeTok k l = l := by
  induction l <;> first | grind [removeTok] | grind (splits := 20) [removeTok, Option.isSome]
theorem removeTok_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeTok k l := by
  induction l <;> first | grind [removeTok] | grind (splits := 20) [removeTok, Option.isSome]
theorem NoDupNat_removeTok (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeTok k l) := by
  induction l <;> first | grind [removeTok, NoDupNat, removeTok_mem, hasTok_iff] | grind (splits := 20) [removeTok, NoDupNat, removeTok_mem, hasTok_iff, Option.isSome]
theorem removeTok_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeTok k l := by
  induction l <;> first | grind [removeTok, NoDupNat, removeTok_mem, hasTok_iff] | grind (splits := 20) [removeTok, NoDupNat, removeTok_mem, hasTok_iff, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, hasTok_iff] | grind (splits := 20) [NoDupNat, hasTok_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, hasTok_iff] | grind (splits := 20) [NoDupNat, hasTok_iff, Option.isSome]
theorem AllInRange_cat (k : Nat) (l m : List Nat) : AllInRange k (l ++ m) ↔ AllInRange k l ∧ AllInRange k m := by
  induction l <;> first | grind [AllInRange] | grind (splits := 20) [AllInRange, Option.isSome]
theorem AllInRange_removeTok_p (k : Nat) (q : Nat) (l : List Nat) (h : AllInRange k l) : AllInRange k (removeTok q l) := by
  induction l <;> first | grind [AllInRange, removeTok] | grind (splits := 20) [AllInRange, removeTok, Option.isSome]
theorem AllInRange_mono (k j : Nat) (l : List Nat) (h : AllInRange k l) (hj : k ≤ j) : AllInRange j l := by
  induction l <;> first | grind [AllInRange] | grind (splits := 20) [AllInRange, Option.isSome]
theorem AllInRange_lt (k : Nat) (l : List Nat) (e : Nat) (h : AllInRange k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [AllInRange] | grind (splits := 20) [AllInRange, Option.isSome]
theorem hasTok_gx (t : Nat) (l : List Nat) : hasTok t l = true ↔ ∃ x ∈ l, (x == t) := by
  induction l <;> first | grind [hasTok] | grind (splits := 20) [hasTok, Option.isSome]
theorem removeTok_gm (t : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeTok t l) : x ∈ l := by
  induction l <;> first | grind [removeTok] | grind (splits := 20) [removeTok, Option.isSome]
theorem removeTok_gk (t : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hc : ¬(x == t)) : x ∈ removeTok t l := by
  induction l <;> first | grind [removeTok] | grind (splits := 20) [removeTok, Option.isSome]
theorem removeTok_hasTok_gl (t : Nat) (l : List Nat) (h : hasTok t l = true) : (removeTok t l).length + 1 = l.length := by
  induction l <;> first | grind [removeTok, hasTok] | grind (splits := 20) [removeTok, hasTok, Option.isSome]
theorem AllInRange_gp (hi : Nat) (l : List Nat) : AllInRange hi l ↔ ∀ x ∈ l, ((0 < x ∧ x < hi)) := by
  induction l <;> first | grind [AllInRange] | grind (splits := 20) [AllInRange, Option.isSome]
theorem hasTok_app_or (t : Nat) (l m : List Nat) : hasTok t (l ++ m) = (hasTok t l || hasTok t m) := by
  induction l <;> first | grind [hasTok] | grind (splits := 20) [hasTok, Option.isSome]
theorem step_ok (s : AsyncPfState) (op : AsyncPfOp) (h : ValidAsyncPf s) : ValidAsyncPf (stepAsyncPf s op) := by
  simp only [ValidAsyncPf] at h
  cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidAsyncPf]); (repeat' apply And.intro) <;> first | omega | grind [ValidAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or] | grind (splits := 20) [ValidAsyncPf, Option.isSome, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]) | ((skip) <;> grind [ValidAsyncPf, Option.isSome, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]) | (simp_all [Option.isSome]; grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]) | grind (splits := 25) (ematch := 10) [ValidAsyncPf, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]))
theorem run_ok (ops : List AsyncPfOp) : ∀ s, ValidAsyncPf s → ValidAsyncPf (runAsyncPf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidAsyncPf (initAsyncPf cap) := by
  first | (simp [ValidAsyncPf, initAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]; done) | grind [ValidAsyncPf, initAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or] | (simp [ValidAsyncPf, initAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]; omega)
theorem reach_ok (cap : Nat) (ops : List AsyncPfOp) : ValidAsyncPf (runAsyncPf (initAsyncPf cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runAsyncPf (initAsyncPf cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidAsyncPf, initAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]; done) | grind [ValidAsyncPf, initAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or] | (simp [ValidAsyncPf, initAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]))
  · grind [ValidAsyncPf, stepAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]
  · grind [ValidAsyncPf, stepAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]
  · grind [ValidAsyncPf, stepAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]
  · grind [ValidAsyncPf, stepAsyncPf, hasTok, removeTok, NoDupNat, AllInRange, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]
  · (simp_all [hasTok, removeTok, NoDupNat, AllInRange, initAsyncPf, stepAsyncPf, runAsyncPf, ValidAsyncPf, asyncPfWitnessTrace, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]; done)
  · (simp_all [hasTok, removeTok, NoDupNat, AllInRange, initAsyncPf, stepAsyncPf, runAsyncPf, ValidAsyncPf, asyncPfWitnessTrace, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]; done)
  · (simp_all [hasTok, removeTok, NoDupNat, AllInRange, initAsyncPf, stepAsyncPf, runAsyncPf, ValidAsyncPf, asyncPfWitnessTrace, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]; done)
  · (simp_all [hasTok, removeTok, NoDupNat, AllInRange, initAsyncPf, stepAsyncPf, runAsyncPf, ValidAsyncPf, asyncPfWitnessTrace, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]; done)
  · (simp_all [hasTok, removeTok, NoDupNat, AllInRange, initAsyncPf, stepAsyncPf, runAsyncPf, ValidAsyncPf, asyncPfWitnessTrace, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]; done)
  · (simp_all [hasTok, removeTok, NoDupNat, AllInRange, initAsyncPf, stepAsyncPf, runAsyncPf, ValidAsyncPf, asyncPfWitnessTrace, hasTok_iff, hasTok_f, hasTok_app, removeTok_hasTok_len, removeTok_mem, removeTok_len, removeTok_len0, removeTok_memne, NoDupNat_removeTok, removeTok_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllInRange_cat, AllInRange_removeTok_p, AllInRange_mono, AllInRange_lt, hasTok_gx, removeTok_gm, removeTok_gk, removeTok_hasTok_gl, AllInRange_gp, hasTok_app_or]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
