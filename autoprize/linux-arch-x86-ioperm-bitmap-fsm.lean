/-
  AutoPrize (autoprize.org), problem linux-arch-x86-ioperm-bitmap-fsm
  Accepted 2026-12-31, proof id 59974, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasPort_iff (k : Nat) (l : List Nat) : hasPort k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasPort] | grind (splits := 20) [hasPort, Option.isSome]
theorem hasPort_f (k : Nat) (l : List Nat) (h : hasPort k l = false) : k ∉ l := by
  induction l <;> first | grind [hasPort] | grind (splits := 20) [hasPort, Option.isSome]
theorem hasPort_app (k : Nat) (l m : List Nat) : hasPort k (l ++ m) = (hasPort k l || hasPort k m) := by
  induction l <;> first | grind [hasPort] | grind (splits := 20) [hasPort, Option.isSome]
theorem removePort_hasPort_len (k : Nat) (l : List Nat) (h : hasPort k l = true) : (removePort k l).length + 1 = l.length := by
  induction l <;> first | grind [hasPort, removePort] | grind (splits := 20) [hasPort, removePort, Option.isSome]
theorem removePort_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removePort k l) : x ∈ l := by
  induction l <;> first | grind [removePort] | grind (splits := 20) [removePort, Option.isSome]
theorem removePort_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removePort k l).length + 1 = l.length := by
  induction l <;> first | grind [removePort] | grind (splits := 20) [removePort, Option.isSome]
theorem removePort_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removePort k l = l := by
  induction l <;> first | grind [removePort] | grind (splits := 20) [removePort, Option.isSome]
theorem removePort_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removePort k l := by
  induction l <;> first | grind [removePort] | grind (splits := 20) [removePort, Option.isSome]
theorem NoDupPorts_removePort (k : Nat) (l : List Nat) (h : NoDupPorts l) : NoDupPorts (removePort k l) := by
  induction l <;> first | grind [removePort, NoDupPorts, removePort_mem, hasPort_iff] | grind (splits := 20) [removePort, NoDupPorts, removePort_mem, hasPort_iff, Option.isSome]
theorem removePort_not (k : Nat) (l : List Nat) (h : NoDupPorts l) : k ∉ removePort k l := by
  induction l <;> first | grind [removePort, NoDupPorts, removePort_mem, hasPort_iff] | grind (splits := 20) [removePort, NoDupPorts, removePort_mem, hasPort_iff, Option.isSome]
theorem AllPortsValid_mem (l : List Nat) (e : Nat) (h : AllPortsValid l) (hm : e ∈ l) : e < IO_BITMAP_BITS := by
  induction l <;> first | grind [AllPortsValid] | grind (splits := 20) [AllPortsValid, Option.isSome]
theorem AllPortsValid_append (l m : List Nat) : AllPortsValid (l ++ m) ↔ AllPortsValid l ∧ AllPortsValid m := by
  induction l <;> first | grind [AllPortsValid] | grind (splits := 20) [AllPortsValid, Option.isSome]
theorem NoDupPorts_append (l : List Nat) (a : Nat) (h : NoDupPorts l) (h2 : a ∉ l) : NoDupPorts (l ++ [a]) := by
  induction l <;> first | grind [NoDupPorts, hasPort_iff] | grind (splits := 20) [NoDupPorts, hasPort_iff, Option.isSome]
theorem NoDupPorts_app (l : List Nat) (m : List Nat) (h : NoDupPorts (l ++ m)) : NoDupPorts l := by
  induction l <;> first | grind [NoDupPorts] | grind (splits := 20) [NoDupPorts, Option.isSome]
theorem AllPortsValid_cat (l m : List Nat) : AllPortsValid (l ++ m) ↔ AllPortsValid l ∧ AllPortsValid m := by
  induction l <;> first | grind [AllPortsValid] | grind (splits := 20) [AllPortsValid, Option.isSome]
theorem NoDupPorts_cat (l m : List Nat) : NoDupPorts (l ++ m) ↔ NoDupPorts l ∧ NoDupPorts m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupPorts, hasPort_iff] | grind (splits := 20) [NoDupPorts, hasPort_iff, Option.isSome]
theorem hasPort_gx (p : Nat) (l : List Nat) : hasPort p l = true ↔ ∃ x ∈ l, (x == p) := by
  induction l <;> first | grind [hasPort] | grind (splits := 20) [hasPort, Option.isSome]
theorem removePort_gm (p : Nat) (l : List Nat) (x : Nat) (h : x ∈ removePort p l) : x ∈ l := by
  induction l <;> first | grind [removePort] | grind (splits := 20) [removePort, Option.isSome]
theorem removePort_gk (p : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hc : ¬(x == p)) : x ∈ removePort p l := by
  induction l <;> first | grind [removePort] | grind (splits := 20) [removePort, Option.isSome]
theorem removePort_hasPort_gl (p : Nat) (l : List Nat) (h : hasPort p l = true) : (removePort p l).length + 1 = l.length := by
  induction l <;> first | grind [removePort, hasPort] | grind (splits := 20) [removePort, hasPort, Option.isSome]
theorem AllPortsValid_gp  (l : List Nat) (x : Nat) (h : AllPortsValid l) (hm : x ∈ l) : (x < IO_BITMAP_BITS) := by
  induction l <;> first | grind [AllPortsValid] | grind (splits := 20) [AllPortsValid, Option.isSome]
theorem hasPort_app_or (p : Nat) (l m : List Nat) : hasPort p (l ++ m) = (hasPort p l || hasPort p m) := by
  induction l <;> first | grind [hasPort] | grind (splits := 20) [hasPort, Option.isSome]
theorem NoDupPorts_n_hh (l : List Nat) : (NoDupPorts l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupPorts]
  | cons a0 t ih => first | (simp only [NoDupPorts, List.nodup_cons, ih]; done) | grind [NoDupPorts, List.nodup_cons]
--w104
theorem rs (k : Nat) (l : List Nat) : ∀ x ∈ removePort k l, x ∈ l := by
  induction l with
  | nil => simp [removePort]
  | cons a t ih => intro x hx; simp only [removePort] at hx; split at hx <;> grind
theorem av (l : List Nat) : AllPortsValid l ↔ ∀ x ∈ l, x < IO_BITMAP_BITS := by
  induction l with
  | nil => simp [AllPortsValid]
  | cons a t ih => simp only [AllPortsValid, ih, List.forall_mem_cons]
theorem rv (k : Nat) (l : List Nat) (h : AllPortsValid l) : AllPortsValid (removePort k l) := by
  rw [av] at *; exact fun x hx => h x (rs _ _ x hx)
theorem rn (k : Nat) (l : List Nat) (h : NoDupPorts l) : NoDupPorts (removePort k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [removePort]; split
                   · exact h.2
                   · exact ⟨fun x hx => h.1 x (rs _ _ x hx), ih h.2⟩
theorem mb (l : List Nat) : ∀ x ∈ l, x < computeMaxBound l := by
  induction l with
  | nil => simp
  | cons a t ih => intro x hx; simp only [computeMaxBound]; rcases List.mem_cons.1 hx with e | e
                   · omega
                   · have := ih x e; omega
theorem mc (l : List Nat) (h : AllPortsValid l) : computeMaxBound l ≤ IO_BITMAP_BITS := by
  induction l with
  | nil => simp [computeMaxBound]
  | cons a t ih => have := ih h.2; have := h.1; simp only [computeMaxBound]; omega
theorem md (k : Nat) (l : List Nat) (h : AllPortsValid l) : computeMaxBound (removePort k l) ≤ IO_BITMAP_BITS := mc _ (rv _ _ h)
--nohint av
--stepalt (intro p hp; exact mb _ p hp)
--stepalt exact rv _ _ (hv0.2.2.1)
--stepalt exact rn _ _ (hv0.2.2.2.1)
--stepalt exact md _ _ (hv0.2.2.1)
--stepalt exact mb _

theorem step_ok (s : IopermState) (op : IopermOp) (h : ValidIoperm s) : ValidIoperm (stepIoperm s op) := by
  simp only [ValidIoperm] at h
  cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIoperm]); (repeat' apply And.intro) <;> first | omega | ((intro p hp; exact mb _ p hp)) | (exact rv _ _ (hv0.2.2.1)) | (exact rn _ _ (hv0.2.2.2.1)) | (exact md _ _ (hv0.2.2.1)) | (exact mb _) | grind [ValidIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md] | grind (splits := 20) [ValidIoperm, Option.isSome, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]) | ((skip) <;> grind [ValidIoperm, Option.isSome, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]) | (simp_all [Option.isSome]; grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]) | grind (splits := 25) (ematch := 10) [ValidIoperm, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]))
theorem run_ok (ops : List IopermOp) : ∀ s, ValidIoperm s → ValidIoperm (runIoperm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rawio : Bool) : ValidIoperm (initIoperm rawio) := by
  first | (simp [ValidIoperm, initIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]; done) | grind [ValidIoperm, initIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md] | (simp [ValidIoperm, initIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]; omega)
theorem reach_ok (rawio : Bool) (ops : List IopermOp) : ValidIoperm (runIoperm (initIoperm rawio) ops) := run_ok ops _ (init_ok rawio)
grind_pattern reach_ok => runIoperm (initIoperm rawio) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIoperm, initIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]; done) | grind [ValidIoperm, initIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md] | (simp [ValidIoperm, initIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runIoperm]; done)
       | cons op t ih =>
         simp only [runIoperm] at *
         apply ih <;> (cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidIoperm, Option.isSome, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | rfl | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | rfl | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | rfl | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | rfl | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | rfl | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoperm]) <;> (repeat' split) <;> first | rfl | grind [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]))
  · (simp_all [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, initIoperm, stepIoperm, runIoperm, ValidIoperm, iopermWitnessTrace, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]; done)
  · (simp_all [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, initIoperm, stepIoperm, runIoperm, ValidIoperm, iopermWitnessTrace, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]; done)
  · (simp_all [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, initIoperm, stepIoperm, runIoperm, ValidIoperm, iopermWitnessTrace, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]; done)
  · (simp_all [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, initIoperm, stepIoperm, runIoperm, ValidIoperm, iopermWitnessTrace, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]; done)
  · grind [ValidIoperm, stepIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]
  · grind [ValidIoperm, stepIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]
  · grind [ValidIoperm, stepIoperm, IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]
  · (simp_all [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, initIoperm, stepIoperm, runIoperm, ValidIoperm, iopermWitnessTrace, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]; done)
  · (simp_all [IO_BITMAP_BITS, hasPort, removePort, computeMaxBound, AllPortsValid, NoDupPorts, initIoperm, stepIoperm, runIoperm, ValidIoperm, iopermWitnessTrace, hasPort_iff, hasPort_f, hasPort_app, removePort_hasPort_len, removePort_mem, removePort_len, removePort_len0, removePort_memne, NoDupPorts_removePort, removePort_not, AllPortsValid_mem, AllPortsValid_append, NoDupPorts_append, NoDupPorts_app, AllPortsValid_cat, NoDupPorts_cat, hasPort_gx, removePort_gm, removePort_gk, removePort_hasPort_gl, AllPortsValid_gp, hasPort_app_or, rs, rv, rn, mb, mc, md]; done)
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
