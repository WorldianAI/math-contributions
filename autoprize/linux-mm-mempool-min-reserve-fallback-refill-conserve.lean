/-
  AutoPrize (autoprize.org), problem linux-mm-mempool-min-reserve-fallback-refill-conserve
  Accepted 2026-12-31, proof id 59661, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeElem_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeElem k l) : x ∈ l := by
  induction l <;> first | grind [removeElem] | grind (splits := 20) [removeElem, Option.isSome]
theorem removeElem_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeElem k l).length + 1 = l.length := by
  induction l <;> first | grind [removeElem] | grind (splits := 20) [removeElem, Option.isSome]
theorem removeElem_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeElem k l = l := by
  induction l <;> first | grind [removeElem] | grind (splits := 20) [removeElem, Option.isSome]
theorem removeElem_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeElem k l := by
  induction l <;> first | grind [removeElem] | grind (splits := 20) [removeElem, Option.isSome]
theorem NoDupNat_removeElem (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeElem k l) := by
  induction l <;> first | grind [removeElem, NoDupNat, removeElem_mem] | grind (splits := 20) [removeElem, NoDupNat, removeElem_mem, Option.isSome]
theorem removeElem_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeElem k l := by
  induction l <;> first | grind [removeElem, NoDupNat, removeElem_mem] | grind (splits := 20) [removeElem, NoDupNat, removeElem_mem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem hasElem_iff (k : Nat) (l : List Nat) : hasElem k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasElem] | grind (splits := 20) [hasElem, Option.isSome]
theorem hasElem_app_or (x : Nat) (l m : List Nat) : hasElem x (l ++ m) = (hasElem x l || hasElem x m) := by
  induction l <;> first | grind [hasElem] | grind (splits := 20) [hasElem, Option.isSome]
theorem dl (xs : List Nat) : ∀ k, (dropN k xs).length = xs.length - k := by
  induction xs with
  | nil => intro k; cases k <;> simp [dropN]
  | cons a t ih => intro k; cases k with
    | zero => simp [dropN]
    | succ k => simp [dropN, ih k]
theorem dm (x : Nat) (xs : List Nat) : ∀ k, x ∈ dropN k xs → x ∈ xs := by
  induction xs with
  | nil => intro k; cases k <;> simp [dropN]
  | cons a t ih => intro k h; cases k with
    | zero => simpa [dropN] using h
    | succ k => exact List.mem_cons_of_mem _ (ih k (by simpa [dropN] using h))
theorem dnd (ys xs : List Nat) : ∀ k, NoDupNat (xs ++ ys) → NoDupNat (dropN k xs ++ ys) := by
  induction xs with
  | nil => intro k h; cases k <;> simpa [dropN] using h
  | cons a t ih => intro k h; cases k with
    | zero => simpa [dropN] using h
    | succ k => simpa [dropN] using ih k h.2
theorem ml (n : Nat) : ∀ s, (mkSeq s n).length = n := by
  induction n with
  | zero => intro s; rfl
  | succ n ih => intro s; simp [mkSeq, ih]
theorem mb (n : Nat) : ∀ s x, x ∈ mkSeq s n → s ≤ x ∧ x < s + n := by
  induction n with
  | zero => intro s x h; simp [mkSeq] at h
  | succ n ih =>
    intro s x h; simp only [mkSeq, List.mem_cons] at h
    rcases h with h | h
    · omega
    · have := ih _ _ h; omega
theorem mn (n : Nat) : ∀ s, NoDupNat (mkSeq s n) := by
  induction n with
  | zero => intro s; trivial
  | succ n ih => intro s; exact ⟨fun y hy => by have := mb _ _ _ hy; omega, ih _⟩
theorem ini (m : Nat) : ValidMempool (initMempool m) := by
  refine ⟨(ml _ _).symm, Nat.le_refl _, ?_, ?_, ?_⟩
  · show NoDupNat (mkSeq 0 m ++ []); rw [List.append_nil]; exact mn _ _
  · intro x hx
    have hx : x ∈ mkSeq 0 m ++ [] := hx
    rw [List.append_nil] at hx; have := mb _ _ _ hx; show x < m; omega
  · show (mkSeq 0 m).length + 0 + 0 = m; rw [ml]; rfl
--nohint ml
--nohint mb
--nohint mn
--nohint ini

theorem step_ok (s : MempoolState) (op : MempoolOp) (h : ValidMempool s) : ValidMempool (stepMempool s op) := by
  simp only [ValidMempool] at h
  cases op <;> (try simp only [stepMempool]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMempool]); (repeat' apply And.intro) <;> first | omega | grind [ValidMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd] | grind (splits := 20) [ValidMempool, Option.isSome, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]) | ((skip) <;> grind [ValidMempool, Option.isSome, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]) | (simp_all [Option.isSome]; grind [mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]) | grind (splits := 25) (ematch := 10) [ValidMempool, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]))
theorem run_ok (ops : List MempoolOp) : ∀ s, ValidMempool s → ValidMempool (runMempool s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _)
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · grind [ValidMempool, stepMempool, mkSeq, hasElem, removeElem, dropN, NoDupNat, removeElem_mem, removeElem_len, removeElem_len0, removeElem_memne, NoDupNat_removeElem, removeElem_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasElem_iff, hasElem_app_or, dl, dm, dnd]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
