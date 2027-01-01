/-
  AutoPrize (autoprize.org), problem linux-fs-ext4-inline-data-promote-block-byte-preserve
  Accepted 2026-12-31, proof id 59766, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--w104
theorem o0 (v : Nat) : ∀ k, (writeOneByte [] k v).length = k + 1 := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp [writeOneByte, ih]
theorem o1 (v : Nat) (l : List Nat) : ∀ k, (writeOneByte l k v).length = max l.length (k + 1) := by
  induction l with
  | nil => intro k; rw [o0]; simp
  | cons a t ih => intro k; cases k with
    | zero => simp [writeOneByte]
    | succ k => simp only [writeOneByte, List.length_cons, ih]; omega
theorem wl (p : List Nat) : ∀ l k, p ≠ [] → (writeSlice l k p).length = max l.length (k + p.length) := by
  induction p with
  | nil => intro l k h; exact absurd rfl h
  | cons a t ih => intro l k _; simp only [writeSlice]; cases t with
    | nil => simp [writeSlice, o1]
    | cons b r => rw [ih _ _ (by simp), o1]; simp only [List.length_cons]; omega
--nohint o0
--nohint o1

theorem mz (n : Nat) : (mkZeros n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mkZeros, ih]
theorem rz (l : List Nat) (n : Nat) : (resizeBuf l n).length = n := by
  unfold resizeBuf; split
  · simp; omega
  · simp [mz]; omega

theorem step_ok (s : Ext4Inode) (op : InlineOp) (h : ValidInline s) : ValidInline (stepInline s op) := by
  simp only [ValidInline] at h
  cases op <;> (try simp only [stepInline]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidInline]); (repeat' apply And.intro) <;> first | omega | grind [ValidInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz] | grind (splits := 20) [ValidInline, Option.isSome, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz] | (simp_all; done) | ((cases hq0 : s.extentBlk) <;> simp_all [Option.isSome] <;> grind [ValidInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]) | ((cases hq0 : s.extentBlk) <;> grind [ValidInline, Option.isSome, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]) | (simp_all [Option.isSome]; grind [mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]) | grind (splits := 25) (ematch := 10) [ValidInline, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]))
theorem run_ok (ops : List InlineOp) : ∀ s, ValidInline s → ValidInline (runInline s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxInline : Nat) : ValidInline (initInline maxInline) := by
  first | (simp [ValidInline, initInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]; done) | grind [ValidInline, initInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz] | (simp [ValidInline, initInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]; omega)
theorem reach_ok (maxInline : Nat) (ops : List InlineOp) : ValidInline (runInline (initInline maxInline) ops) := run_ok ops _ (init_ok maxInline)
grind_pattern reach_ok => runInline (initInline maxInline) ops

theorem g0 (v : Nat) : ∀ k i, getByte (writeOneByte [] k v) i = if i = k then v else 0 := by
  intro k; induction k with
  | zero => intro i; cases i <;> simp [writeOneByte, getByte]
  | succ k ih => intro i; cases i <;> simp [writeOneByte, getByte, ih]
theorem g1 (v : Nat) (l : List Nat) : ∀ k i, getByte (writeOneByte l k v) i = if i = k then v else getByte l i := by
  induction l with
  | nil => intro k i; rw [g0]; rfl
  | cons a t ih => intro k i; cases k <;> cases i <;> simp [writeOneByte, getByte, ih]
theorem g2 (p : List Nat) : ∀ l k i, getByte (writeSlice l k p) i = if k ≤ i ∧ i < k + p.length then getByte p (i - k) else getByte l i := by
  induction p with
  | nil => intro l k i; rw [if_neg (by simp)]; rfl
  | cons a t ih =>
    intro l k i; simp only [writeSlice, ih, g1, List.length_cons]
    by_cases h : i = k
    · subst h; rw [if_neg (by omega), if_pos rfl, if_pos (by omega), Nat.sub_self]; rfl
    · rw [if_neg h]; by_cases h2 : k + 1 ≤ i ∧ i < k + 1 + t.length
      · rw [if_pos h2, if_pos (by omega)]; have e : i - k = (i - (k + 1)) + 1 := by omega
        rw [e]; rfl
      · rw [if_neg h2, if_neg (by omega)]
theorem sf (s : Ext4Inode) (o : InlineOp) (h : s.inlineFlag = false) : (stepInline s o).inlineFlag = false ∧ (stepInline s o).extentBlk = s.extentBlk ∧ (stepInline s o).promoteCount = s.promoteCount := by
  cases o <;> simp only [stepInline] <;> (repeat' split) <;> simp_all
theorem rf (ops : List InlineOp) : ∀ s : Ext4Inode, s.inlineFlag = false → (runInline s ops).inlineFlag = false ∧ (runInline s ops).extentBlk = s.extentBlk ∧ (runInline s ops).promoteCount = s.promoteCount := by
  induction ops with
  | nil => intro s h; exact ⟨h, rfl, rfl⟩
  | cons a t ih => intro s h; have q := sf s a h; have r := ih _ q.1; exact ⟨r.1, r.2.1.trans q.2.1, r.2.2.trans q.2.2⟩
theorem wb (s : Ext4Inode) (o b : Nat) (p : List Nat) (h : s.inlineFlag = true) (h1 : p ≠ []) (h2 : s.maxInline < o + p.length) : (stepInline s (.writeData o p b)).blockBuf = writeSlice s.inlineBuf o p := by
  have e : p.isEmpty = false := by cases p <;> simp_all
  simp only [stepInline, e, h]; simp only [Bool.false_eq_true, if_false, if_true]; rw [if_neg (by omega)]
--nohint g0
--nohint g1
--nohint g2
--nohint sf
--nohint rf
--nohint wb

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidInline, initInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]; done) | grind [ValidInline, initInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz] | (simp [ValidInline, initInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]; omega))
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]
       | cons op t ih =>
         simp only [runInline] at *
         have h1 := ih (stepInline s op)
         cases op <;> simp only [stepInline] at * <;> (repeat' split at *) <;> first | omega | grind [ValidInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]
       | cons op t ih =>
         simp only [runInline] at *
         have h1 := ih (stepInline s op)
         cases op <;> simp only [stepInline] at * <;> (repeat' split at *) <;> first | omega | grind [ValidInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz])
  · rename_i s ops hv h
    exact (rf ops s h).2.2.trans (hv.2.2.2 h).2.2
  · grind [ValidInline, stepInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]
  · grind [ValidInline, stepInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]
  · grind [ValidInline, stepInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]
  · grind [ValidInline, stepInline, mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, wl, mz, rz]
  · rename_i s o p b hv h h1 h2 i h3 h4
    rw [wb s o b p h h1 h2, g2, if_neg (by omega)]
  · rename_i s o p b hv h h1 h2 k h3
    rw [wb s o b p h h1 h2, g2, if_pos (by omega), Nat.add_sub_cancel_left]
  · (simp_all [mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, initInline, stepInline, runInline, ValidInline, inlineWitnessTrace, wl, mz, rz]; done)
  · (simp_all [mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, initInline, stepInline, runInline, ValidInline, inlineWitnessTrace, wl, mz, rz]; done)
  · (simp_all [mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, initInline, stepInline, runInline, ValidInline, inlineWitnessTrace, wl, mz, rz]; done)
  · (simp_all [mkZeros, getByte, writeOneByte, writeSlice, resizeBuf, readActiveBytes, initInline, stepInline, runInline, ValidInline, inlineWitnessTrace, wl, mz, rz]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
