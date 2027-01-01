/-
  AutoPrize (autoprize.org), problem linux-bpf-verifier-frame-ref-fsm
  Accepted 2026-12-31, proof id 59975, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasRef_iff (k : Nat) (l : List Nat) : hasRef k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasRef] | grind (splits := 20) [hasRef, Option.isSome]
theorem hasRef_f (k : Nat) (l : List Nat) (h : hasRef k l = false) : k ∉ l := by
  induction l <;> first | grind [hasRef] | grind (splits := 20) [hasRef, Option.isSome]
theorem hasRef_app (k : Nat) (l m : List Nat) : hasRef k (l ++ m) = (hasRef k l || hasRef k m) := by
  induction l <;> first | grind [hasRef] | grind (splits := 20) [hasRef, Option.isSome]
theorem removeFirst_hasRef_len (k : Nat) (l : List Nat) (h : hasRef k l = true) : (removeFirst k l).length + 1 = l.length := by
  induction l <;> first | grind [hasRef, removeFirst] | grind (splits := 20) [hasRef, removeFirst, Option.isSome]
theorem removeFirst_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeFirst k l) : x ∈ l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeFirst k l).length + 1 = l.length := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeFirst k l = l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeFirst k l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem noDupNat_removeFirst (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeFirst k l) := by
  induction l <;> first | grind [removeFirst, noDupNat, removeFirst_mem, hasRef_iff] | grind (splits := 20) [removeFirst, noDupNat, removeFirst_mem, hasRef_iff, Option.isSome]
theorem removeFirst_not (k : Nat) (l : List Nat) (h : noDupNat l) : k ∉ removeFirst k l := by
  induction l <;> first | grind [removeFirst, noDupNat, removeFirst_mem, hasRef_iff] | grind (splits := 20) [removeFirst, noDupNat, removeFirst_mem, hasRef_iff, Option.isSome]
theorem totalStack_append (l m : List BpfFrame) : totalStack (l ++ m) = totalStack l + totalStack m := by
  induction l <;> first | grind [totalStack] | grind (splits := 20) [totalStack, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasRef_iff] | grind (splits := 20) [noDupNat, hasRef_iff, Option.isSome]
theorem allLt_cat (k : Nat) (l m : List Nat) : allLt k (l ++ m) ↔ allLt k l ∧ allLt k m := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_removeFirst_p (k : Nat) (q : Nat) (l : List Nat) (h : allLt k l) : allLt k (removeFirst q l) := by
  induction l <;> first | grind [allLt, removeFirst] | grind (splits := 20) [allLt, removeFirst, Option.isSome]
theorem allLt_mono (k j : Nat) (l : List Nat) (h : allLt k l) (hj : k ≤ j) : allLt j l := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_gp (bound : Nat) (l : List Nat) : allLt bound l ↔ ∀ x ∈ l, (x < bound) := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem hasRef_mt (k : Nat) (l : List Nat) : hasRef k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasRef] | grind (splits := 20) [hasRef, Option.isSome]
theorem removeFirst_sub (k x : Nat) (l : List Nat) (h : x ∈ removeFirst k l) : x ∈ l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_noDupNat_hr (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeFirst k l) := by
  induction l <;> first | grind [removeFirst, noDupNat, hasRef_mt, removeFirst_sub] | grind (splits := 20) [removeFirst, noDupNat, hasRef_mt, removeFirst_sub, Option.isSome]
theorem totalStack_app_add  (l m : List BpfFrame) : totalStack  (l ++ m) = totalStack  l + totalStack  m := by
  induction l <;> first | grind [totalStack] | grind (splits := 20) [totalStack, Option.isSome]
theorem hasRef_app_or (x : Nat) (l m : List Nat) : hasRef x (l ++ m) = (hasRef x l || hasRef x m) := by
  induction l <;> first | grind [hasRef] | grind (splits := 20) [hasRef, Option.isSome]
theorem removeFirst_hasRef_z (k : Nat) (l : List Nat) (h : hasRef k l = false) : removeFirst k l = l := by
  induction l <;> first | grind [removeFirst, hasRef] | grind (splits := 20) [removeFirst, hasRef, Option.isSome]
theorem removeFirst_hasRef_r (k x : Nat) (l : List Nat) (h : hasRef x l = false) : hasRef x (removeFirst k l) = false := by
  induction l <;> first | grind [removeFirst, hasRef] | grind (splits := 20) [removeFirst, hasRef, Option.isSome]
theorem noDupNat_removeFirst_u (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeFirst k l) := by
  induction l <;> first | grind [noDupNat, removeFirst, removeFirst_hasRef_r] | grind (splits := 20) [noDupNat, removeFirst, removeFirst_hasRef_r, Option.isSome]
theorem removeFirst_hasRef_l (k : Nat) (l : List Nat) (h : noDupNat l) (h2 : hasRef k l = true) : (removeFirst k l).length + 1 = l.length := by
  induction l <;> first | grind [noDupNat, removeFirst, hasRef, removeFirst_hasRef_z] | grind (splits := 20) [noDupNat, removeFirst, hasRef, removeFirst_hasRef_z, Option.isSome]
theorem hasRef_m_hh (k : Nat) (l : List Nat) : hasRef k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasRef]
  | cons a0 t ih => simp only [hasRef]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasRef_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasRef_m_hh]
theorem hr_lt (b : Nat) (l : List Nat) (h : allLt b l) : hasRef b l = false := by
  induction l <;> grind [allLt, hasRef]
theorem hr_app (b : Nat) (l m : List Nat) : hasRef b (l ++ m) = (hasRef b l || hasRef b m) := by
  induction l <;> grind [hasRef]
theorem lt_mono (b : Nat) (l : List Nat) (h : allLt b l) : allLt (b + 1) l := by
  induction l <;> grind [allLt]
--auto
def Moz (s t : BpfVerState) : Prop := s.nextRefId ≤ t.nextRefId ∧ s.acquiredTotal ≤ t.acquiredTotal ∧ s.releasedTotal ≤ t.releasedTotal ∧ s.leakRejects ≤ t.leakRejects
theorem msz (s : BpfVerState) (op : BpfVerOp) : Moz s (stepBpfVer s op) := by
  cases op <;> simp only [stepBpfVer] <;> (repeat' split) <;> simp [Moz] <;> omega
theorem mrz (ops : List BpfVerOp) : ∀ s, Moz s (runBpfVer s ops) := by
  induction ops with
  | nil => intro s; simp [runBpfVer, Moz]
  | cons o r ih => intro s; have a := msz s o; have b := ih (stepBpfVer s o); simp only [runBpfVer]; unfold Moz at a b ⊢; omega
--nohint Moz
--nohint msz
--nohint mrz

theorem step_ok (s : BpfVerState) (op : BpfVerOp) (h : ValidBpfVer s) : ValidBpfVer (stepBpfVer s op) := by
  simp only [ValidBpfVer] at h
  cases op <;> (try simp only [stepBpfVer]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBpfVer]); (repeat' apply And.intro) <;> first | omega | grind [ValidBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono] | grind (splits := 20) [ValidBpfVer, Option.isSome, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]) | ((skip) <;> grind [ValidBpfVer, Option.isSome, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]) | (simp_all [Option.isSome]; grind [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]) | grind (splits := 25) (ematch := 10) [ValidBpfVer, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]))
theorem run_ok (ops : List BpfVerOp) : ∀ s, ValidBpfVer s → ValidBpfVer (runBpfVer s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rootStack : Nat) : ValidBpfVer (initBpfVer rootStack) := by
  first | (simp [ValidBpfVer, initBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; done) | grind [ValidBpfVer, initBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono] | (simp [ValidBpfVer, initBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; omega)
theorem reach_ok (rootStack : Nat) (ops : List BpfVerOp) : ValidBpfVer (runBpfVer (initBpfVer rootStack) ops) := run_ok ops _ (init_ok rootStack)
grind_pattern reach_ok => runBpfVer (initBpfVer rootStack) ops

theorem az12s (sz : BpfVerState) (op : BpfVerOp) (hv : ValidBpfVer sz) (h : True) : (True) ∧ (sz.nextRefId ≤ (stepBpfVer sz op).nextRefId) := by
  cases op <;> simp only [stepBpfVer, ValidBpfVer] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps] | (rename_i xx _; cases xx <;> simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps]; done) | (rename_i xx _ _; cases xx <;> simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps]; done)
theorem az12 (opsz : List BpfVerOp) : ∀ sz : BpfVerState, ValidBpfVer sz → (True) → sz.nextRefId ≤ (runBpfVer sz opsz).nextRefId := by
  induction opsz with
  | nil => intro sz hv h; simp only [runBpfVer, ValidBpfVer] at * <;> first | (simp_all; done) | omega | grind | grind [allLt, hasRef]
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az12s  sz op hv h
    have h2 := ih (stepBpfVer sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runBpfVer] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az12s
--nohint az12
theorem az13s (sz : BpfVerState) (op : BpfVerOp) (hv : ValidBpfVer sz) (h : True) : (True) ∧ (sz.acquiredTotal ≤ (stepBpfVer sz op).acquiredTotal) := by
  cases op <;> simp only [stepBpfVer, ValidBpfVer] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps] | (rename_i xx _; cases xx <;> simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps]; done) | (rename_i xx _ _; cases xx <;> simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps]; done)
theorem az13 (opsz : List BpfVerOp) : ∀ sz : BpfVerState, ValidBpfVer sz → (True) → sz.acquiredTotal ≤ (runBpfVer sz opsz).acquiredTotal := by
  induction opsz with
  | nil => intro sz hv h; simp only [runBpfVer, ValidBpfVer] at * <;> first | (simp_all; done) | omega | grind | grind [allLt, hasRef]
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az13s  sz op hv h
    have h2 := ih (stepBpfVer sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runBpfVer] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az13s
--nohint az13

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBpfVer, initBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; done) | grind [ValidBpfVer, initBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono] | (simp [ValidBpfVer, initBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; omega))
  · (simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; done)
  · (simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; done)
  · (simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; done)
  · grind [ValidBpfVer, stepBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]
  · (simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; done)
  · (simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; done)
  · grind [ValidBpfVer, stepBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]
  · grind [ValidBpfVer, stepBpfVer, bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]
  · (simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; done)
  · (simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; done)
  · (simp_all [bpfMaxStack, bpfMaxFrames, totalStack, allRefs, hasRef, removeFirst, noDupNat, allLt, initBpfVer, stepBpfVer, runBpfVer, ValidBpfVer, bpfVerWitnessOps, hasRef_iff, hasRef_f, hasRef_app, removeFirst_hasRef_len, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, noDupNat_removeFirst, removeFirst_not, totalStack_append, noDupNat_cat, allLt_cat, allLt_removeFirst_p, allLt_mono, allLt_lt, allLt_gp, hasRef_mt, removeFirst_sub, removeFirst_noDupNat_hr, totalStack_app_add, hasRef_app_or, removeFirst_hasRef_z, removeFirst_hasRef_r, noDupNat_removeFirst_u, removeFirst_hasRef_l, hr_lt, hr_app, lt_mono]; done)
  · rename_i s ops h
    exact (mrz ops s).1
  · rename_i s ops h
    exact (mrz ops s).2.1
  · rename_i s ops h
    exact (mrz ops s).2.2.1
  · rename_i s ops h
    exact (mrz ops s).2.2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
