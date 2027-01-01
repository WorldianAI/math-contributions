/-
  AutoPrize (autoprize.org), problem linux-net-drr-deficit-rotation-fsm
  Accepted 2026-12-31, proof id 59740, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasId_iff (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_f (k : Nat) (l : List Nat) (h : hasId k l = false) : k ∉ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app (k : Nat) (l m : List Nat) : hasId k (l ++ m) = (hasId k l || hasId k m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem allPos_mem (l : List Nat) (e : Nat) (h : allPos l) (hm : e ∈ l) : 1 ≤ e := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem allClassesValid_mem (l : List DrrClass) (e : DrrClass) (h : allClassesValid l) (hm : e ∈ l) : 1 ≤ e.quantum ∧ e.q ≠ [] ∧ allPos e.q := by
  induction l <;> first | grind [allClassesValid] | grind (splits := 20) [allClassesValid, Option.isSome]
theorem sumNat_append (l m : List Nat) : sumNat (l ++ m) = sumNat l + sumNat m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem sumClassPkts_append (l m : List DrrClass) : sumClassPkts (l ++ m) = sumClassPkts l + sumClassPkts m := by
  induction l <;> first | grind [sumClassPkts] | grind (splits := 20) [sumClassPkts, Option.isSome]
theorem sumClassBytes_append (l m : List DrrClass) : sumClassBytes (l ++ m) = sumClassBytes l + sumClassBytes m := by
  induction l <;> first | grind [sumClassBytes] | grind (splits := 20) [sumClassBytes, Option.isSome]
theorem allPos_append (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem allClassesValid_append (l m : List DrrClass) : allClassesValid (l ++ m) ↔ allClassesValid l ∧ allClassesValid m := by
  induction l <;> first | grind [allClassesValid] | grind (splits := 20) [allClassesValid, Option.isSome]
theorem appendPktToClass_len_le (cid b : Nat) (l : List DrrClass) : (appendPktToClass cid b l).length ≤ l.length := by
  induction l <;> first | grind [appendPktToClass] | grind (splits := 20) [appendPktToClass, Option.isSome]
theorem appendPktToClass_len_eq (cid b : Nat) (l : List DrrClass) : (appendPktToClass cid b l).length = l.length := by
  induction l <;> first | grind [appendPktToClass] | grind (splits := 20) [appendPktToClass, Option.isSome]
theorem allPos_cat (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem allClassesValid_cat (l m : List DrrClass) : allClassesValid (l ++ m) ↔ allClassesValid l ∧ allClassesValid m := by
  induction l <;> first | grind [allClassesValid] | grind (splits := 20) [allClassesValid, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasId_iff] | grind (splits := 20) [noDupNat, hasId_iff, Option.isSome]
theorem hasClass_ex_cid (k : Nat) (l : List DrrClass) : hasClass k l = true ↔ ∃ e ∈ l, e.cid = k := by
  induction l <;> first | grind [hasClass] | grind (splits := 20) [hasClass, Option.isSome]
theorem allPos_gp  (l : List Nat) (x : Nat) (h : allPos l) (hm : x ∈ l) : (1 ≤ x) := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem hasClass_gx (cid : Nat) (l : List DrrClass) : hasClass cid l = true ↔ ∃ x ∈ l, (x.cid == cid) := by
  induction l <;> first | grind [hasClass] | grind (splits := 20) [hasClass, Option.isSome]
theorem allClassesValid_gp  (l : List DrrClass) (x : DrrClass) (h : allClassesValid l) (hm : x ∈ l) : (1 ≤ x.quantum ∧ x.q ≠ [] ∧ allPos x.q) := by
  induction l <;> first | grind [allClassesValid] | grind (splits := 20) [allClassesValid, Option.isSome]
theorem hasId_mt (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem sumNat_app_add  (l m : List Nat) : sumNat  (l ++ m) = sumNat  l + sumNat  m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem hasId_app_or (x : Nat) (l m : List Nat) : hasId x (l ++ m) = (hasId x l || hasId x m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasClass_app_or (cid : Nat) (l m : List DrrClass) : hasClass cid (l ++ m) = (hasClass cid l || hasClass cid m) := by
  induction l <;> first | grind [hasClass] | grind (splits := 20) [hasClass, Option.isSome]
theorem sumClassPkts_app_add  (l m : List DrrClass) : sumClassPkts  (l ++ m) = sumClassPkts  l + sumClassPkts  m := by
  induction l <;> first | grind [sumClassPkts] | grind (splits := 20) [sumClassPkts, Option.isSome]
theorem sumClassBytes_app_add  (l m : List DrrClass) : sumClassBytes  (l ++ m) = sumClassBytes  l + sumClassBytes  m := by
  induction l <;> first | grind [sumClassBytes] | grind (splits := 20) [sumClassBytes, Option.isSome]
theorem classIds_i_hh (l : List DrrClass) : classIds l = l.map (·.cid) := by
  induction l <;> simp_all [classIds]
theorem hasId_m_hh (k : Nat) (l : List Nat) : hasId k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a0 t ih => simp only [hasId]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasId_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasId_m_hh]
theorem appendPktToClass_cid_s_hh (cid b : Nat) (l : List DrrClass) : ((appendPktToClass cid b l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [appendPktToClass]
  | cons a0 t ih =>
    simp only [appendPktToClass, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_classIds_ap_id (a : DrrClass) (l : List DrrClass) (h : noDupNat (classIds l)) (h2 : ∀ x ∈ l, x.cid ≠ a.cid) : noDupNat (classIds (l ++ [a])) := by
  rw [classIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem noDupNat_classIds_appendPktToClass_id (cid b : Nat) (l : List DrrClass) (h : noDupNat (classIds l)) : noDupNat (classIds (appendPktToClass cid b l)) := by
  rw [classIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (appendPktToClass_cid_s_hh cid b l)
theorem sa (a b : List Nat) : sumNat (a ++ b) = sumNat a + sumNat b := by
  induction a with
  | nil => simp [sumNat]
  | cons x t ih => simp only [List.cons_append, sumNat, ih]; omega
theorem pa (a b : List Nat) : allPos (a ++ b) ↔ allPos a ∧ allPos b := by
  induction a with
  | nil => simp [allPos]
  | cons x t ih => simp only [List.cons_append, allPos, ih, and_assoc]
theorem q1 (k b : Nat) (l : List DrrClass) (hb : ¬ (b == 0) = true) (h : allClassesValid l) : allClassesValid (appendPktToClass k b l) := by
  induction l with
  | nil => exact h
  | cons c t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h; simp only [appendPktToClass]; split
    · refine ⟨h1, by simp, ?_, h4⟩; simp at hb; exact (pa _ _).2 ⟨h3, by simp [allPos]; omega⟩
    · exact ⟨h1, h2, h3, ih h4⟩
theorem q2 (k b : Nat) (l : List DrrClass) (h : hasClass k l = true) : sumClassPkts (appendPktToClass k b l) = sumClassPkts l + 1 ∧ sumClassBytes (appendPktToClass k b l) = sumClassBytes l + b := by
  induction l with
  | nil => simp [hasClass] at h
  | cons c t ih =>
    simp only [hasClass] at h; simp only [appendPktToClass]; split at h
    · rename_i d; simp only [d, if_true, sumClassPkts, sumClassBytes, sa, sumNat, List.length_append, List.length_cons, List.length_nil]; omega
    · rename_i d; have := ih h; simp only [d, Bool.false_eq_true, if_false, sumClassPkts, sumClassBytes]; omega
theorem q3 (k b : Nat) (l : List DrrClass) : classIds (appendPktToClass k b l) = classIds l := by
  induction l with
  | nil => rfl
  | cons c t ih => simp only [appendPktToClass]; split <;> simp [classIds, ih]
theorem hc (k : Nat) (l : List DrrClass) : hasId k (classIds l) = hasClass k l := by
  induction l with
  | nil => rfl
  | cons c t ih => simp only [classIds, hasId, hasClass, ih]
theorem hi (k : Nat) (l : List DrrClass) (x : DrrClass) : hasId k (classIds (l ++ [x])) = (hasId k (classIds l) || x.cid == k) := by
  induction l with
  | nil => simp only [List.nil_append, classIds, hasId]; split <;> simp_all
  | cons c t ih => simp only [List.cons_append, classIds, hasId, ih]; split <;> simp_all
theorem q4 (l : List DrrClass) (x : DrrClass) (h : noDupNat (classIds l)) (h2 : hasId x.cid (classIds l) = false) : noDupNat (classIds (l ++ [x])) := by
  induction l with
  | nil => simp [classIds, noDupNat, hasId]
  | cons c t ih =>
    simp only [classIds, noDupNat, hasId] at h h2; split at h2
    · cases h2
    · rename_i d; simp only [List.cons_append, classIds, noDupNat, hi, h.1, ih h.2 h2, and_true, Bool.false_or]
      simp at d ⊢; omega
theorem q5 (l : List DrrClass) (x : DrrClass) : sumClassPkts (l ++ [x]) = sumClassPkts l + x.q.length ∧ sumClassBytes (l ++ [x]) = sumClassBytes l + sumNat x.q ∧ (allClassesValid (l ++ [x]) ↔ allClassesValid l ∧ 1 ≤ x.quantum ∧ x.q ≠ [] ∧ allPos x.q) := by
  induction l with
  | nil => simp [sumClassPkts, sumClassBytes, allClassesValid]
  | cons c t ih => obtain ⟨i, j, k⟩ := ih; simp only [List.cons_append, sumClassPkts, sumClassBytes, allClassesValid, i, j, k, and_assoc]; exact ⟨by omega, by omega, trivial⟩

theorem step_ok (s : DrrState) (op : DrrOp) (h : ValidDrr s) : ValidDrr (stepDrr s op) := by
  simp only [ValidDrr] at h
  cases op <;> (try simp only [stepDrr]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDrr]); (repeat' apply And.intro) <;> first | omega | grind [ValidDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5] | grind (splits := 20) [ValidDrr, Option.isSome, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]) | ((skip) <;> grind [ValidDrr, Option.isSome, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]) | (simp_all [Option.isSome]; grind [sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]) | grind (splits := 25) (ematch := 10) [ValidDrr, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]))
theorem run_ok (ops : List DrrOp) : ∀ s, ValidDrr s → ValidDrr (runDrr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limIn : Nat) : ValidDrr (initDrr limIn) := by
  first | (simp [ValidDrr, initDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; done) | grind [ValidDrr, initDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5] | (simp [ValidDrr, initDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; omega)
theorem reach_ok (limIn : Nat) (ops : List DrrOp) : ValidDrr (runDrr (initDrr limIn) ops) := run_ok ops _ (init_ok limIn)
grind_pattern reach_ok => runDrr (initDrr limIn) ops

theorem mo1 (s : DrrState) (o : DrrOp) : s.enqueued ≤ (stepDrr s o).enqueued ∧ s.sent ≤ (stepDrr s o).sent ∧ s.dropped ≤ (stepDrr s o).dropped ∧ s.quantumRotations ≤ (stepDrr s o).quantumRotations := by
  cases o <;> simp only [stepDrr] <;> (repeat' split) <;> simp
theorem mo2 (ops : List DrrOp) : ∀ s : DrrState, s.enqueued ≤ (runDrr s ops).enqueued ∧ s.sent ≤ (runDrr s ops).sent ∧ s.dropped ≤ (runDrr s ops).dropped ∧ s.quantumRotations ≤ (runDrr s ops).quantumRotations := by
  induction ops with
  | nil => intro s; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons o t ih => intro s; have a := mo1 s o; have b := ih (stepDrr s o); simp only [runDrr]; omega
--nohint mo1
--nohint mo2

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDrr, initDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; done) | grind [ValidDrr, initDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5] | (simp [ValidDrr, initDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; omega))
  · (simp_all [sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; done)
  · (simp_all [sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; done)
  · (simp_all [sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; done)
  · (simp_all [sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; done)
  · (simp_all [sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; done)
  · (simp_all [sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; done)
  · (simp_all [sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; done)
  · (simp_all [sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, initDrr, stepDrr, runDrr, ValidDrr, drrWitnessOps, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]; done)
  · grind [ValidDrr, stepDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]
  · grind [ValidDrr, stepDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]
  · grind [ValidDrr, stepDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]
  · grind [ValidDrr, stepDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]
  · grind [ValidDrr, stepDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]
  · grind [ValidDrr, stepDrr, sumNat, allPos, hasId, noDupNat, classIds, hasClass, sumClassPkts, sumClassBytes, allClassesValid, appendPktToClass, hasId_iff, hasId_f, hasId_app, allPos_mem, allClassesValid_mem, sumNat_append, sumClassPkts_append, sumClassBytes_append, allPos_append, allClassesValid_append, appendPktToClass_len_le, appendPktToClass_len_eq, allPos_cat, allClassesValid_cat, noDupNat_cat, hasClass_ex_cid, allPos_gp, hasClass_gx, allClassesValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasClass_app_or, sumClassPkts_app_add, sumClassBytes_app_add, noDupNat_classIds_ap_id, noDupNat_classIds_appendPktToClass_id, sa, pa, q1, q2, q3, hc, hi, q4, q5]
  · exact (mo2 _ _).1
  · exact (mo2 _ _).2.1
  · exact (mo2 _ _).2.2.1
  · exact (mo2 _ _).2.2.2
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
