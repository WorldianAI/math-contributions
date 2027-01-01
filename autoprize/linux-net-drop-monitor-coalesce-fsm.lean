/-
  AutoPrize (autoprize.org), problem linux-net-drop-monitor-coalesce-fsm
  Accepted 2026-12-31, proof id 60062, first solver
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
theorem allPosHits_mem (l : List DropPoint) (e : DropPoint) (h : allPosHits l) (hm : e ∈ l) : 1 ≤ e.hits := by
  induction l <;> first | grind [allPosHits] | grind (splits := 20) [allPosHits, Option.isSome]
theorem sumHits_append (l m : List DropPoint) : sumHits (l ++ m) = sumHits l + sumHits m := by
  induction l <;> first | grind [sumHits] | grind (splits := 20) [sumHits, Option.isSome]
theorem allPosHits_append (l m : List DropPoint) : allPosHits (l ++ m) ↔ allPosHits l ∧ allPosHits m := by
  induction l <;> first | grind [allPosHits] | grind (splits := 20) [allPosHits, Option.isSome]
theorem incPcHits_len_le (pc : Nat) (l : List DropPoint) : (incPcHits pc l).length ≤ l.length := by
  induction l <;> first | grind [incPcHits] | grind (splits := 20) [incPcHits, Option.isSome]
theorem incPcHits_len_eq (pc : Nat) (l : List DropPoint) : (incPcHits pc l).length = l.length := by
  induction l <;> first | grind [incPcHits] | grind (splits := 20) [incPcHits, Option.isSome]
theorem allPosHits_incPcHits_p (pc : Nat) (l : List DropPoint) (h : allPosHits l) : allPosHits (incPcHits pc l) := by
  induction l <;> first | grind [incPcHits, allPosHits] | grind (splits := 20) [incPcHits, allPosHits, Option.isSome]
theorem allPosHits_cat (l m : List DropPoint) : allPosHits (l ++ m) ↔ allPosHits l ∧ allPosHits m := by
  induction l <;> first | grind [allPosHits] | grind (splits := 20) [allPosHits, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasId_iff] | grind (splits := 20) [noDupNat, hasId_iff, Option.isSome]
theorem hasPc_ex_pc (k : Nat) (l : List DropPoint) : hasPc k l = true ↔ ∃ e ∈ l, e.pc = k := by
  induction l <;> first | grind [hasPc] | grind (splits := 20) [hasPc, Option.isSome]
theorem hasPc_gx (pc : Nat) (l : List DropPoint) : hasPc pc l = true ↔ ∃ x ∈ l, (x.pc == pc) := by
  induction l <;> first | grind [hasPc] | grind (splits := 20) [hasPc, Option.isSome]
theorem allPosHits_gp  (l : List DropPoint) (x : DropPoint) (h : allPosHits l) (hm : x ∈ l) : (1 ≤ x.hits) := by
  induction l <;> first | grind [allPosHits] | grind (splits := 20) [allPosHits, Option.isSome]
theorem hasId_mt (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app_or (x : Nat) (l m : List Nat) : hasId x (l ++ m) = (hasId x l || hasId x m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasPc_app_or (pc : Nat) (l m : List DropPoint) : hasPc pc (l ++ m) = (hasPc pc l || hasPc pc m) := by
  induction l <;> first | grind [hasPc] | grind (splits := 20) [hasPc, Option.isSome]
theorem sumHits_app_add  (l m : List DropPoint) : sumHits  (l ++ m) = sumHits  l + sumHits  m := by
  induction l <;> first | grind [sumHits] | grind (splits := 20) [sumHits, Option.isSome]
theorem hasId_m_hh (k : Nat) (l : List Nat) : hasId k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a0 t ih => simp only [hasId]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasId_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasId_m_hh]
theorem pointPcs_i_hh (l : List DropPoint) : pointPcs l = l.map (·.pc) := by
  induction l <;> simp_all [pointPcs]
theorem noDupNat_pointPcs_ap_id (a : DropPoint) (l : List DropPoint) (h : noDupNat (pointPcs l)) (h2 : ∀ x ∈ l, x.pc ≠ a.pc) : noDupNat (pointPcs (l ++ [a])) := by
  rw [pointPcs_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem incPcHits_pc_s_hh (pc : Nat) (l : List DropPoint) : ((incPcHits pc l).map (·.pc)).Sublist (l.map (·.pc)) := by
  induction l with
  | nil => simp [incPcHits]
  | cons a0 t ih =>
    simp only [incPcHits, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_pointPcs_incPcHits_id (pc : Nat) (l : List DropPoint) (h : noDupNat (pointPcs l)) : noDupNat (pointPcs (incPcHits pc l)) := by
  rw [pointPcs_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (incPcHits_pc_s_hh pc l)
theorem hp (k : Nat) (l : List DropPoint) : hasId k (pointPcs l) = hasPc k l := by
  induction l <;> grind [hasId, hasPc, pointPcs]
theorem ip (k : Nat) (l : List DropPoint) : pointPcs (incPcHits k l) = pointPcs l := by
  induction l <;> grind [incPcHits, pointPcs]
theorem ih (k : Nat) (l : List DropPoint) (h : hasPc k l = true) : sumHits (incPcHits k l) = sumHits l + 1 := by
  induction l <;> grind [incPcHits, hasPc, sumHits]
theorem hia (k x : Nat) (l : List Nat) : hasId k (l ++ [x]) = (hasId k l || x == k) := by
  induction l <;> grind [hasId]
theorem nda (k : Nat) (l : List Nat) (h : noDupNat l) (h2 : hasId k l = false) : noDupNat (l ++ [k]) := by
  induction l <;> grind [noDupNat, hasId, hia]
theorem pap (l : List DropPoint) (p : DropPoint) : pointPcs (l ++ [p]) = pointPcs l ++ [p.pc] := by
  induction l <;> grind [pointPcs]
theorem gh (k : Nat) (l : List DropPoint) (h : hasPc k l = true) : getPcHits k (incPcHits k l) = getPcHits k l + 1 := by
  induction l with
  | nil => simp [hasPc] at h
  | cons a t ih => simp only [hasPc] at h; simp only [incPcHits]; split
                   · rename_i c; simp only [getPcHits, if_pos c]
                   · rename_i c; rw [if_neg c] at h; simp only [getPcHits, if_neg c, ih h]
--nohint gh

theorem step_ok (s : DropMonState) (op : DropMonOp) (h : ValidDropMon s) : ValidDropMon (stepDropMon s op) := by
  simp only [ValidDropMon] at h
  cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDropMon]); (repeat' apply And.intro) <;> first | omega | grind [ValidDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap] | grind (splits := 20) [ValidDropMon, Option.isSome, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]) | ((skip) <;> grind [ValidDropMon, Option.isSome, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]) | (simp_all [Option.isSome]; grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]) | grind (splits := 25) (ematch := 10) [ValidDropMon, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]))
theorem run_ok (ops : List DropMonOp) : ∀ s, ValidDropMon s → ValidDropMon (runDropMon s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxIn : Nat) : ValidDropMon (initDropMon maxIn) := by
  first | (simp [ValidDropMon, initDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done) | grind [ValidDropMon, initDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap] | (simp [ValidDropMon, initDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; omega)
theorem reach_ok (maxIn : Nat) (ops : List DropMonOp) : ValidDropMon (runDropMon (initDropMon maxIn) ops) := run_ok ops _ (init_ok maxIn)
grind_pattern reach_ok => runDropMon (initDropMon maxIn) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDropMon, initDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done) | grind [ValidDropMon, initDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap] | (simp [ValidDropMon, initDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; omega))
  · (simp_all [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, initDropMon, flushPending, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done)
  · (simp_all [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, initDropMon, flushPending, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done)
  · rename_i s k h h1 h2
    simp only [stepDropMon, h1, h2, Bool.not_true, Bool.false_eq_true, if_false, if_true]; exact gh _ _ h2
  · (simp_all [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, initDropMon, flushPending, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done)
  · (simp_all [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, initDropMon, flushPending, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done)
  · (simp_all [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, initDropMon, flushPending, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done)
  · (simp_all [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, initDropMon, flushPending, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done)
  · (simp_all [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, initDropMon, flushPending, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done)
  · (simp_all [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, initDropMon, flushPending, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done)
  · (simp_all [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, initDropMon, flushPending, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done)
  · (simp_all [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, initDropMon, flushPending, stepDropMon, runDropMon, ValidDropMon, dropMonWitnessOps, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done)
  · rfl
  · grind [ValidDropMon, stepDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]
  · grind [ValidDropMon, stepDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]
  · grind [ValidDropMon, stepDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDropMon]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]))
  · (with_reducible apply run_ok; first | (simp [ValidDropMon, initDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; done) | grind [ValidDropMon, initDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap] | (simp [ValidDropMon, initDropMon, hasId, noDupNat, pointPcs, hasPc, getPcHits, incPcHits, sumHits, allPosHits, flushPending, hasId_iff, hasId_f, hasId_app, allPosHits_mem, sumHits_append, allPosHits_append, incPcHits_len_le, incPcHits_len_eq, allPosHits_incPcHits_p, allPosHits_cat, noDupNat_cat, hasPc_ex_pc, hasPc_gx, allPosHits_gp, hasId_mt, hasId_app_or, hasPc_app_or, sumHits_app_add, noDupNat_pointPcs_ap_id, noDupNat_pointPcs_incPcHits_id, hp, ip, ih, hia, nda, pap]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
