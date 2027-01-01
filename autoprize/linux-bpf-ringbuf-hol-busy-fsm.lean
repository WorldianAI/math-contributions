/-
  AutoPrize (autoprize.org), problem linux-bpf-ringbuf-hol-busy-fsm
  Accepted 2026-12-31, proof id 59784, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumRecSizes_append (l m : List RbRec) : sumRecSizes (l ++ m) = sumRecSizes l + sumRecSizes m := by
  induction l <;> first | grind [sumRecSizes] | grind (splits := 20) [sumRecSizes, Option.isSome]
theorem setStatus_len_le (id : Nat) (st : RecStatus) (l : List RbRec) : (setStatus id st l).length ≤ l.length := by
  induction l <;> first | grind [setStatus] | grind (splits := 20) [setStatus, Option.isSome]
theorem setStatus_len_eq (id : Nat) (st : RecStatus) (l : List RbRec) : (setStatus id st l).length = l.length := by
  induction l <;> first | grind [setStatus] | grind (splits := 20) [setStatus, Option.isSome]
theorem sumRecSizes_setStatus_eq (id : Nat) (st : RecStatus) (l : List RbRec) : sumRecSizes (setStatus id st l) = sumRecSizes l := by
  induction l <;> first | grind [setStatus, sumRecSizes] | grind (splits := 20) [setStatus, sumRecSizes, Option.isSome]
theorem sumRecSizes_setStatus_le (id : Nat) (st : RecStatus) (l : List RbRec) : sumRecSizes (setStatus id st l) ≤ sumRecSizes l := by
  induction l <;> first | grind [setStatus, sumRecSizes] | grind (splits := 20) [setStatus, sumRecSizes, Option.isSome]
theorem hasRecId_ex_id (k : Nat) (l : List RbRec) : hasRecId k l = true ↔ ∃ e ∈ l, e.id = k := by
  induction l <;> first | grind [hasRecId] | grind (splits := 20) [hasRecId, Option.isSome]
theorem allRecValid_cat (k : Nat) (l m : List RbRec) : allRecValid k (l ++ m) ↔ allRecValid k l ∧ allRecValid k m := by
  induction l <;> first | grind [allRecValid] | grind (splits := 20) [allRecValid, Option.isSome]
theorem allRecValid_mono (k j : Nat) (l : List RbRec) (h : allRecValid k l) (hj : k ≤ j) : allRecValid j l := by
  induction l <;> first | grind [allRecValid] | grind (splits := 20) [allRecValid, Option.isSome]
theorem allRecValid_lt_id (k : Nat) (l : List RbRec) (e : RbRec) (h : allRecValid k l) (hm : e ∈ l) : e.id < k := by
  induction l <;> first | grind [allRecValid] | grind (splits := 20) [allRecValid, Option.isSome]
theorem hasRecId_gx (id : Nat) (l : List RbRec) : hasRecId id l = true ↔ ∃ x ∈ l, ((x.id == id)) := by
  induction l <;> first | grind [hasRecId] | grind (splits := 20) [hasRecId, Option.isSome]
theorem hasBusyId_gx (id : Nat) (l : List RbRec) : hasBusyId id l = true ↔ ∃ x ∈ l, ((x.id == id && x.status == .busy)) := by
  induction l <;> first | grind [hasBusyId] | grind (splits := 20) [hasBusyId, Option.isSome]
theorem allRecValid_gp (bound : Nat) (l : List RbRec) : allRecValid bound l ↔ ∀ x ∈ l, (8 ≤ x.size ∧ x.size % 8 = 0 ∧ 1 ≤ x.id ∧ x.id < bound) := by
  induction l <;> first | grind [allRecValid] | grind (splits := 20) [allRecValid, Option.isSome]
theorem sumRecSizes_app_add  (l m : List RbRec) : sumRecSizes  (l ++ m) = sumRecSizes  l + sumRecSizes  m := by
  induction l <;> first | grind [sumRecSizes] | grind (splits := 20) [sumRecSizes, Option.isSome]
theorem hasRecId_app_or (id : Nat) (l m : List RbRec) : hasRecId id (l ++ m) = (hasRecId id l || hasRecId id m) := by
  induction l <;> first | grind [hasRecId] | grind (splits := 20) [hasRecId, Option.isSome]
theorem hasBusyId_app_or (id : Nat) (l m : List RbRec) : hasBusyId id (l ++ m) = (hasBusyId id l || hasBusyId id m) := by
  induction l <;> first | grind [hasBusyId] | grind (splits := 20) [hasBusyId, Option.isSome]
theorem hasRecId_m_hh (k : Nat) (l : List RbRec) : hasRecId k l = false ↔ ∀ e ∈ l, e.id ≠ k := by
  induction l with
  | nil => simp [hasRecId]
  | cons a0 t ih => simp only [hasRecId]; first | grind | (split <;> grind)
theorem recsDistinct_n_hh (l : List RbRec) : (recsDistinct l) ↔ (l.map (·.id)).Nodup := by
  induction l with
  | nil => simp [recsDistinct]
  | cons a0 t ih => simp only [recsDistinct, List.map_cons, List.nodup_cons, List.mem_map, ih, hasRecId_m_hh]; first | done | grind
theorem recsDistinct_ap_id (a : RbRec) (l : List RbRec) (h : recsDistinct l) (h2 : ∀ x ∈ l, x.id ≠ a.id) : recsDistinct (l ++ [a]) := by
  rw [recsDistinct_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setStatus_id_s_hh (id : Nat) (st : RecStatus) (l : List RbRec) : ((setStatus id st l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [setStatus]
  | cons a0 t ih =>
    simp only [setStatus, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem recsDistinct_setStatus_id (id : Nat) (st : RecStatus) (l : List RbRec) (h : recsDistinct l) : recsDistinct (setStatus id st l) := by
  rw [recsDistinct_n_hh] at h ⊢; exact h.sublist (setStatus_id_s_hh id st l)
--w95
theorem bd (n : Nat) (l : List RbRec) (h : allRecValid n l) : hasRecId n l = false := by
  induction l with
  | nil => rfl
  | cons a t ih => have q := ih h.2.2.2.2; have := h.2.2.2.1; simp [hasRecId, q]; omega
theorem hz (k : Nat) (l : List RbRec) (x : RbRec) : hasRecId k (l ++ [x]) = (hasRecId k l || (x.id == k)) := by
  induction l with
  | nil => simp [hasRecId]
  | cons a t ih => simp [hasRecId, ih, Bool.or_assoc]
theorem da (l : List RbRec) (x : RbRec) (h : recsDistinct l) (hx : hasRecId x.id l = false) : recsDistinct (l ++ [x]) := by
  induction l with
  | nil => exact ⟨rfl, trivial⟩
  | cons a t ih => simp only [hasRecId, Bool.or_eq_false_iff] at hx; refine ⟨?_, ih h.2 hx.2⟩; have e := hz a.id t x; rw [h.1] at e; refine e.trans ?_; have := hx.1; simp at this ⊢; omega
theorem db (l : List RbRec) (n m : Nat) (st : RecStatus) (h : recsDistinct l) (hv : allRecValid n l) : recsDistinct (l ++ [{ id := n, size := m, status := st }]) := da _ _ h (bd _ _ hv)
theorem hs (j k : Nat) (st : RecStatus) (l : List RbRec) : hasRecId j (setStatus k st l) = hasRecId j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [setStatus]; split <;> simp [hasRecId, ih]
theorem ds (k : Nat) (st : RecStatus) (l : List RbRec) (h : recsDistinct l) : recsDistinct (setStatus k st l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [setStatus]; split
                   · exact ⟨h.1, h.2⟩
                   · exact ⟨by rw [hs]; exact h.1, ih h.2⟩
theorem vs (n k : Nat) (st : RecStatus) (l : List RbRec) (h : allRecValid n l) : allRecValid n (setStatus k st l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [setStatus]; split
                   · exact h
                   · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
theorem ss (k : Nat) (st : RecStatus) (l : List RbRec) : sumRecSizes (setStatus k st l) = sumRecSizes l ∧ (setStatus k st l).length = l.length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => simp only [setStatus]; split <;> simp [sumRecSizes, ih]
--nohint hz
--nohint da
--nohint hs

theorem step_ok (s : RbState) (op : RbOp) (h : ValidRb s) : ValidRb (stepRb s op) := by
  simp only [ValidRb] at h
  cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRb]); (repeat' apply And.intro) <;> first | omega | grind [ValidRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss] | grind (splits := 20) [ValidRb, Option.isSome, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss, cases RecStatus] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss, cases RecStatus]) | ((skip) <;> grind [ValidRb, Option.isSome, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss, cases RecStatus]) | (simp_all [Option.isSome]; grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]) | grind (splits := 25) (ematch := 10) [ValidRb, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss, cases RecStatus]))
theorem run_ok (ops : List RbOp) : ∀ s, ValidRb s → ValidRb (runRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (slots8 : Nat) : ValidRb (initRb slots8) := by
  first | (simp [ValidRb, initRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done) | grind [ValidRb, initRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss] | (simp [ValidRb, initRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; omega)
theorem reach_ok (slots8 : Nat) (ops : List RbOp) : ValidRb (runRb (initRb slots8) ops) := run_ok ops _ (init_ok slots8)
grind_pattern reach_ok => runRb (initRb slots8) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRb, initRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done) | grind [ValidRb, initRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss] | (simp [ValidRb, initRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; omega))
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · grind [ValidRb, stepRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]
  · grind [ValidRb, stepRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]
  · grind [ValidRb, stepRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]
  · grind [ValidRb, stepRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]
  · grind [ValidRb, stepRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]
  · grind [ValidRb, stepRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]
  · grind [ValidRb, stepRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]
  · grind [ValidRb, stepRb, align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · (simp_all [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, initRb, stepRb, runRb, ValidRb, rbWitnessOps, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [align8, recTotalSize, sumRecSizes, hasRecId, hasBusyId, setStatus, recsDistinct, allRecValid, sumRecSizes_append, setStatus_len_le, setStatus_len_eq, sumRecSizes_setStatus_eq, sumRecSizes_setStatus_le, hasRecId_ex_id, allRecValid_cat, allRecValid_mono, allRecValid_lt_id, hasRecId_gx, hasBusyId_gx, allRecValid_gp, sumRecSizes_app_add, hasRecId_app_or, hasBusyId_app_or, recsDistinct_ap_id, recsDistinct_setStatus_id, bd, db, ds, vs, ss]))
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
