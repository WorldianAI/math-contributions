/-
  AutoPrize (autoprize.org), problem linux-arch-x86-kvm-sev-snp-rmp-pvalidate-fsm
  Accepted 2026-12-31, proof id 59816, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findRmp_mem (k : Nat) (l : List RmpEntry) (e : RmpEntry) (h : findRmp k l = some e) : e ∈ l ∧ e.hpa = k := by
  induction l <;> first | grind [findRmp] | grind (splits := 20) [findRmp, Option.isSome]
theorem findRmp_none (k : Nat) (l : List RmpEntry) (h : findRmp k l = none) : ∀ e ∈ l, e.hpa ≠ k := by
  induction l <;> first | grind [findRmp] | grind (splits := 20) [findRmp, Option.isSome]
theorem findRmp_isNone (k : Nat) (l : List RmpEntry) (h : (findRmp k l).isSome = false) : findRmp k l = none := by
  induction l <;> first | grind [findRmp, Option.isSome] | grind (splits := 20) [findRmp, Option.isSome, Option.isSome]
theorem updateRmp_mem (k : Nat) (fn : RmpEntry → RmpEntry) (l : List RmpEntry) (x : RmpEntry) (h : x ∈ updateRmp k fn l) : x ∈ l ∨ ∃ e, findRmp k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findRmp, updateRmp] | grind (splits := 20) [findRmp, updateRmp, Option.isSome]
theorem updateRmp_same (k : Nat) (fn : RmpEntry → RmpEntry) (l : List RmpEntry) (hf : ∀ e, (fn e).hpa = e.hpa) : findRmp k (updateRmp k fn l) = (findRmp k l).map fn := by
  induction l <;> first | grind [findRmp, updateRmp] | grind (splits := 20) [findRmp, updateRmp, Option.isSome]
theorem updateRmp_other (k j : Nat) (fn : RmpEntry → RmpEntry) (l : List RmpEntry) (hf : ∀ e, (fn e).hpa = e.hpa) (h : j ≠ k) : findRmp j (updateRmp k fn l) = findRmp j l := by
  induction l <;> first | grind [findRmp, updateRmp] | grind (splits := 20) [findRmp, updateRmp, Option.isSome]
theorem updateRmp_length (k : Nat) (fn : RmpEntry → RmpEntry) (l : List RmpEntry) : (updateRmp k fn l).length = l.length := by
  induction l <;> first | grind [updateRmp] | grind (splits := 20) [updateRmp, Option.isSome]
theorem findRmp_gs (hpa : Nat) (l : List RmpEntry) (x : RmpEntry) (h : findRmp hpa l = some x) : x ∈ l ∧ (x.hpa == hpa) := by
  induction l <;> first | grind [findRmp] | grind (splits := 20) [findRmp, Option.isSome]
theorem findRmp_gn (hpa : Nat) (l : List RmpEntry) (h : findRmp hpa l = none) : ∀ x ∈ l, ¬(x.hpa == hpa) := by
  induction l <;> first | grind [findRmp] | grind (splits := 20) [findRmp, Option.isSome]
theorem hasOtherAssignedGpa_gx (asid gpa selfHpa : Nat) (l : List RmpEntry) : hasOtherAssignedGpa asid gpa selfHpa l = true ↔ ∃ x ∈ l, ((x.assigned && x.asid == asid && x.gpa == gpa && x.hpa != selfHpa)) := by
  induction l <;> first | grind [hasOtherAssignedGpa] | grind (splits := 20) [hasOtherAssignedGpa, Option.isSome]
theorem hasOtherAssignedGpa_app_or (asid gpa selfHpa : Nat) (l m : List RmpEntry) : hasOtherAssignedGpa asid gpa selfHpa (l ++ m) = (hasOtherAssignedGpa asid gpa selfHpa l || hasOtherAssignedGpa asid gpa selfHpa m) := by
  induction l <;> first | grind [hasOtherAssignedGpa] | grind (splits := 20) [hasOtherAssignedGpa, Option.isSome]
theorem noDupHpas_n_hh (l : List RmpEntry) : (noDupHpas l) ↔ (l.map (·.hpa)).Nodup := by
  induction l with
  | nil => simp [noDupHpas]
  | cons a0 t ih => simp only [noDupHpas, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupHpas_ap_id (a : RmpEntry) (l : List RmpEntry) (h : noDupHpas l) (h2 : ∀ x ∈ l, x.hpa ≠ a.hpa) : noDupHpas (l ++ [a]) := by
  rw [noDupHpas_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateRmp_hpa_s_hh (hpa : Nat) (f : RmpEntry → RmpEntry) (l : List RmpEntry) (hf_f : ∀ x, (f x).hpa = x.hpa) : ((updateRmp hpa f l).map (·.hpa)).Sublist (l.map (·.hpa)) := by
  induction l with
  | nil => simp [updateRmp]
  | cons a0 t ih =>
    simp only [updateRmp, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupHpas_updateRmp_id (hpa : Nat) (f : RmpEntry → RmpEntry) (l : List RmpEntry) (hf_f : ∀ x, (f x).hpa = x.hpa) (h : noDupHpas l) : noDupHpas (updateRmp hpa f l) := by
  rw [noDupHpas_n_hh] at h ⊢; exact h.sublist (updateRmp_hpa_s_hh hpa f l hf_f)
--w95
theorem um (k : Nat) (f : RmpEntry → RmpEntry) (l : List RmpEntry) (h : noDupHpas l) (x : RmpEntry) (hx : x ∈ updateRmp k f l) : (x ∈ l ∧ x.hpa ≠ k) ∨ ∃ y ∈ l, y.hpa = k ∧ x = f y := by
  induction l with
  | nil => simp [updateRmp] at hx
  | cons a t ih =>
    simp only [updateRmp] at hx; split at hx <;> rename_i c <;> simp at c <;> rcases List.mem_cons.1 hx with q | q
    · exact Or.inr ⟨a, by simp, c, q⟩
    · have := h.1 x q; exact Or.inl ⟨by simp [q], by omega⟩
    · exact Or.inl ⟨by simp [q], by rw [q]; exact c⟩
    · rcases ih h.2 q with ⟨r, s⟩ | ⟨y, r, s⟩
      · exact Or.inl ⟨by simp [r], s⟩
      · exact Or.inr ⟨y, by simp [r], s⟩
theorem ud (k : Nat) (f : RmpEntry → RmpEntry) (hf : ∀ x, (f x).hpa = x.hpa) (l : List RmpEntry) (h : noDupHpas l) : noDupHpas (updateRmp k f l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    simp only [updateRmp]; split
    · exact ⟨fun x hx => by rw [hf]; exact h.1 x hx, h.2⟩
    · refine ⟨fun x hx => ?_, ih h.2⟩
      rcases um _ _ _ h.2 _ hx with ⟨r, _⟩ | ⟨y, r, _, s⟩
      · exact h.1 x r
      · rw [s, hf]; exact h.1 y r
theorem ho (a g k : Nat) (l : List RmpEntry) (h : hasOtherAssignedGpa a g k l = false) (x : RmpEntry) (hx : x ∈ l) : x.assigned = true → x.asid = a → x.gpa = g → x.hpa = k := by
  induction l with
  | nil => simp at hx
  | cons b t ih => simp only [hasOtherAssignedGpa, Bool.or_eq_false_iff] at h; rcases List.mem_cons.1 hx with q | q
                   · subst q; intro p q r; have := h.1; simp [p, q, r] at this; exact this
                   · exact ih h.2 q
theorem fd (k : Nat) (l : List RmpEntry) (e : RmpEntry) (h : findRmp k l = some e) (hd : noDupHpas l) (y : RmpEntry) (hy : y ∈ l) (hk : y.hpa = k) : y = e := by
  induction l with
  | nil => simp at hy
  | cons a t ih => simp only [findRmp] at h; split at h <;> rename_i c <;> simp at c <;> rcases List.mem_cons.1 hy with q | q
                   · cases h; exact q
                   · have := hd.1 y q; omega
                   · rw [q] at hk; exact absurd hk c
                   · exact ih h hd.2 q
--nohint ud
--stepalt refine ud _ _ ?_ _ h.1; intro x; rfl
theorem mz (n : Nat) : (∀ e ∈ mkRmpEntries n, e.hpa < n ∧ e.assigned = false ∧ e.asid = 0 ∧ e.validated = false) ∧ noDupHpas (mkRmpEntries n) := by
  induction n with
  | zero => exact ⟨by simp [mkRmpEntries], trivial⟩
  | succ n ih => refine ⟨fun e he => ?_, fun e he => ?_, ih.2⟩
                 · rcases List.mem_cons.1 he with g | g
                   · rw [g]; simp
                   · have := ih.1 e g; exact ⟨by omega, this.2⟩
                 · have := (ih.1 e he).1; dsimp only; omega
theorem iz (n : Nat) : ValidRmp (initRmp n) := by
  have q := mz n; refine ⟨q.2, fun e he _ => ⟨(q.1 e he).2.2.2, (q.1 e he).2.2.1⟩, fun e he g => ?_, fun e he g => ?_, fun e _ he _ g => ?_⟩
  · have := (q.1 e he).2.1; rw [this] at g; cases g
  · have := (q.1 e he).2.2.2; rw [this] at g; cases g
  · have := (q.1 e he).2.1; rw [this] at g; cases g
--nohint mz
--nohint iz

theorem step_ok (s : SevRmpState) (op : SevRmpOp) (h : ValidRmp s) : ValidRmp (stepRmp s op) := by
  simp only [ValidRmp] at h
  cases op <;> (try simp only [stepRmp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRmp]); (repeat' apply And.intro) <;> first | omega | (refine ud _ _ ?_ _ h.1; intro x; rfl) | grind [ValidRmp, mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd] | grind (splits := 20) [ValidRmp, Option.isSome, mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRmp, mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]) | ((skip) <;> grind [ValidRmp, Option.isSome, mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]) | (simp_all [Option.isSome]; grind [mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]) | grind (splits := 25) (ematch := 10) [ValidRmp, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]))
theorem run_ok (ops : List SevRmpOp) : ∀ s, ValidRmp s → ValidRmp (runRmp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List SevRmpOp) : ∀ s, ValidRmp s → ValidRmp (runRmp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops
    exact rz ops _ (iz n)
  · grind [ValidRmp, stepRmp, mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]
  · grind [ValidRmp, stepRmp, mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]
  · (simp_all [mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, initRmp, stepRmp, runRmp, ValidRmp, rmpWitnessTrace, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]; done)
  · (simp_all [mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, initRmp, stepRmp, runRmp, ValidRmp, rmpWitnessTrace, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]; done)
  · grind [ValidRmp, stepRmp, mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]
  · grind [ValidRmp, stepRmp, mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]
  · (simp_all [mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, initRmp, stepRmp, runRmp, ValidRmp, rmpWitnessTrace, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]; done)
  · (simp_all [mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, initRmp, stepRmp, runRmp, ValidRmp, rmpWitnessTrace, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]; done)
  · (simp_all [mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, initRmp, stepRmp, runRmp, ValidRmp, rmpWitnessTrace, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]; done)
  · (simp_all [mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, initRmp, stepRmp, runRmp, ValidRmp, rmpWitnessTrace, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]; done)
  · (simp_all [mkRmpEntries, findRmp, updateRmp, hasOtherAssignedGpa, noDupHpas, initRmp, stepRmp, runRmp, ValidRmp, rmpWitnessTrace, findRmp_mem, findRmp_none, findRmp_isNone, updateRmp_mem, updateRmp_same, updateRmp_other, updateRmp_length, findRmp_gs, findRmp_gn, hasOtherAssignedGpa_gx, hasOtherAssignedGpa_app_or, noDupHpas_ap_id, noDupHpas_updateRmp_id, um, ho, fd]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
