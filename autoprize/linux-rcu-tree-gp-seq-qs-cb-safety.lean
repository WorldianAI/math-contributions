/-
  AutoPrize (autoprize.org), problem linux-rcu-tree-gp-seq-qs-cb-safety
  Accepted 2026-12-31, proof id 60904, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
--auto
theorem SC (s : RcuState) (c : RcuCpu) (v : CpuRcu) (h : ValidRcu s) (k : CpuSafe s.gpSeq v) : ValidRcu (setCpu s c v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases c <;> exact ⟨h1, h2, h3, h4, fun c' => by cases c' <;> first | exact k | exact h5 .c0 | exact h5 .c1 | exact h5 .c2, h6⟩
theorem sn (g : Nat) : rcuSeqSnap g % 4 = 0 ∧ g < rcuSeqSnap g ∧ ¬ (g % 4 = 1 ∧ g + 3 = rcuSeqSnap g) := by simp only [rcuSeqSnap]; omega
theorem fl (n : Nat) (l : List RcuCb) : (l.filter (fun cb => decide (n < cb.targetGp))).length + (l.filter (fun cb => decide (cb.targetGp ≤ n))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [List.filter_cons, decide_eq_true_eq]; by_cases z : n < a.targetGp
                   · rw [if_pos z, if_neg (by omega)]; simp only [List.length_cons]; omega
                   · rw [if_neg z, if_pos (by omega)]; simp only [List.length_cons]; omega
theorem step_ok (s : RcuState) (o : RcuOp) (h : ValidRcu s) : ValidRcu (stepRcu s o) := by
  have h0 := h; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases o with
  | readLock c =>
    refine SC s c _ h0 ?_; have k := h5 c; split
    · exact ⟨⟨fun e => (by cases e), fun e => (by cases e)⟩, fun g e => by cases e; have := sn s.gpSeq; exact ⟨this.2.1, fun e => absurd e this.2.2⟩⟩
    · rename_i z; simp only [beq_iff_eq] at z; exact ⟨⟨fun e => (by simp at e), fun e => absurd (k.1.2 e) z⟩, k.2⟩
  | readUnlock c =>
    have k := h5 c; simp only [stepRcu]; split
    · exact h0
    · split
      · exact SC s c _ h0 ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun g e => (by cases e)⟩
      · rename_i z y; simp only [beq_iff_eq] at z y; exact SC s c _ h0 ⟨⟨fun e => (by simp only [] at e; omega), fun e => absurd (k.1.2 e) z⟩, k.2⟩
  | startGp =>
    simp only [stepRcu]; split
    · rename_i z; simp only [beq_iff_eq] at z
      have S : ∀ v, CpuSafe s.gpSeq v → CpuSafe (s.gpSeq + 1) { v with qsPending := true } := by
        intro v k; refine ⟨k.1, fun g e => ⟨?_, fun _ => rfl⟩⟩
        have a := (k.2 g e).1; have b := sn g; omega
      exact ⟨by simp only []; omega, by simp only []; omega, by simp only []; omega, by simp only []; omega, fun c => match c with | .c0 => S _ (h5 .c0) | .c1 => S _ (h5 .c1) | .c2 => S _ (h5 .c2), h6⟩
    · exact h0
  | reportQs c =>
    have k := h5 c; simp only [stepRcu]; split
    · split
      · exact h0
      · rename_i z; split
        · have n := k.1.1 (by omega); exact SC s c _ h0 ⟨k.1, fun g e => by rw [n] at e; cases e⟩
        · exact h0
    · exact h0
  | endGp =>
    simp only [stepRcu]; split
    · rename_i z; simp only [Bool.and_eq_true, beq_iff_eq, allQsReported, Bool.not_eq_true'] at z; obtain ⟨z, ⟨z0, z1⟩, z2⟩ := z
      have S : ∀ v, CpuSafe s.gpSeq v → v.qsPending = false → CpuSafe (s.gpSeq + 3) v := by
        intro v k q; refine ⟨k.1, fun g e => ?_⟩
        have a := k.2 g e; have b := sn g
        have n : s.gpSeq + 3 ≠ rcuSeqSnap g := fun e => by have := a.2 ⟨z, e⟩; rw [q] at this; cases this
        exact ⟨by omega, fun e => by omega⟩
      exact ⟨by simp only []; omega, by simp only []; omega, by simp only []; omega, by simp only []; omega, fun c => match c with | .c0 => S _ (h5 .c0) z0 | .c1 => S _ (h5 .c1) z1 | .c2 => S _ (h5 .c2) z2, h6⟩
    · exact h0
  | callRcu i => exact ⟨h1, h2, h3, h4, h5, by simp only [stepRcu, List.length_append, List.length_cons, List.length_nil]; omega⟩
  | invokeReady => exact ⟨h1, h2, h3, h4, h5, by have := fl s.gpSeq s.pendingCbs; simp only [stepRcu]; omega⟩
theorem ini : ValidRcu initRcu := by
  refine ⟨Or.inl rfl, rfl, Nat.le_refl _, by decide, fun c => ?_, rfl⟩
  cases c <;> exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun g e => (by cases e)⟩
def M (s t : RcuState) : Prop := s.gpSeq ≤ t.gpSeq ∧ s.gpStartTotal ≤ t.gpStartTotal ∧ s.gpEndTotal ≤ t.gpEndTotal ∧ s.cbEnqTotal ≤ t.cbEnqTotal ∧ s.cbInvokedTotal ≤ t.cbInvokedTotal ∧ s.qsBlockedTotal ≤ t.qsBlockedTotal
theorem mr (s : RcuState) : M s s := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
theorem ms (s : RcuState) (c : RcuCpu) (v : CpuRcu) : M s (setCpu s c v) := by cases c <;> exact mr s
theorem m1 (s : RcuState) (o : RcuOp) : M s (stepRcu s o) := by
  cases o <;> simp only [stepRcu] <;> repeat' split
  all_goals first | exact ms _ _ _ | exact mr s | (simp only [M]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
theorem mm (ops : List RcuOp) (s : RcuState) : M s (runRcu s ops) := by
  induction ops generalizing s with
  | nil => exact mr s
  | cons o t ih => have a := m1 s o; have b := ih (stepRcu s o)
                   exact ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2.1 b.2.1, Nat.le_trans a.2.2.1 b.2.2.1, Nat.le_trans a.2.2.2.1 b.2.2.2.1, Nat.le_trans a.2.2.2.2.1 b.2.2.2.2.1, Nat.le_trans a.2.2.2.2.2 b.2.2.2.2.2⟩



theorem run_ok (ops : List RcuOp) : ∀ s, ValidRcu s → ValidRcu (runRcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRcu (initRcu ) := by
  first | (simp [ValidRcu, initRcu, rcuSeqSnap, getCpu, setCpu, initCpu, allQsReported, CpuSafe, SC, sn, ini, mr, ms, m1, mm]; done) | grind [ValidRcu, initRcu, rcuSeqSnap, getCpu, setCpu, initCpu, allQsReported, CpuSafe, SC, sn, ini, mr, ms, m1, mm] | (simp [ValidRcu, initRcu, rcuSeqSnap, getCpu, setCpu, initCpu, allQsReported, CpuSafe, SC, sn, ini, mr, ms, m1, mm]; omega)
theorem reach_ok  (ops : List RcuOp) : ValidRcu (runRcu (initRcu ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRcu (initRcu ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · rename_i ops c g0 g st e l; have := (((run_ok ops _ ini).2.2.2.2.1 c).2 g0 e).1; show (runRcu initRcu ops).gpSeq < _; simp only [rcuSeqSnap] at this ⊢; omega
  · (simp_all [rcuSeqSnap, getCpu, setCpu, initCpu, initRcu, allQsReported, stepRcu, runRcu, CpuSafe, ValidRcu, rcuWitnessTrace, SC, sn, ini, mr, ms, m1, mm]; done)
  · (simp_all [rcuSeqSnap, getCpu, setCpu, initCpu, initRcu, allQsReported, stepRcu, runRcu, CpuSafe, ValidRcu, rcuWitnessTrace, SC, sn, ini, mr, ms, m1, mm]; done)
  · ((try simp only [ValidRcu, stepRcu] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, rcuSeqSnap, getCpu, setCpu, initCpu, allQsReported, CpuSafe, SC, sn, ini, mr, ms, m1, mm, cases RcuCpu])
  · exact (mm _ _).1
  · exact (mm _ _).2.1
  · exact (mm _ _).2.2.1
  · exact (mm _ _).2.2.2.1
  · exact (mm _ _).2.2.2.2.1
  · exact (mm _ _).2.2.2.2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
