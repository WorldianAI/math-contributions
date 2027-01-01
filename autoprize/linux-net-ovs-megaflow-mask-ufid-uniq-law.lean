/-
  AutoPrize (autoprize.org), problem linux-net-ovs-megaflow-mask-ufid-uniq-law
  Accepted 2026-12-31, proof id 59664, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasUfid_ex_ufid (k : Nat) (l : List FlowEntry) : hasUfid k l = true ↔ ∃ e ∈ l, e.ufid = k := by
  induction l <;> first | grind [hasUfid] | grind (splits := 20) [hasUfid, Option.isSome]
theorem hasUfid_gx (ufid : Nat) (l : List FlowEntry) : hasUfid ufid l = true ↔ ∃ x ∈ l, (x.ufid == ufid) := by
  induction l <;> first | grind [hasUfid] | grind (splits := 20) [hasUfid, Option.isSome]
theorem hasUfid_app_or (ufid : Nat) (l m : List FlowEntry) : hasUfid ufid (l ++ m) = (hasUfid ufid l || hasUfid ufid m) := by
  induction l <;> first | grind [hasUfid] | grind (splits := 20) [hasUfid, Option.isSome]
theorem hu (u : Nat) (l : List FlowEntry) : hasUfid u l = false ↔ ∀ f ∈ l, f.ufid ≠ u := by
  induction l <;> simp_all [hasUfid]
theorem nu (l : List FlowEntry) : noDupUfid l ↔ l.Pairwise (fun a b => a.ufid ≠ b.ufid) := by
  induction l with
  | nil => simp [noDupUfid]
  | cons a t ih => simp only [noDupUfid, List.pairwise_cons, ih, hu]; exact ⟨fun h => ⟨fun x hx e => h.1 x hx e.symm, h.2⟩, fun h => ⟨fun x hx e => h.1 x hx e.symm, h.2⟩⟩
theorem nm (l : List FlowMask) : noDupMasks l ↔ l.Pairwise (fun a b => a ≠ b) := by
  induction l with
  | nil => simp [noDupMasks]
  | cons a t ih =>
    simp only [noDupMasks, List.pairwise_cons, ih]
    refine and_congr_left fun _ => ?_
    constructor
    · intro h x hx e; subst e; simp [hx] at h
    · intro h; cases c : t.contains a with
      | false => rfl
      | true => exact absurd rfl (h a (by simpa using c))
theorem io1 (t : FlowTable) (u : Nat) (m : FlowMask) (k : FlowKey) (a : Nat) (h : noDupUfid t.flows) : noDupUfid ((insertFlow t u m k a).getD t).flows := by
  simp only [insertFlow]; split
  · exact h
  · rename_i c; split
    · exact h
    · show noDupUfid (t.flows ++ [_])
      rw [nu] at *; refine List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy; simp at hy; subst hy
      exact (hu _ _).1 (by simpa using c) x hx
theorem io2 (t : FlowTable) (u : Nat) (m : FlowMask) (k : FlowKey) (a : Nat) (h : noDupMasks t.masks) : noDupMasks ((insertFlow t u m k a).getD t).masks := by
  simp only [insertFlow]; split
  · exact h
  · split
    · exact h
    · dsimp only [Option.getD]; split
      · exact h
      · rename_i c
        rw [nm] at *; refine List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, ?_⟩
        intro x hx y hy e; simp at hy; subst hy; subst e; exact c (by simpa using hx)
theorem ro1 (t : FlowTable) (u : Nat) (h : noDupUfid t.flows) : noDupUfid (removeFlow t u).flows := by
  rw [nu] at *; exact h.sublist List.filter_sublist
theorem ro2 (t : FlowTable) (u : Nat) (h : noDupMasks t.masks) : noDupMasks (removeFlow t u).masks := by
  rw [nm] at *; exact h.sublist List.filter_sublist
theorem lk (fl : List FlowEntry) (p : FlowKey) (f : FlowEntry) (ms : List FlowMask) (h : lookupMasks fl p ms = some f) : f ∈ fl ∧ f.mask ∈ ms ∧ f.maskedKey = applyMask f.mask p := by
  induction ms with
  | nil => simp [lookupMasks] at h
  | cons a t ih =>
    simp only [lookupMasks] at h; split at h
    · rename_i g e; simp at h; subst h
      have h1 := List.mem_of_find?_eq_some e
      have h2 := List.find?_some e
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨h1, by rw [h2.1]; simp, by rw [h2.1]; exact h2.2⟩
    · have := ih h; exact ⟨this.1, List.mem_cons_of_mem _ this.2.1, this.2.2⟩
--nohint hu
--nohint nu
--nohint nm
--nohint lk

theorem step_ok (s : FlowTable) (op : OvsOp) (h : ValidFlowTable s) : ValidFlowTable (stepOvs s op) := by
  simp only [ValidFlowTable] at h
  cases op <;> (try simp only [stepOvs]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFlowTable]); (repeat' apply And.intro) <;> first | omega | grind [ValidFlowTable, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2] | grind (splits := 20) [ValidFlowTable, Option.isSome, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidFlowTable, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]) | ((skip) <;> grind [ValidFlowTable, Option.isSome, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]) | (simp_all [Option.isSome]; grind [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]) | grind (splits := 25) (ematch := 10) [ValidFlowTable, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]))
theorem run_ok (ops : List OvsOp) : ∀ s, ValidFlowTable s → ValidFlowTable (runOvs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFlowTable (initFlowTable ) := by
  first | (simp [ValidFlowTable, initFlowTable, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done) | grind [ValidFlowTable, initFlowTable, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2] | (simp [ValidFlowTable, initFlowTable, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; omega)
theorem reach_ok  (ops : List OvsOp) : ValidFlowTable (runOvs (initFlowTable ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runOvs (initFlowTable ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (simp_all [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done)
  · (with_reducible apply run_ok; first | (simp [ValidFlowTable, initFlowTable, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done) | grind [ValidFlowTable, initFlowTable, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2] | (simp [ValidFlowTable, initFlowTable, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; omega))
  · (simp_all [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done)
  · (simp_all [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done)
  · exact (lk _ _ _ _ ‹_›).1
  · exact (lk _ _ _ _ ‹_›).2.1
  · exact (lk _ _ _ _ ‹_›).2.2
  · grind [ValidFlowTable, stepOvs, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]
  · grind [ValidFlowTable, stepOvs, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, noDupUfid, noDupMasks, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]
  · decide +kernel
  · decide +kernel
  · (simp_all [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done)
  · decide +kernel
  · decide +kernel
  · (simp_all [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done)
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidFlowTable, stepOvs, Option.isSome, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidFlowTable, stepOvs, Option.isSome, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidFlowTable, stepOvs, Option.isSome, applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (simp_all [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done)
  · decide +kernel
  · (simp_all [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done)
  · (simp_all [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done)
  · (simp_all [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done)
  · (simp_all [applyMask, hasUfid, lookupInMask, lookupMasks, lookupTable, insertFlow, removeFlow, initFlowTable, stepOvs, runOvs, noDupUfid, noDupMasks, ValidFlowTable, wExactMask, wWildMask, wPkt, hasUfid_ex_ufid, hasUfid_gx, hasUfid_app_or, io1, io2, ro1, ro2]; done)
  · decide +kernel
  · decide +kernel
