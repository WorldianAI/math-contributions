/-
  AutoPrize (autoprize.org), problem linux-net-mptcp-dsm-ack-fallback-fsm
  Accepted 2026-12-31, proof id 59780, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allPosDsm_mem (l : List DsmEntry) (e : DsmEntry) (h : allPosDsm l) (hm : e ∈ l) : 1 ≤ e.len := by
  induction l <;> first | grind [allPosDsm] | grind (splits := 20) [allPosDsm, Option.isSome]
theorem allPosDsm_append (l m : List DsmEntry) : allPosDsm (l ++ m) ↔ allPosDsm l ∧ allPosDsm m := by
  induction l <;> first | grind [allPosDsm] | grind (splits := 20) [allPosDsm, Option.isSome]
theorem insertSeg_ins_len (a : DataSeg) (l : List DataSeg) : (insertSeg a l).length = l.length + 1 := by
  induction l <;> first | grind [insertSeg] | grind (splits := 20) [insertSeg, Option.isSome]
theorem insertSeg_ins (a : DataSeg) (l : List DataSeg) (x : DataSeg) : x ∈ insertSeg a l ↔ x = a ∨ x ∈ l := by
  induction l <;> first | grind [insertSeg] | grind (splits := 20) [insertSeg, Option.isSome]
theorem allPosDsm_cat (l m : List DsmEntry) : allPosDsm (l ++ m) ↔ allPosDsm l ∧ allPosDsm m := by
  induction l <;> first | grind [allPosDsm] | grind (splits := 20) [allPosDsm, Option.isSome]
theorem allPosDsm_gp  (l : List DsmEntry) (x : DsmEntry) (h : allPosDsm l) (hm : x ∈ l) : (1 ≤ x.len) := by
  induction l <;> first | grind [allPosDsm] | grind (splits := 20) [allPosDsm, Option.isSome]
theorem segOverlaps_gx (a : DataSeg) (l : List DataSeg) : segOverlaps a l = true ↔ ∃ x ∈ l, (!intervalDisjoint a.dsn a.len x.dsn x.len) := by
  induction l <;> first | grind [segOverlaps] | grind (splits := 20) [segOverlaps, Option.isSome]
theorem segOverlaps_app_or (a : DataSeg) (l m : List DataSeg) : segOverlaps a (l ++ m) = (segOverlaps a l || segOverlaps a m) := by
  induction l <;> first | grind [segOverlaps] | grind (splits := 20) [segOverlaps, Option.isSome]
--w112
theorem oc (a : Nat) (x : DataSeg) (l : List DataSeg) : oooValid a (x :: l) ↔ 1 ≤ x.len ∧ a < x.dsn ∧ (∀ h, l.head? = some h → x.dsn + x.len ≤ h.dsn) ∧ oooValid a l := by
  cases l <;> simp [oooValid]
theorem ou (a b : Nat) (l : List DataSeg) : ∀ x, oooValid a (x :: l) → b < x.dsn → oooValid b (x :: l) := by
  induction l with
  | nil => intro x h hb; exact ⟨h.1, hb⟩
  | cons y t ih => intro x h hb; exact ⟨h.1, hb, h.2.2.1, ih y h.2.2.2 (by have := h.2.2.1; omega)⟩
theorem co (l : List DataSeg) : ∀ a b, oooValid a l → b ≤ (collapseOoo b l).1 ∧ oooValid (collapseOoo b l).1 (collapseOoo b l).2 := by
  induction l with
  | nil => intro a b _; exact ⟨Nat.le_refl _, trivial⟩
  | cons x t ih => intro a b h; simp only [collapseOoo]; split
                   · have q := ih a (max b (x.dsn + x.len)) ((oc _ _ _).1 h).2.2.2; exact ⟨by omega, q.2⟩
                   · exact ⟨Nat.le_refl _, ou a b t x h (by omega)⟩
theorem cg (l : List DataSeg) : ∀ b, b ≤ (collapseOoo b l).1 := by
  induction l with
  | nil => intro b; exact Nat.le_refl _
  | cons x t ih => intro b; simp only [collapseOoo]; split
                   · have q := ih (max b (x.dsn + x.len)); omega
                   · exact Nat.le_refl _
theorem ih0 (g : DataSeg) (l : List DataSeg) (h : DataSeg) (e : (insertSeg g l).head? = some h) : h = g ∨ l.head? = some h := by
  cases l with
  | nil => simp [insertSeg] at e; exact Or.inl e.symm
  | cons a t => simp only [insertSeg] at e; split at e <;> simp at e
                · exact Or.inl e.symm
                · exact Or.inr (by simp [e])
theorem oi (a : Nat) (g : DataSeg) (hg : 1 ≤ g.len) (ha : a < g.dsn) (l : List DataSeg) (h : oooValid a l) (ho : ¬ segOverlaps g l = true) : oooValid a (insertSeg g l) := by
  induction l with
  | nil => exact ⟨hg, ha⟩
  | cons x t ih =>
    have k := (oc _ _ _).1 h; simp [segOverlaps, intervalDisjoint] at ho
    simp only [insertSeg]; split
    · rename_i c; refine (oc _ _ _).2 ⟨hg, ha, fun z hz => ?_, h⟩; cases hz; have := k.1; omega
    · rename_i c; refine (oc _ _ _).2 ⟨k.1, k.2.1, fun z hz => ?_, ih k.2.2.2 (by simp [ho.2])⟩
      rcases ih0 _ _ _ hz with q | q
      · rw [q]; omega
      · exact k.2.2.1 z q
theorem oj (a d n : Nat) (hg : ¬ (n == 0) = true) (ha : ¬ d ≤ a) (l : List DataSeg) (h : oooValid a l) (ho : ¬ segOverlaps { dsn := d, len := n } l = true) : oooValid a (insertSeg { dsn := d, len := n } l) := oi _ _ (by simp at hg; show 1 ≤ n; omega) (by show a < d; omega) _ h ho
--nohint oc
--nohint ou
--nohint ih0
--nohint oi
--stepalt exact (co _ _ _ h.2.2.2.1).2
--stepalt exact Nat.le_trans h.1 (Nat.le_trans (by omega) (cg _ _))
--stepalt exact oj _ _ _ (by assumption) (by assumption) _ h.2.2.2.1 (by assumption)


theorem step_ok (s : MptcpState) (op : MptcpOp) (h : ValidMptcp s) : ValidMptcp (stepMptcp s op) := by
  simp only [ValidMptcp] at h
  cases op <;> (try simp only [stepMptcp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMptcp]); (repeat' apply And.intro) <;> first | omega | (exact (co _ _ _ h.2.2.2.1).2) | (exact Nat.le_trans h.1 (Nat.le_trans (by omega) (cg _ _))) | (exact oj _ _ _ (by assumption) (by assumption) _ h.2.2.2.1 (by assumption)) | grind [ValidMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj] | grind (splits := 20) [ValidMptcp, Option.isSome, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj] | (simp_all; done) | ((cases hq0 : s.fallbackSf) <;> simp_all [Option.isSome] <;> grind [ValidMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]) | ((cases hq0 : s.fallbackSf) <;> grind [ValidMptcp, Option.isSome, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]) | (simp_all [Option.isSome]; grind [intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]) | grind (splits := 25) (ematch := 10) [ValidMptcp, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]))
theorem run_ok (ops : List MptcpOp) : ∀ s, ValidMptcp s → ValidMptcp (runMptcp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initDsn : Nat) : ValidMptcp (initMptcp initDsn) := by
  first | (simp [ValidMptcp, initMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]; done) | grind [ValidMptcp, initMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj] | (simp [ValidMptcp, initMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]; omega)
theorem reach_ok (initDsn : Nat) (ops : List MptcpOp) : ValidMptcp (runMptcp (initMptcp initDsn) ops) := run_ok ops _ (init_ok initDsn)
grind_pattern reach_ok => runMptcp (initMptcp initDsn) ops

theorem lk (a b d : Nat) (l : List DsmEntry) (h : lookupDsn a b l = some d) : ∃ m ∈ l, m.sf = a ∧ m.ssnStart ≤ b ∧ b < m.ssnStart + m.len ∧ d = m.dsnStart + (b - m.ssnStart) := by
  induction l with
  | nil => simp [lookupDsn] at h
  | cons x t ih => simp only [lookupDsn] at h; split at h
                   · rename_i c; simp at c h; exact ⟨x, by simp, c.1, c.2.1, c.2.2, h.symm⟩
                   · obtain ⟨m, p, q⟩ := ih h; exact ⟨m, by simp [p], q⟩
theorem cm (m : DsmEntry) (l : List DsmEntry) (h : dsmCompatible m l = true) : ∀ x ∈ l, m.dsnStart + m.len ≤ x.dsnStart ∨ x.dsnStart + x.len ≤ m.dsnStart := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [dsmCompatible, Bool.and_eq_true] at h; refine List.forall_mem_cons.2 ⟨?_, ih h.2⟩; have := h.1.2; simpa [intervalDisjoint] using this
theorem tu (l : List DsmEntry) (h : dsmTableValid l) (a b : DsmEntry) (ha : a ∈ l) (hb : b ∈ l) (c : a.dsnStart < b.dsnStart + b.len) (d : b.dsnStart < a.dsnStart + a.len) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x t ih => rcases List.mem_cons.1 ha with p | p <;> rcases List.mem_cons.1 hb with q | q
                   · rw [p, q]
                   · have := cm _ _ h.1 b q; rw [← p] at this; omega
                   · have := cm _ _ h.1 a p; rw [← q] at this; omega
                   · exact ih h.2 p q
theorem inj (s : MptcpState) (a b c e d : Nat) (h : ValidMptcp s) (h1 : lookupDsn a b s.dsms = some d) (h2 : lookupDsn c e s.dsms = some d) : a = c ∧ b = e := by
  obtain ⟨m, p, q, r, u, v⟩ := lk _ _ _ _ h1; obtain ⟨n, p1, q1, r1, u1, v1⟩ := lk _ _ _ _ h2
  have := tu _ h.2.2.1 m n p p1 (by omega) (by omega); subst this; exact ⟨q.symm.trans q1, by omega⟩
--nohint lk
--nohint cm
--nohint tu
--nohint inj

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMptcp, initMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]; done) | grind [ValidMptcp, initMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj] | (simp [ValidMptcp, initMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]; omega))
  · rename_i s a b c e d h h1 h2
    exact (inj s _ _ _ _ _ h h1 h2).1
  · rename_i s a b c e d h h1 h2
    exact (inj s _ _ _ _ _ h h1 h2).2
  · grind [ValidMptcp, stepMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]
       | cons op t ih =>
         simp only [runMptcp] at *
         have h1 := ih (stepMptcp s op)
         cases op <;> simp only [stepMptcp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]
       | cons op t ih =>
         simp only [runMptcp] at *
         have h1 := ih (stepMptcp s op)
         cases op <;> simp only [stepMptcp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]
       | cons op t ih =>
         simp only [runMptcp] at *
         have h1 := ih (stepMptcp s op)
         cases op <;> simp only [stepMptcp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj])
  · grind [ValidMptcp, stepMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]
  · grind [ValidMptcp, stepMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]
  · grind [ValidMptcp, stepMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMptcp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMptcp]) <;> (repeat' split) <;> first | rfl | grind [intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]))
  · (with_reducible apply run_ok; first | (simp [ValidMptcp, initMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]; done) | grind [ValidMptcp, initMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj] | (simp [ValidMptcp, initMptcp, intervalDisjoint, dsmCompatible, lookupDsn, allPosDsm, dsmTableValid, segOverlaps, insertSeg, collapseOoo, oooValid, allPosDsm_mem, allPosDsm_append, insertSeg_ins_len, insertSeg_ins, allPosDsm_cat, allPosDsm_gp, segOverlaps_gx, segOverlaps_app_or, co, cg, oj]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
