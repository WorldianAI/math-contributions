/-
  AutoPrize (autoprize.org), problem linux-sched-dl-cbs-replenish-bw-admission
  Accepted 2026-12-31, proof id 59689, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findTask_mem (k : Nat) (l : List DlTask) (e : DlTask) (h : findTask k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_none (k : Nat) (l : List DlTask) (h : findTask k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_isNone (k : Nat) (l : List DlTask) (h : (findTask k l).isSome = false) : findTask k l = none := by
  induction l <;> first | grind [findTask, Option.isSome] | grind (splits := 20) [findTask, Option.isSome, Option.isSome]
theorem sumBw_findTask_le (k : Nat) (l : List DlTask) (e : DlTask) (h : findTask k l = some e) : (ceilBw e.dlRuntime e.dlPeriod) ≤ sumBw l := by
  induction l <;> first | grind [findTask, sumBw] | grind (splits := 20) [findTask, sumBw, Option.isSome]
theorem sumBw_append (l m : List DlTask) : sumBw (l ++ m) = sumBw l + sumBw m := by
  induction l <;> first | grind [sumBw] | grind (splits := 20) [sumBw, Option.isSome]
theorem replaceTask_len_le (tid : Nat) (nt : DlTask) (l : List DlTask) : (replaceTask tid nt l).length ≤ l.length := by
  induction l <;> first | grind [replaceTask] | grind (splits := 20) [replaceTask, Option.isSome]
theorem replaceTask_len_eq (tid : Nat) (nt : DlTask) (l : List DlTask) : (replaceTask tid nt l).length = l.length := by
  induction l <;> first | grind [replaceTask] | grind (splits := 20) [replaceTask, Option.isSome]
theorem hasTaskId_ex_id (k : Nat) (l : List DlTask) : hasTaskId k l = true ↔ ∃ e ∈ l, e.id = k := by
  induction l <;> first | grind [hasTaskId] | grind (splits := 20) [hasTaskId, Option.isSome]
theorem hasTaskId_gx (tid : Nat) (l : List DlTask) : hasTaskId tid l = true ↔ ∃ x ∈ l, ((x.id == tid)) := by
  induction l <;> first | grind [hasTaskId] | grind (splits := 20) [hasTaskId, Option.isSome]
theorem findTask_gs (tid : Nat) (l : List DlTask) (x : DlTask) (h : findTask tid l = some x) : x ∈ l ∧ (x.id == tid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_gn (tid : Nat) (l : List DlTask) (h : findTask tid l = none) : ∀ x ∈ l, ¬(x.id == tid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem hasTaskId_app_or (tid : Nat) (l m : List DlTask) : hasTaskId tid (l ++ m) = (hasTaskId tid l || hasTaskId tid m) := by
  induction l <;> first | grind [hasTaskId] | grind (splits := 20) [hasTaskId, Option.isSome]
theorem sumBw_app_add  (l m : List DlTask) : sumBw  (l ++ m) = sumBw  l + sumBw  m := by
  induction l <;> first | grind [sumBw] | grind (splits := 20) [sumBw, Option.isSome]
theorem hi (x : Nat) (l : List DlTask) : hasTaskId x l = false ↔ ∀ t ∈ l, t.id ≠ x := by
  induction l with
  | nil => simp [hasTaskId]
  | cons a t ih => simp only [hasTaskId, Bool.or_eq_false_iff, ih, List.forall_mem_cons]; simp
theorem na (l : List DlTask) (a : DlTask) (h : NoDupTaskIds l) (h2 : hasTaskId a.id l = false) : NoDupTaskIds (l ++ [a]) ∧ sumBw (l ++ [a]) = sumBw l + ceilBw a.dlRuntime a.dlPeriod := by
  rw [hi] at h2
  induction l with
  | nil => exact ⟨⟨rfl, trivial⟩, by simp [sumBw]⟩
  | cons b t ih =>
    have i := ih h.2 (fun x hx => h2 x (by simp [hx]))
    refine ⟨⟨?_, i.1⟩, ?_⟩
    · have q := (hi _ _).1 h.1
      show hasTaskId b.id (t ++ [a]) = false
      rw [hi]; intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact q x hx
      · rw [List.mem_singleton.1 hx]; exact fun e => h2 b (by simp) e.symm
    · show ceilBw _ _ + sumBw (t ++ [a]) = ceilBw _ _ + sumBw t + _; rw [i.2]; omega
theorem rr (k : Nat) : ∀ (l l' : List DlTask) (e : DlTask), removeTask k l = (l', some e) → sumBw l' + ceilBw e.dlRuntime e.dlPeriod = sumBw l ∧ l'.length + 1 = l.length ∧ (∀ x ∈ l', x ∈ l) ∧ (NoDupTaskIds l → NoDupTaskIds l') := by
  intro l
  induction l with
  | nil => intro l' e h; simp [removeTask] at h
  | cons a t ih =>
    intro l' e h; simp only [removeTask] at h; split at h
    · cases h; refine ⟨?_, rfl, fun x hx => by simp [hx], fun h => h.2⟩
      simp only [sumBw]; omega
    · cases q : removeTask k t with
      | mk t2 r =>
        rw [q] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
        have i := ih _ _ q
        refine ⟨by simp only [sumBw]; omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
          · simp
          · simp [i.2.2.1 x hx]
        · intro h; refine ⟨(hi _ _).2 (fun x hx => (hi _ _).1 h.1 x (i.2.2.1 x hx)), i.2.2.2 h.2⟩
theorem fd (k : Nat) (l : List DlTask) (e : DlTask) (h : findTask k l = some e) : e ∈ l ∧ e.id = k := by
  induction l with
  | nil => simp [findTask] at h
  | cons a t ih => simp only [findTask] at h; split at h <;> grind
theorem rp (k : Nat) (n : DlTask) (l : List DlTask) (e : DlTask) (h : findTask k l = some e) (h1 : n.id = k) (h2 : n.dlRuntime = e.dlRuntime) (h3 : n.dlPeriod = e.dlPeriod) : sumBw (replaceTask k n l) = sumBw l ∧ (replaceTask k n l).length = l.length ∧ (∀ x ∈ replaceTask k n l, x = n ∨ x ∈ l) ∧ (∀ y, hasTaskId y (replaceTask k n l) = hasTaskId y l) ∧ (NoDupTaskIds l → NoDupTaskIds (replaceTask k n l)) := by
  induction l with
  | nil => simp [findTask] at h
  | cons a t ih =>
    simp only [findTask] at h; simp only [replaceTask]; split at h
    · rename_i c; cases h; simp only [c, if_true]; simp at c
      refine ⟨by simp only [sumBw, h2, h3], rfl, fun x hx => ?_, fun y => by simp only [hasTaskId, h1, c], fun h => ⟨by rw [h1, ← c]; exact h.1, h.2⟩⟩
      rcases List.mem_cons.1 hx with q | q
      · exact Or.inl q
      · exact Or.inr (by simp [q])
    · rename_i c; have i := ih h; simp only [c, Bool.false_eq_true, if_false]
      refine ⟨by simp only [sumBw, i.1], by simp only [List.length_cons, i.2.1], fun x hx => ?_, fun y => by simp only [hasTaskId, i.2.2.2.1], fun h => ⟨by rw [i.2.2.2.1]; exact h.1, i.2.2.2.2 h.2⟩⟩
      rcases List.mem_cons.1 hx with q | q
      · exact Or.inr (by simp [q])
      · rcases i.2.2.1 x q with q | q
        · exact Or.inl q
        · exact Or.inr (by simp [q])
theorem mk (s : DlState) (k : Nat) (e n : DlTask) (a b c d f g : Nat) (h : ValidDl s) (he : findTask k s.tasks = some e) (h1 : n.id = e.id) (h2 : n.dlRuntime = e.dlRuntime) (h3 : n.dlPeriod = e.dlPeriod) (h4 : n.remRuntime ≤ n.dlRuntime ∧ (n.throttled = true ↔ n.remRuntime = 0)) : ValidDl { s with tasks := replaceTask k n s.tasks, throttleTotal := a, replenishTotal := b, consumedTotal := c, rejectTotal := d, blockedConsumeTotal := f, earlyReplenishTotal := g } := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := h
  have m := fd _ _ _ he
  have r := rp k n _ e he (by omega) h2 h3
  refine ⟨r.2.2.2.2 v1, ?_, v3, ?_, ?_⟩
  · dsimp only; rw [r.1]; exact v2
  · intro x hx; rcases r.2.2.1 x hx with rfl | hx
    · have := v4 e m.1; rw [h2, h3]; exact ⟨this.1, this.2.1, by rw [← h2]; exact h4.1, h4.2⟩
    · exact v4 x hx
  · dsimp only; rw [r.2.1]; exact v5
theorem step_ok (s : DlState) (op : DlOp) (h : ValidDl s) : ValidDl (stepDl s op) := by
  have h0 := h
  obtain ⟨v1, v2, v3, v4, v5⟩ := h
  cases op with
  | admit i r p =>
    simp only [stepDl]; split
    · exact h0
    · rename_i c; simp at c
      have q := na s.tasks ⟨i, r, p, r, s.now + p, false⟩ v1 c.1.1.1.1
      refine ⟨q.1, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [q.2]; dsimp only; omega
      · dsimp only; omega
      · intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact v4 x hx
        · rw [List.mem_singleton.1 hx]; refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> first | omega | (simp; omega)
      · simp; omega
  | exitTask i =>
    simp only [stepDl]; split
    · rename_i l e he
      have q := rr _ _ _ _ he
      refine ⟨q.2.2.2 v1, ?_, ?_, fun x hx => v4 x (q.2.2.1 x hx), ?_⟩ <;> dsimp only <;> omega
    · exact h0
  | consume i d =>
    simp only [stepDl]; split
    · exact h0
    · rename_i c0; simp at c0; split
      · exact h0
      · rename_i e he; have m := v4 e (fd _ _ _ he).1; split
        · exact h0
        · rename_i ht; split
          · rename_i c; simp at c
            refine mk s i e _ _ _ _ _ _ _ h0 he rfl rfl rfl ⟨by dsimp only; omega, ?_⟩
            dsimp only; simp [ht]; omega
          · exact mk s i e _ _ _ _ _ _ _ h0 he rfl rfl rfl ⟨Nat.zero_le _, by simp⟩
  | advanceNow d => exact h0
  | replenish i =>
    simp only [stepDl]; split
    · exact h0
    · rename_i e he; have m := v4 e (fd _ _ _ he).1; split
      · exact h0
      · split
        · exact h0
        · refine mk s i e _ _ _ _ _ _ _ h0 he rfl rfl rfl ⟨Nat.le_refl _, ?_⟩
          dsimp only; simp; omega
--nohint hi
--nohint na
--nohint rr
--nohint fd
--nohint rp
--nohint mk


theorem run_ok (ops : List DlOp) : ∀ s, ValidDl s → ValidDl (runDl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDl (initDl ) := by
  first | (simp [ValidDl, initDl, bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]; done) | grind [ValidDl, initDl, bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add] | (simp [ValidDl, initDl, bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]; omega)
theorem reach_ok  (ops : List DlOp) : ValidDl (runDl (initDl ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDl (initDl ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDl, initDl, bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]; done) | grind [ValidDl, initDl, bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add] | (simp [ValidDl, initDl, bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]; omega))
  · (simp_all [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]; done)
  · (simp_all [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]; done)
  · (simp_all [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]; done)
  · grind [ValidDl, stepDl, bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]
  · grind [ValidDl, stepDl, bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]
  · grind [ValidDl, stepDl, bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]
  · (simp_all [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]; done)
  · (simp_all [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]; done)
  · (simp_all [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [bwUnit, bwCap, ceilBw, hasTaskId, NoDupTaskIds, sumBw, findTask, replaceTask, removeTask, findTask_mem, findTask_none, findTask_isNone, sumBw_findTask_le, sumBw_append, replaceTask_len_le, replaceTask_len_eq, hasTaskId_ex_id, hasTaskId_gx, findTask_gs, findTask_gn, hasTaskId_app_or, sumBw_app_add]))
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
