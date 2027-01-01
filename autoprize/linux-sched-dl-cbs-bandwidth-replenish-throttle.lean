/-
  AutoPrize (autoprize.org), problem linux-sched-dl-cbs-bandwidth-replenish-throttle
  Accepted 2026-12-31, proof id 60247, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumBw_append (l m : List DlTask) : sumBw (l ++ m) = sumBw l + sumBw m := by
  induction l <;> first | grind [sumBw] | grind (splits := 20) [sumBw, Option.isSome]
theorem hasDlId_ex_id (k : Nat) (l : List DlTask) : hasDlId k l = true ↔ ∃ e ∈ l, e.id = k := by
  induction l <;> first | grind [hasDlId] | grind (splits := 20) [hasDlId, Option.isSome]
theorem hasDlId_gx (tid : Nat) (l : List DlTask) : hasDlId tid l = true ↔ ∃ x ∈ l, ((x.id == tid)) := by
  induction l <;> first | grind [hasDlId] | grind (splits := 20) [hasDlId, Option.isSome]
theorem hasDlId_app_or (tid : Nat) (l m : List DlTask) : hasDlId tid (l ++ m) = (hasDlId tid l || hasDlId tid m) := by
  induction l <;> first | grind [hasDlId] | grind (splits := 20) [hasDlId, Option.isSome]
theorem sumBw_app_add  (l m : List DlTask) : sumBw  (l ++ m) = sumBw  l + sumBw  m := by
  induction l <;> first | grind [sumBw] | grind (splits := 20) [sumBw, Option.isSome]
theorem hasDlId_m_hh (k : Nat) (l : List DlTask) : hasDlId k l = false ↔ ∀ e ∈ l, e.id ≠ k := by
  induction l with
  | nil => simp [hasDlId]
  | cons a0 t ih => simp only [hasDlId]; first | grind | (split <;> grind)
theorem NoDupDlIds_n_hh (l : List DlTask) : (NoDupDlIds l) ↔ (l.map (·.id)).Nodup := by
  induction l with
  | nil => simp [NoDupDlIds]
  | cons a0 t ih => simp only [NoDupDlIds, List.map_cons, List.nodup_cons, List.mem_map, ih, hasDlId_m_hh]; first | done | grind
theorem NoDupDlIds_ap_id (a : DlTask) (l : List DlTask) (h : NoDupDlIds l) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupDlIds (l ++ [a]) := by
  rw [NoDupDlIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupDlIds_DlTask_id_uq_hh (l : List DlTask) (hn : NoDupDlIds l) (x y : DlTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupDlIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem removeDlTask_xs_hh (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) : ∃ a b, l = a ++ x :: b ∧ (removeDlTask tid0 l).1 = a ++ b ∧ (x.id == tid0) := by
  induction l with
  | nil => simp [removeDlTask] at h
  | cons a0 t ih =>
    simp only [removeDlTask] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem removeDlTask_xl (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) : (removeDlTask tid0 l).1.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeDlTask_xm (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) : x ∈ l ∧ (x.id == tid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeDlTask_xu (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) (y : DlTask) (hy : y ∈ (removeDlTask tid0 l).1) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeDlTask_xv (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) (y : DlTask) (hy : y ∈ l) (hc : ¬ (y.id == tid0)) : y ∈ (removeDlTask tid0 l).1 := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem sumBw_xa_hh  (l m : List DlTask) : sumBw  (l ++ m) = sumBw  l + sumBw  m := by
  induction l with
  | nil => simp [sumBw]
  | cons a0 t ih => simp only [List.cons_append, sumBw, ih]; omega
theorem sumBw_removeDlTask_xt_hh  (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) : sumBw  (removeDlTask tid0 l).1 + sumBw  [x] = sumBw  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  rw [h2, h1, sumBw_xa_hh, sumBw_xa_hh, show x :: b = [x] ++ b from rfl, sumBw_xa_hh]; omega
grind_pattern sumBw_removeDlTask_xt_hh => sumBw  (removeDlTask tid0 l).1, some x
theorem removeDlTask_id_xn_hh (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) (hn : (l.map (·.id)).Nodup) : ((removeDlTask tid0 l).1.map (·.id)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeDlTask_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupDlIds_removeDlTask_id_xp (tid0 : Nat) (l : List DlTask) (x : DlTask) (h : (removeDlTask tid0 l).2 = some x) (hn : NoDupDlIds l) : NoDupDlIds (removeDlTask tid0 l).1 := by
  rw [NoDupDlIds_n_hh] at hn ⊢; exact removeDlTask_id_xn_hh (h := h) (hn := hn)
theorem sumBw_ml_hh  (l : List DlTask) (e : DlTask) (h : e ∈ l) : sumBw  [e] ≤ sumBw  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBw]; omega
                    · have := ih g; simp only [sumBw] at *; omega
grind_pattern sumBw_ml_hh => sumBw  l, e ∈ l
--auto
def T (t : DlTask) : Prop := 0 < t.bw ∧ t.remRuntime ≤ t.bw ∧ (t.throttled = true ↔ t.remRuntime = 0)
def R (l l' : List DlTask) : Prop := (∀ j, hasDlId j l' = hasDlId j l) ∧ (NoDupDlIds l → NoDupDlIds l') ∧ ((∀ t ∈ l, T t) → ∀ t ∈ l', T t) ∧ sumBw l' = sumBw l ∧ l'.length = l.length
theorem r1 (a b : DlTask) (l : List DlTask) (i : b.id = a.id) (w : b.bw = a.bw) (h : T a → T b) : R (a :: l) (b :: l) := by
  refine ⟨fun j => by simp only [hasDlId, i], fun n => ?_, fun g t m => ?_, by simp only [sumBw, w], rfl⟩
  · exact ⟨by rw [i]; exact n.1, n.2⟩
  · rcases List.mem_cons.1 m with m | m
    · rw [m]; exact h (g a (by simp))
    · exact g t (List.mem_cons_of_mem _ m)
theorem r2 (a : DlTask) (l l' : List DlTask) (h : R l l') : R (a :: l) (a :: l') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun j => by simp only [hasDlId, h1], fun n => ⟨by rw [h1]; exact n.1, h2 n.2⟩, fun g t m => ?_, by simp only [sumBw, h4], congrArg (· + 1) h5⟩
  rcases List.mem_cons.1 m with m | m
  · rw [m]; exact g a (by simp)
  · exact h3 (fun t m => g t (List.mem_cons_of_mem _ m)) t m
theorem r3 (l : List DlTask) : R l l := ⟨fun _ => rfl, id, id, rfl, rfl⟩
theorem ct (i d : Nat) (l : List DlTask) : R l (consumeTask i d l).1 := by
  induction l with
  | nil => exact r3 _
  | cons a t ih => simp only [consumeTask]; split
                   · split
                     · exact r3 _
                     · split
                       · exact r1 _ _ _ rfl rfl (fun h => ⟨h.1, Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩⟩)
                       · rename_i y z; refine r1 _ _ _ rfl rfl (fun h => ⟨h.1, Nat.le_trans (Nat.sub_le _ _) h.2.1, ?_⟩)
                         simp only [decide_eq_true_eq] at z; simp only [Bool.or_eq_true, not_or] at y
                         exact ⟨fun e => absurd e y.1, fun e => by have e : a.remRuntime - d = 0 := e; omega⟩
                   · exact r2 _ _ _ ih
theorem rt (i n p : Nat) (l : List DlTask) : R l (replenishTask i n p l).1 := by
  induction l with
  | nil => exact r3 _
  | cons a t ih => simp only [replenishTask]; split
                   · split
                     · refine r1 _ _ _ rfl rfl (fun h => ⟨h.1, Nat.le_refl _, ⟨fun e => (by cases e), fun e => ?_⟩⟩)
                       have e : a.bw = 0 := e
                       have := h.1; omega
                     · exact r3 _
                   · exact r2 _ _ _ ih
theorem hn (l : List DlTask) (t : DlTask) (m : t ∈ l) : hasDlId t.id l = true := by
  induction l with
  | nil => cases m
  | cons a r ih => simp only [hasDlId]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; simp
                   · rw [ih m, Bool.or_true]
theorem q4 (d : Nat) (l : List DlTask) (n : NoDupDlIds l) (t : DlTask) (m : t ∈ l) (h : t.throttled = true) : consumeTask t.id d l = (l, 0, false) := by
  induction l with
  | nil => cases m
  | cons a r ih => simp only [consumeTask]; rcases List.mem_cons.1 m with m | m
                   · subst m; rw [if_pos (by simp), if_pos (by rw [h]; rfl)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; have := n.1; rw [e, hn r t m] at this; cases this), ih n.2 m]
theorem q5 (w p : Nat) (l : List DlTask) (n : NoDupDlIds l) (t : DlTask) (m : t ∈ l) (h : w < t.deadline) : replenishTask t.id w p l = (l, false) := by
  induction l with
  | nil => cases m
  | cons a r ih => simp only [replenishTask]; rcases List.mem_cons.1 m with m | m
                   · subst m; rw [if_pos (by simp), if_neg (by simp only [decide_eq_true_eq]; omega)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; have := n.1; rw [e, hn r t m] at this; cases this), ih n.2 m]
theorem p4 (s : DlState) (t : DlTask) (d : Nat) (n : NoDupDlIds s.tasks) (m : t ∈ s.tasks) (h : t.throttled = true) : stepDl s (.consume t.id d) = s := by
  unfold stepDl; simp only [q4 d _ n t m h]; rfl
theorem p5 (s : DlState) (t : DlTask) (n : NoDupDlIds s.tasks) (m : t ∈ s.tasks) (h : s.now < t.deadline) : stepDl s (.replenish t.id) = s := by
  unfold stepDl; simp only [q5 _ _ _ n t m h]; rfl
--nohint T
--nohint R
--nohint r1
--nohint r2
--nohint r3
--nohint ct
--nohint rt
--nohint hn
--nohint q4
--nohint q5
--nohint p4
--nohint p5

set_option maxHeartbeats 0 in
theorem step_ok (s : DlState) (op : DlOp) (h : ValidDl s) : ValidDl (stepDl s op) := by
  simp only [ValidDl] at h
  cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDl]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [hasDlId, NoDupDlIds, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, NoDupDlIds_ap_id]
  · grind [hasDlId, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or]
  · grind [hasDlId, sumBw, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add]
  · grind [hasDlId, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or]
  · grind [hasDlId, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or]
  · omega
  · omega
  · grind [NoDupDlIds, removeDlTask, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]
  · grind [removeDlTask, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv]
  · grind [sumBw, removeDlTask, sumBw_append, sumBw_app_add, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv]
  · omega
  · grind [removeDlTask, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv]
  · omega
  · omega
  · exact (ct _ _ _).2.1 h.2.2.1
  · exact (ct _ _ _).2.2.1 h.2.2.2.1
  · exact h.2.2.2.2.1.trans (ct _ _ _).2.2.2.1.symm
  · omega
  · rw [(ct _ _ _).2.2.2.2]; exact h.2.2.2.2.2.2
  · omega
  · omega
  · exact (ct _ _ _).2.1 h.2.2.1
  · exact (ct _ _ _).2.2.1 h.2.2.2.1
  · exact h.2.2.2.2.1.trans (ct _ _ _).2.2.2.1.symm
  · omega
  · rw [(ct _ _ _).2.2.2.2]; exact h.2.2.2.2.2.2
  · omega
  · omega
  · exact (rt _ _ _ _).2.1 h.2.2.1
  · exact (rt _ _ _ _).2.2.1 h.2.2.2.1
  · exact h.2.2.2.2.1.trans (rt _ _ _ _).2.2.2.1.symm
  · omega
  · rw [(rt _ _ _ _).2.2.2.2]; exact h.2.2.2.2.2.2
theorem run_ok (ops : List DlOp) : ∀ s, ValidDl s → ValidDl (runDl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDl (initDl ) := by
  first | (simp [ValidDl, initDl, hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]; done) | grind [ValidDl, initDl, hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp] | (simp [ValidDl, initDl, hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]; omega)
theorem reach_ok  (ops : List DlOp) : ValidDl (runDl (initDl ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDl (initDl ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDl, initDl, hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]; done) | grind [ValidDl, initDl, hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp] | (simp [ValidDl, initDl, hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]; omega))
  · (simp_all [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]; done)
  · (simp_all [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]; done)
  · (simp_all [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]; done)
  · exact p4 _ _ _ (by assumption) (by assumption) (by assumption)
  · exact p5 _ _ (by assumption) (by assumption) (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [hasDlId, NoDupDlIds, sumBw, removeDlTask, consumeTask, replenishTask, sumBw_append, hasDlId_ex_id, hasDlId_gx, hasDlId_app_or, sumBw_app_add, NoDupDlIds_ap_id, removeDlTask_xl, removeDlTask_xm, removeDlTask_xu, removeDlTask_xv, NoDupDlIds_removeDlTask_id_xp]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
