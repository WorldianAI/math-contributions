/-
  AutoPrize (autoprize.org), problem linux-sched-eevdf-lag-eligible-vdeadline
  Accepted 2026-12-31, proof id 60015, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumWeight_append (l m : List SchedEntity) : sumWeight (l ++ m) = sumWeight l + sumWeight m := by
  induction l <;> first | grind [sumWeight] | grind (splits := 20) [sumWeight, Option.isSome]
theorem sumWeightedVruntime_append (l m : List SchedEntity) : sumWeightedVruntime (l ++ m) = sumWeightedVruntime l + sumWeightedVruntime m := by
  induction l <;> first | grind [sumWeightedVruntime] | grind (splits := 20) [sumWeightedVruntime, Option.isSome]
theorem advanceEntity_len_le (eid delta : Nat) (l : List SchedEntity) : (advanceEntity eid delta l).length ≤ l.length := by
  induction l <;> first | grind [advanceEntity] | grind (splits := 20) [advanceEntity, Option.isSome]
theorem advanceEntity_len_eq (eid delta : Nat) (l : List SchedEntity) : (advanceEntity eid delta l).length = l.length := by
  induction l <;> first | grind [advanceEntity] | grind (splits := 20) [advanceEntity, Option.isSome]
theorem sumWeight_advanceEntity_eq (eid delta : Nat) (l : List SchedEntity) : sumWeight (advanceEntity eid delta l) = sumWeight l := by
  induction l <;> first | grind [advanceEntity, sumWeight] | grind (splits := 20) [advanceEntity, sumWeight, Option.isSome]
theorem sumWeight_advanceEntity_le (eid delta : Nat) (l : List SchedEntity) : sumWeight (advanceEntity eid delta l) ≤ sumWeight l := by
  induction l <;> first | grind [advanceEntity, sumWeight] | grind (splits := 20) [advanceEntity, sumWeight, Option.isSome]
theorem hasId_ex_id (k : Nat) (l : List SchedEntity) : hasId k l = true ↔ ∃ e ∈ l, e.id = k := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_gx (eid : Nat) (l : List SchedEntity) : hasId eid l = true ↔ ∃ x ∈ l, ((x.id == eid)) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem sumWeight_app_add  (l m : List SchedEntity) : sumWeight  (l ++ m) = sumWeight  l + sumWeight  m := by
  induction l <;> first | grind [sumWeight] | grind (splits := 20) [sumWeight, Option.isSome]
theorem sumWeightedVruntime_app_add  (l m : List SchedEntity) : sumWeightedVruntime  (l ++ m) = sumWeightedVruntime  l + sumWeightedVruntime  m := by
  induction l <;> first | grind [sumWeightedVruntime] | grind (splits := 20) [sumWeightedVruntime, Option.isSome]
theorem hasId_app_or (eid : Nat) (l m : List SchedEntity) : hasId eid (l ++ m) = (hasId eid l || hasId eid m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_m_hh (k : Nat) (l : List SchedEntity) : hasId k l = false ↔ ∀ e ∈ l, e.id ≠ k := by
  induction l with
  | nil => simp [hasId]
  | cons a0 t ih => simp only [hasId]; first | grind | (split <;> grind)
theorem NoDupIds_n_hh (l : List SchedEntity) : (NoDupIds l) ↔ (l.map (·.id)).Nodup := by
  induction l with
  | nil => simp [NoDupIds]
  | cons a0 t ih => simp only [NoDupIds, List.map_cons, List.nodup_cons, List.mem_map, ih, hasId_m_hh]; first | done | grind
theorem NoDupIds_ap_id (a : SchedEntity) (l : List SchedEntity) (h : NoDupIds l) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupIds (l ++ [a]) := by
  rw [NoDupIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem advanceEntity_id_s_hh (eid delta : Nat) (l : List SchedEntity) : ((advanceEntity eid delta l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [advanceEntity]
  | cons a0 t ih =>
    simp only [advanceEntity, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupIds_advanceEntity_id (eid delta : Nat) (l : List SchedEntity) (h : NoDupIds l) : NoDupIds (advanceEntity eid delta l) := by
  rw [NoDupIds_n_hh] at h ⊢; exact h.sublist (advanceEntity_id_s_hh eid delta l)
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
theorem NoDupIds_SchedEntity_id_uq_hh (l : List SchedEntity) (hn : NoDupIds l) (x y : SchedEntity) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem removeEntity_xs_hh (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (h : (removeEntity eid0 l).2 = some x) : ∃ a b, l = a ++ x :: b ∧ (removeEntity eid0 l).1 = a ++ b ∧ (x.id == eid0) := by
  induction l with
  | nil => simp [removeEntity] at h
  | cons a0 t ih =>
    simp only [removeEntity] at h ⊢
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
theorem removeEntity_xl (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (h : (removeEntity eid0 l).2 = some x) : (removeEntity eid0 l).1.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeEntity_xm (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (h : (removeEntity eid0 l).2 = some x) : x ∈ l ∧ (x.id == eid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeEntity_xu (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (h : (removeEntity eid0 l).2 = some x) (y : SchedEntity) (hy : y ∈ (removeEntity eid0 l).1) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem sumWeight_xa_hh  (l m : List SchedEntity) : sumWeight  (l ++ m) = sumWeight  l + sumWeight  m := by
  induction l with
  | nil => simp [sumWeight]
  | cons a0 t ih => simp only [List.cons_append, sumWeight, ih]; omega
theorem sumWeight_removeEntity_xt_hh  (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (h : (removeEntity eid0 l).2 = some x) : sumWeight  (removeEntity eid0 l).1 + sumWeight  [x] = sumWeight  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1, sumWeight_xa_hh, sumWeight_xa_hh, show x :: b = [x] ++ b from rfl, sumWeight_xa_hh]; omega
grind_pattern sumWeight_removeEntity_xt_hh => sumWeight  (removeEntity eid0 l).1, some x
theorem sumWeightedVruntime_xa_hh  (l m : List SchedEntity) : sumWeightedVruntime  (l ++ m) = sumWeightedVruntime  l + sumWeightedVruntime  m := by
  induction l with
  | nil => simp [sumWeightedVruntime]
  | cons a0 t ih => simp only [List.cons_append, sumWeightedVruntime, ih]; omega
theorem sumWeightedVruntime_removeEntity_xt_hh  (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (h : (removeEntity eid0 l).2 = some x) : sumWeightedVruntime  (removeEntity eid0 l).1 + sumWeightedVruntime  [x] = sumWeightedVruntime  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1, sumWeightedVruntime_xa_hh, sumWeightedVruntime_xa_hh, show x :: b = [x] ++ b from rfl, sumWeightedVruntime_xa_hh]; omega
grind_pattern sumWeightedVruntime_removeEntity_xt_hh => sumWeightedVruntime  (removeEntity eid0 l).1, some x
theorem removeEntity_id_xn_hh (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (h : (removeEntity eid0 l).2 = some x) (hn : (l.map (·.id)).Nodup) : ((removeEntity eid0 l).1.map (·.id)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupIds_removeEntity_id_xp (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (h : (removeEntity eid0 l).2 = some x) (hn : NoDupIds l) : NoDupIds (removeEntity eid0 l).1 := by
  rw [NoDupIds_n_hh] at hn ⊢; exact removeEntity_id_xn_hh (h := h) (hn := hn)
theorem pickBestEligible_pk_hh (V0 W0 : Nat) (l : List SchedEntity) (e : SchedEntity) (h : pickBestEligible V0 W0 l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [pickBestEligible] at h
  | cons a0 t ih => first | grind [pickBestEligible] | (simp only [pickBestEligible] at h; (repeat' split at h) <;> grind)
grind_pattern pickBestEligible_pk_hh => pickBestEligible V0 W0 l, some e
theorem pickBestEligible_pk (V0 W0 : Nat) (l : List SchedEntity) (e : SchedEntity) (h : pickBestEligible V0 W0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [pickBestEligible] at h
  | cons a0 t ih => first | grind [pickBestEligible] | (simp only [pickBestEligible] at h; (repeat' split at h) <;> grind)
theorem sumWeight_ml_hh  (l : List SchedEntity) (e : SchedEntity) (h : e ∈ l) : sumWeight  [e] ≤ sumWeight  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumWeight]; omega
                    · have := ih g; simp only [sumWeight] at *; omega
grind_pattern sumWeight_ml_hh => sumWeight  l, e ∈ l
theorem sumWeightedVruntime_ml_hh  (l : List SchedEntity) (e : SchedEntity) (h : e ∈ l) : sumWeightedVruntime  [e] ≤ sumWeightedVruntime  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumWeightedVruntime]; omega
                    · have := ih g; simp only [sumWeightedVruntime] at *; omega
grind_pattern sumWeightedVruntime_ml_hh => sumWeightedVruntime  l, e ∈ l
theorem sumWeight_advanceEntity_lx_hh  (eid0 delta0 : Nat) (l : List SchedEntity) : sumWeight  (advanceEntity eid0 delta0 l) ≤ sumWeight  l := by
  induction l with
  | nil => simp [advanceEntity, sumWeight]
  | cons a0 t ih => simp only [advanceEntity, sumWeight]; (repeat' split) <;> simp_all [sumWeight] <;> omega
grind_pattern sumWeight_advanceEntity_lx_hh => sumWeight  (advanceEntity eid0 delta0 l)
--auto
theorem am (i d : Nat) (l : List SchedEntity) (x : SchedEntity) (h : x ∈ advanceEntity i d l) : x ∈ l ∨ ∃ y ∈ l, x = { y with vruntime := y.vruntime + d, vdeadline := y.vruntime + d + y.slice } := by
  induction l with
  | nil => simp [advanceEntity] at h
  | cons a t ih => simp only [advanceEntity] at h; grind
theorem pb (V W : Nat) (l : List SchedEntity) : ∀ b, pickBestEligible V W l = some b → b ∈ l := by
  induction l with
  | nil => intro b h; simp [pickBestEligible] at h
  | cons a t ih => intro b h; simp only [pickBestEligible] at h; grind
theorem sw (d : Nat) (l : List SchedEntity) (b : SchedEntity) (hn : NoDupIds l) (hb : b ∈ l) : sumWeightedVruntime (advanceEntity b.id d l) = sumWeightedVruntime l + b.weight * d := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    by_cases c : a.id = b.id
    · have e : a = b := NoDupIds_SchedEntity_id_uq_hh (a :: t) hn a b (by simp) hb c
      subst e; simp [advanceEntity, sumWeightedVruntime, Nat.mul_add]; omega
    · have hb2 : b ∈ t := by rcases List.mem_cons.1 hb with g | g; exact absurd (by rw [g]) c; exact g
      have := ih hn.2 hb2; simp [advanceEntity, sumWeightedVruntime, c]; omega
theorem pe (V W : Nat) (l : List SchedEntity) : (pickBestEligible V W l = none → ∀ e ∈ l, eligible V W e = false) ∧ ∀ b, pickBestEligible V W l = some b → eligible V W b = true ∧ ∀ e ∈ l, eligible V W e = true → b.vdeadline ≤ e.vdeadline := by
  induction l with
  | nil => simp [pickBestEligible]
  | cons a t ih => simp only [pickBestEligible]; constructor <;> grind
theorem pg (V W : Nat) (l : List SchedEntity) (h0 : ∀ e ∈ l, 0 < e.weight) (h : ∀ e ∈ l, V < e.vruntime * W) : V * sumWeight l + l.length ≤ W * sumWeightedVruntime l := by
  induction l with
  | nil => simp [sumWeight, sumWeightedVruntime]
  | cons a t ih =>
    have i := ih (fun e he => h0 e (by simp [he])) (fun e he => h e (by simp [he]))
    have p := h0 a (by simp)
    have q : a.weight * (V + 1) ≤ a.weight * (a.vruntime * W) := Nat.mul_le_mul_left _ (h a (by simp))
    have r : W * (a.weight * a.vruntime) = a.weight * (a.vruntime * W) := by rw [Nat.mul_comm W, Nat.mul_assoc]
    have u : V * a.weight = a.weight * V := Nat.mul_comm _ _
    simp only [sumWeight, sumWeightedVruntime, List.length_cons, Nat.mul_add] at *; omega
theorem pv (s : EevdfState) (h : ValidEevdf s) (hn : s.rq ≠ []) : ∃ e, e ∈ s.rq ∧ e.vruntime * s.totalWeight ≤ s.weightedVruntime := by
  apply Classical.byContradiction; intro c
  have g := pg s.weightedVruntime s.totalWeight s.rq (fun e he => (h.1 e he).1) (fun e he => Nat.lt_of_not_le (fun k => c ⟨e, he, k⟩))
  rw [← h.2.1, ← h.2.2.1, Nat.mul_comm] at g
  have := List.length_pos_iff.2 hn; omega
--nohint pe
--nohint pg
--nohint pv
--nohint am
--nohint pb
--nohint sw

set_option maxHeartbeats 0 in
theorem step_ok (s : EevdfState) (op : EevdfOp) (h : ValidEevdf s) : ValidEevdf (stepEevdf s op) := by
  have hv0 := h
  simp only [ValidEevdf] at h
  cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEevdf]); (repeat' apply And.intro)))
  · grind [hasId, hasId_ex_id, hasId_gx, hasId_app_or]
  · grind [sumWeight, hasId, sumWeight_append, hasId_ex_id, hasId_gx, sumWeight_app_add, hasId_app_or]
  · grind [sumWeightedVruntime, hasId, sumWeightedVruntime_append, hasId_ex_id, hasId_gx, sumWeightedVruntime_app_add, hasId_app_or]
  · grind [hasId, hasId_ex_id, hasId_gx, hasId_app_or]
  · grind [hasId, NoDupIds, hasId_ex_id, hasId_gx, hasId_app_or, NoDupIds_ap_id]
  · grind [hasId, hasId_ex_id, hasId_gx, hasId_app_or]
  · grind [removeEntity, removeEntity_xl, removeEntity_xm, removeEntity_xu]
  · grind [sumWeight, removeEntity, sumWeight_append, sumWeight_app_add, removeEntity_xl, removeEntity_xm, removeEntity_xu]
  · grind [sumWeightedVruntime, removeEntity, sumWeightedVruntime_append, sumWeightedVruntime_app_add, removeEntity_xl, removeEntity_xm, removeEntity_xu]
  · grind [NoDupIds, removeEntity, NoDupIds_ap_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp]
  · grind [removeEntity, removeEntity_xl, removeEntity_xm, removeEntity_xu]
  · intro e he; rcases am _ _ _ _ he with g | ⟨y, y1, y3⟩
    · exact h.1 e g
    · have w := h.1 y y1; subst y3; exact ⟨w.1, rfl⟩
  · grind [sumWeight, pickBestEligible, advanceEntity, sumWeight_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, sumWeight_app_add, pickBestEligible_pk]
  · rw [sw _ _ _ h.2.2.2.1 (pb _ _ _ _ (by assumption)), ← h.2.2.1]
  · grind [NoDupIds, pickBestEligible, advanceEntity, advanceEntity_len_le, advanceEntity_len_eq, NoDupIds_ap_id, NoDupIds_advanceEntity_id, pickBestEligible_pk]
  · grind [pickBestEligible, advanceEntity, advanceEntity_len_le, advanceEntity_len_eq, pickBestEligible_pk]
theorem run_ok (ops : List EevdfOp) : ∀ s, ValidEevdf s → ValidEevdf (runEevdf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEevdf (initEevdf ) := by
  first | (simp [ValidEevdf, initEevdf, sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk]; done) | grind [ValidEevdf, initEevdf, sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk] | (simp [ValidEevdf, initEevdf, sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk]; omega)
theorem reach_ok  (ops : List EevdfOp) : ValidEevdf (runEevdf (initEevdf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEevdf (initEevdf ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEevdf, initEevdf, sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk]; done) | grind [ValidEevdf, initEevdf, sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk] | (simp [ValidEevdf, initEevdf, sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk]; omega))
  · exact pv _ (by first | assumption | exact run_ok _ _ init_ok | grind) (by assumption)
  · grind [ValidEevdf, stepEevdf, sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk]
  · exact ((pe _ _ _).2 _ (by assumption)).1
  · exact ((pe _ _ _).2 _ (by assumption)).2 _ (by assumption) (by assumption)
  · rfl
  · rfl
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [sumWeight, sumWeightedVruntime, hasId, NoDupIds, eligible, pickBestEligible, removeEntity, advanceEntity, sumWeight_append, sumWeightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, sumWeight_advanceEntity_eq, sumWeight_advanceEntity_le, hasId_ex_id, hasId_gx, sumWeight_app_add, sumWeightedVruntime_app_add, hasId_app_or, NoDupIds_ap_id, NoDupIds_advanceEntity_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, NoDupIds_removeEntity_id_xp, pickBestEligible_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
