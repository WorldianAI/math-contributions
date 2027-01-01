/-
  AutoPrize (autoprize.org), problem linux-sched-eevdf-eligible-vdeadline-dispatch
  Accepted 2026-12-31, proof id 60250, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem totalWeight_append (l m : List SchedEntity) : totalWeight (l ++ m) = totalWeight l + totalWeight m := by
  induction l <;> first | grind [totalWeight] | grind (splits := 20) [totalWeight, Option.isSome]
theorem weightedVrtSum_append (l m : List SchedEntity) : weightedVrtSum (l ++ m) = weightedVrtSum l + weightedVrtSum m := by
  induction l <;> first | grind [weightedVrtSum] | grind (splits := 20) [weightedVrtSum, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem totalWeight_app_add  (l m : List SchedEntity) : totalWeight  (l ++ m) = totalWeight  l + totalWeight  m := by
  induction l <;> first | grind [totalWeight] | grind (splits := 20) [totalWeight, Option.isSome]
theorem weightedVrtSum_app_add  (l m : List SchedEntity) : weightedVrtSum  (l ++ m) = weightedVrtSum  l + weightedVrtSum  m := by
  induction l <;> first | grind [weightedVrtSum] | grind (splits := 20) [weightedVrtSum, Option.isSome]
theorem removeEntity_pm (k : Nat) (l : List SchedEntity) (x : SchedEntity) (h : x ∈ (removeEntity k l).1) : x ∈ l := by
  induction l <;> first | grind [removeEntity] | grind (splits := 20) [removeEntity, Option.isSome]
theorem removeEntity_pl (k : Nat) (l : List SchedEntity) (h : (removeEntity k l).2 = true) : (removeEntity k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeEntity] | grind (splits := 20) [removeEntity, Option.isSome]
theorem removeEntity_pf (k : Nat) (l : List SchedEntity) (h : (removeEntity k l).2 = false) : (removeEntity k l).1 = l := by
  induction l <;> first | grind [removeEntity] | grind (splits := 20) [removeEntity, Option.isSome]
theorem yieldEntityAux_pf (k : Nat) (l : List SchedEntity) (h : (yieldEntityAux k l).2 = false) : (yieldEntityAux k l).1 = l := by
  induction l <;> first | grind [yieldEntityAux] | grind (splits := 20) [yieldEntityAux, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : SchedEntity) (l : List SchedEntity) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_SchedEntity_tid_uq_hh (l : List SchedEntity) (hn : NoDupNat (l.map (·.tid))) (x y : SchedEntity) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SchedEntity_tid_ax_hh (l : List SchedEntity) (a : SchedEntity) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem totalWeight_xa_hh  (l m : List SchedEntity) : totalWeight  (l ++ m) = totalWeight  l + totalWeight  m := by
  induction l with
  | nil => simp [totalWeight]
  | cons a0 t ih => simp only [List.cons_append, totalWeight, ih]; omega
theorem weightedVrtSum_xa_hh  (l m : List SchedEntity) : weightedVrtSum  (l ++ m) = weightedVrtSum  l + weightedVrtSum  m := by
  induction l with
  | nil => simp [weightedVrtSum]
  | cons a0 t ih => simp only [List.cons_append, weightedVrtSum, ih]; omega
theorem removeEntity_xs_hh (tid0 : Nat) (l : List SchedEntity) (h : (removeEntity tid0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeEntity tid0 l).1 = a ++ b ∧ (x.tid == tid0) := by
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
theorem removeEntity_xl (tid0 : Nat) (l : List SchedEntity) (h : (removeEntity tid0 l).2 = true) : (removeEntity tid0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeEntity_xu (tid0 : Nat) (l : List SchedEntity) (h : (removeEntity tid0 l).2 = true) (y : SchedEntity) (hy : y ∈ (removeEntity tid0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeEntity_xv (tid0 : Nat) (l : List SchedEntity) (h : (removeEntity tid0 l).2 = true) (y : SchedEntity) (hy : y ∈ l) (hc : ¬ (y.tid == tid0)) : y ∈ (removeEntity tid0 l).1 := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem removeEntity_tid_xn_hh (tid0 : Nat) (l : List SchedEntity) (h : (removeEntity tid0 l).2 = true) (hn : (l.map (·.tid)).Nodup) : ((removeEntity tid0 l).1.map (·.tid)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeEntity_tid_xp (tid0 : Nat) (l : List SchedEntity) (h : (removeEntity tid0 l).2 = true) (hn : NoDupNat (l.map (·.tid))) : NoDupNat ((removeEntity tid0 l).1.map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeEntity_tid_xn_hh (h := h) (hn := hn)
theorem removeEntity_xz (tid0 : Nat) (l : List SchedEntity) (h : (removeEntity tid0 l).2 = false) : (removeEntity tid0 l).1 = l := by
  induction l with
  | nil => simp [removeEntity]
  | cons a0 t ih => simp only [removeEntity] at h ⊢; split <;> simp_all
theorem yieldEntityAux_xz (tid0 : Nat) (l : List SchedEntity) (h : (yieldEntityAux tid0 l).2 = false) : (yieldEntityAux tid0 l).1 = l := by
  induction l with
  | nil => simp [yieldEntityAux]
  | cons a0 t ih => simp only [yieldEntityAux] at h ⊢; split <;> simp_all
theorem pickBestAux_pk (rq0 : List SchedEntity) (l : List SchedEntity) : ∀ (o : Option SchedEntity) (e : SchedEntity) (h : pickBestAux rq0 o l = some e), o = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [pickBestAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [pickBestAux] | (cases o <;> simp only [pickBestAux] at h <;> grind)
theorem pickEevdf_pk (rq0 : List SchedEntity) (e : SchedEntity) (h : pickEevdf rq0 = some e) : e ∈ rq0 := by
  grind [pickEevdf, pickBestAux_pk, List.mem_filter]
theorem totalWeight_ml_hh  (l : List SchedEntity) (e : SchedEntity) (h : e ∈ l) : totalWeight  [e] ≤ totalWeight  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalWeight]; omega
                    · have := ih g; simp only [totalWeight] at *; omega
grind_pattern totalWeight_ml_hh => totalWeight  l, e ∈ l
theorem weightedVrtSum_ml_hh  (l : List SchedEntity) (e : SchedEntity) (h : e ∈ l) : weightedVrtSum  [e] ≤ weightedVrtSum  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [weightedVrtSum]; omega
                    · have := ih g; simp only [weightedVrtSum] at *; omega
grind_pattern weightedVrtSum_ml_hh => weightedVrtSum  l, e ∈ l
--auto
def G (l : List SchedEntity) : Prop := ∀ e ∈ l, 0 < e.weight ∧ 0 < e.slice ∧ e.vruntime < e.vdeadline
theorem np (l : List SchedEntity) (h : G l) (n : l ≠ []) : 0 < totalWeight l := by
  cases l with
  | nil => exact absurd rfl n
  | cons a t => have := (h a (by simp)).1; simp only [totalWeight]; omega
theorem ch (i d : Nat) (l : List SchedEntity) : (chargeEntity i d l).1.map (fun e => e.tid) = l.map (fun e => e.tid) ∧ (G l → G (chargeEntity i d l).1) ∧ (chargeEntity i d l).1.length = l.length := by
  induction l with
  | nil => exact ⟨rfl, fun h => h, rfl⟩
  | cons a t ih =>
    have T : ∀ (b : SchedEntity) (r : List SchedEntity), 0 < b.weight ∧ 0 < b.slice ∧ b.vruntime < b.vdeadline → G r → G (b :: r) := by
      intro b r h g e m; rcases List.mem_cons.1 m with m | m
      · rw [m]; exact h
      · exact g e m
    simp only [chargeEntity]; split
    · split
      · refine ⟨rfl, fun h => T _ _ ?_ (fun e m => h e (List.mem_cons_of_mem _ m)), rfl⟩
        have q := h a (by simp); exact ⟨q.1, q.2.1, Nat.lt_add_of_pos_right q.2.1⟩
      · rename_i z; refine ⟨rfl, fun h => T _ _ ?_ (fun e m => h e (List.mem_cons_of_mem _ m)), rfl⟩
        have q := h a (by simp); exact ⟨q.1, q.2.1, by simp only [decide_eq_true_eq] at z; show a.vruntime + d < a.vdeadline; omega⟩
    · exact ⟨by simp only [List.map_cons, ih.1], fun h => T _ _ (h a (by simp)) (ih.2.1 (fun e m => h e (List.mem_cons_of_mem _ m))), by simp only [List.length_cons, ih.2.2]⟩
theorem yi (i : Nat) (l : List SchedEntity) : (yieldEntityAux i l).1.map (fun e => e.tid) = l.map (fun e => e.tid) ∧ (G l → G (yieldEntityAux i l).1) ∧ (yieldEntityAux i l).1.length = l.length := by
  induction l with
  | nil => exact ⟨rfl, fun h => h, rfl⟩
  | cons a t ih =>
    have T : ∀ (b : SchedEntity) (r : List SchedEntity), 0 < b.weight ∧ 0 < b.slice ∧ b.vruntime < b.vdeadline → G r → G (b :: r) := by
      intro b r h g e m; rcases List.mem_cons.1 m with m | m
      · rw [m]; exact h
      · exact g e m
    simp only [yieldEntityAux]; split
    · refine ⟨rfl, fun h => T _ _ ?_ (fun e m => h e (List.mem_cons_of_mem _ m)), rfl⟩
      have q := h a (by simp); exact ⟨q.1, q.2.1, Nat.lt_add_of_pos_right q.2.1⟩
    · exact ⟨by simp only [List.map_cons, ih.1], fun h => T _ _ (h a (by simp)) (ih.2.1 (fun e m => h e (List.mem_cons_of_mem _ m))), by simp only [List.length_cons, ih.2.2]⟩
theorem rm (i : Nat) (l : List SchedEntity) : ∀ e ∈ (removeEntity i l).1, e ∈ l := by
  induction l with
  | nil => exact fun e m => m
  | cons a t ih => intro e m; simp only [removeEntity] at m; split at m
                   · exact List.mem_cons_of_mem _ m
                   · rcases List.mem_cons.1 m with m | m
                     · rw [m]; simp
                     · exact List.mem_cons_of_mem _ (ih e m)
theorem pb (rq l : List SchedEntity) : ∀ b r, pickBestAux rq b l = some r → (b = some r ∨ (r ∈ l ∧ isEligible rq r = true)) ∧ (∀ c, b = some c → r.vdeadline ≤ c.vdeadline) ∧ ∀ e ∈ l, isEligible rq e = true → r.vdeadline ≤ e.vdeadline := by
  induction l with
  | nil => intro b r h; have h : b = some r := h; exact ⟨Or.inl h, fun c e => by rw [h] at e; cases e; exact Nat.le_refl _, fun e m => (by cases m)⟩
  | cons a t ih =>
    have K : ∀ r, pickBestAux rq (some a) t = some r → isEligible rq a = true → (r ∈ a :: t ∧ isEligible rq r = true) ∧ r.vdeadline ≤ a.vdeadline ∧ ∀ e ∈ a :: t, isEligible rq e = true → r.vdeadline ≤ e.vdeadline := by
      intro r h z; obtain ⟨p, q, w⟩ := ih _ _ h; refine ⟨?_, q a rfl, fun e m y => ?_⟩
      · rcases p with p | p
        · cases p; exact ⟨by simp, z⟩
        · exact ⟨List.mem_cons_of_mem _ p.1, p.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact q a rfl
        · exact w e m y
    intro b r h; simp only [pickBestAux] at h; split at h
    · rename_i z; split at h
      · obtain ⟨p, q, w⟩ := K r h z; exact ⟨Or.inr p, fun c e => (by cases e), w⟩
      · rename_i c; split at h
        · rename_i y; obtain ⟨p, q, w⟩ := K r h z; simp only [decide_eq_true_eq] at y
          exact ⟨Or.inr p, fun c' e => by cases e; omega, w⟩
        · rename_i y; simp only [decide_eq_true_eq] at y; obtain ⟨p, q, w⟩ := ih _ _ h; have q0 := q _ rfl
          refine ⟨p.imp id (fun p => ⟨List.mem_cons_of_mem _ p.1, p.2⟩), q, fun e m k => ?_⟩
          rcases List.mem_cons.1 m with m | m
          · rw [m]; omega
          · exact w e m k
    · rename_i z; obtain ⟨p, q, w⟩ := ih _ _ h
      refine ⟨p.imp id (fun p => ⟨List.mem_cons_of_mem _ p.1, p.2⟩), q, fun e m k => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m] at k; exact absurd k z
      · exact w e m k
theorem mi (l : List SchedEntity) (h : l ≠ []) : ∃ e ∈ l, ∀ e' ∈ l, e.vruntime ≤ e'.vruntime := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih =>
    by_cases z : t = []
    · subst z; exact ⟨a, by simp, fun e m => by rw [List.mem_singleton.1 m]; exact Nat.le_refl _⟩
    · obtain ⟨e, m, g⟩ := ih z; by_cases y : a.vruntime ≤ e.vruntime
      · refine ⟨a, by simp, fun e' m' => ?_⟩; rcases List.mem_cons.1 m' with m' | m'
        · rw [m']; exact Nat.le_refl _
        · exact Nat.le_trans y (g e' m')
      · refine ⟨e, List.mem_cons_of_mem _ m, fun e' m' => ?_⟩; rcases List.mem_cons.1 m' with m' | m'
        · rw [m']; omega
        · exact g e' m'
theorem ws (v : Nat) (l : List SchedEntity) (h : ∀ e ∈ l, v ≤ e.vruntime) : v * totalWeight l ≤ weightedVrtSum l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => have q := ih (fun e m => h e (List.mem_cons_of_mem _ m)); have p := Nat.mul_le_mul_left a.weight (h a (by simp))
                   simp only [totalWeight, weightedVrtSum, Nat.mul_add]; rw [Nat.mul_comm v a.weight]; exact Nat.add_le_add p q
theorem el (l : List SchedEntity) (h : l ≠ []) : ∃ e ∈ l, isEligible l e = true := by
  obtain ⟨e, m, g⟩ := mi l h; exact ⟨e, m, decide_eq_true (ws _ _ g)⟩
--nohint G
--nohint np
--nohint ch
--nohint yi
--nohint rm
--nohint pb
--nohint mi
--nohint ws
--nohint el

set_option maxHeartbeats 0 in
theorem step_ok (s : EevdfState) (op : EevdfOp) (h : ValidEevdf s) : ValidEevdf (stepEevdf s op) := by
  simp only [ValidEevdf] at h
  cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEevdf]); (repeat' apply And.intro)))
  · grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, NoDupNat_tid_ap_id]
  · grind [totalWeight, weightedVrtSum, avgVruntime, totalWeight_append, weightedVrtSum_append, totalWeight_app_add, weightedVrtSum_app_add]
  · grind [totalWeight, weightedVrtSum, avgVruntime, totalWeight_append, weightedVrtSum_append, totalWeight_app_add, weightedVrtSum_app_add]
  · omega
  · grind [totalWeight, weightedVrtSum, avgVruntime, totalWeight_append, weightedVrtSum_append, totalWeight_app_add, weightedVrtSum_app_add]
  · show NoDupNat (List.map _ (chargeEntity _ _ s.rq).1); rw [(ch _ _ _).1]; exact h.1
  · exact (ch _ _ _).2.1 h.2.1
  · rw [(ch _ _ _).2.2]; exact h.2.2.1
  · omega
  · exact np _ ((ch _ _ _).2.1 h.2.1)
  · show NoDupNat (List.map _ (chargeEntity _ _ s.rq).1); rw [(ch _ _ _).1]; exact h.1
  · exact (ch _ _ _).2.1 h.2.1
  · rw [(ch _ _ _).2.2]; exact h.2.2.1
  · omega
  · exact np _ ((ch _ _ _).2.1 h.2.1)
  · grind [NoDupNat, removeEntity, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz]
  · grind [removeEntity, removeEntity_pm, removeEntity_pl, removeEntity_pf, removeEntity_xl, removeEntity_xu, removeEntity_xv, removeEntity_xz]
  · grind [removeEntity, removeEntity_pm, removeEntity_pl, removeEntity_pf, removeEntity_xl, removeEntity_xu, removeEntity_xv, removeEntity_xz]
  · omega
  · exact np _ (fun e m => h.2.1 e (rm _ _ e m))
  · show NoDupNat (List.map _ (yieldEntityAux _ s.rq).1); rw [(yi _ _).1]; exact h.1
  · exact (yi _ _).2.1 h.2.1
  · rw [(yi _ _).2.2]; exact h.2.2.1
  · omega
  · exact np _ ((yi _ _).2.1 h.2.1)
theorem run_ok (ops : List EevdfOp) : ∀ s, ValidEevdf s → ValidEevdf (runEevdf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEevdf (initEevdf ) := by
  first | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]; done) | grind [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk] | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]; omega)
theorem reach_ok  (ops : List EevdfOp) : ValidEevdf (runEevdf (initEevdf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEevdf (initEevdf ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]; done) | grind [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk] | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]; omega))
  · exact el _ (by assumption)
  · rename_i rq e h; rcases (pb _ _ _ _ h).1 with p | p
    · cases p
    · exact p.1
  · rename_i rq e h; rcases (pb _ _ _ _ h).1 with p | p
    · cases p
    · exact p.2
  · rename_i rq e h e' m k; exact (pb _ _ _ _ h).2.2 e' m k
  · (simp_all [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, initEevdf, stepEevdf, runEevdf, ValidEevdf, eevdfWitnessTrace, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]; done)
  · (simp_all [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, initEevdf, stepEevdf, runEevdf, ValidEevdf, eevdfWitnessTrace, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVrtSum, avgVruntime, isEligible, pickBestAux, pickEevdf, chargeEntity, removeEntity, yieldEntityAux, totalWeight_append, weightedVrtSum_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVrtSum_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, yieldEntityAux_pf, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, removeEntity_xz, yieldEntityAux_xz, pickBestAux_pk, pickEevdf_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
