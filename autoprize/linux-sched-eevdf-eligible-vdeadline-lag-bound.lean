/-
  AutoPrize (autoprize.org), problem linux-sched-eevdf-eligible-vdeadline-lag-bound
  Accepted 2026-12-31, proof id 60223, first solver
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
theorem weightedVruntime_append (l m : List SchedEntity) : weightedVruntime (l ++ m) = weightedVruntime l + weightedVruntime m := by
  induction l <;> first | grind [weightedVruntime] | grind (splits := 20) [weightedVruntime, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem advanceEntity_len_le (pid delta : Nat) (l : List SchedEntity) : (advanceEntity pid delta l).length ≤ l.length := by
  induction l <;> first | grind [advanceEntity] | grind (splits := 20) [advanceEntity, Option.isSome]
theorem advanceEntity_len_eq (pid delta : Nat) (l : List SchedEntity) : (advanceEntity pid delta l).length = l.length := by
  induction l <;> first | grind [advanceEntity] | grind (splits := 20) [advanceEntity, Option.isSome]
theorem totalWeight_advanceEntity_eq (pid delta : Nat) (l : List SchedEntity) : totalWeight (advanceEntity pid delta l) = totalWeight l := by
  induction l <;> first | grind [advanceEntity, totalWeight] | grind (splits := 20) [advanceEntity, totalWeight, Option.isSome]
theorem totalWeight_advanceEntity_le (pid delta : Nat) (l : List SchedEntity) : totalWeight (advanceEntity pid delta l) ≤ totalWeight l := by
  induction l <;> first | grind [advanceEntity, totalWeight] | grind (splits := 20) [advanceEntity, totalWeight, Option.isSome]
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
theorem weightedVruntime_app_add  (l m : List SchedEntity) : weightedVruntime  (l ++ m) = weightedVruntime  l + weightedVruntime  m := by
  induction l <;> first | grind [weightedVruntime] | grind (splits := 20) [weightedVruntime, Option.isSome]
theorem removeEntity_pm (k : Nat) (l : List SchedEntity) (x : SchedEntity) (h : x ∈ (removeEntity k l).1) : x ∈ l := by
  induction l <;> first | grind [removeEntity] | grind (splits := 20) [removeEntity, Option.isSome]
theorem removeEntity_pl (k : Nat) (l : List SchedEntity) (h : (removeEntity k l).2 = true) : (removeEntity k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeEntity] | grind (splits := 20) [removeEntity, Option.isSome]
theorem removeEntity_pf (k : Nat) (l : List SchedEntity) (h : (removeEntity k l).2 = false) : (removeEntity k l).1 = l := by
  induction l <;> first | grind [removeEntity] | grind (splits := 20) [removeEntity, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_pid_ap_id (a : SchedEntity) (l : List SchedEntity) (h : NoDupNat (l.map (·.pid))) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem advanceEntity_pid_s_hh (pid delta : Nat) (l : List SchedEntity) : ((advanceEntity pid delta l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [advanceEntity]
  | cons a0 t ih =>
    simp only [advanceEntity, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_pid_advanceEntity_id (pid delta : Nat) (l : List SchedEntity) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((advanceEntity pid delta l).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (advanceEntity_pid_s_hh pid delta l)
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
theorem NoDupNat_SchedEntity_pid_uq_hh (l : List SchedEntity) (hn : NoDupNat (l.map (·.pid))) (x y : SchedEntity) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SchedEntity_pid_ax_hh (l : List SchedEntity) (a : SchedEntity) (hn : NoDupNat (l.map (·.pid))) (h : ∀ y ∈ l, y.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeEntity_xs_hh (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeEntity pid0 l).1 = a ++ b ∧ (x.pid == pid0) := by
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
theorem removeEntity_xl (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) : (removeEntity pid0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeEntity_xu (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) (y : SchedEntity) (hy : y ∈ (removeEntity pid0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeEntity_xv (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) (y : SchedEntity) (hy : y ∈ l) (hc : ¬ (y.pid == pid0)) : y ∈ (removeEntity pid0 l).1 := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem totalWeight_xa_hh  (l m : List SchedEntity) : totalWeight  (l ++ m) = totalWeight  l + totalWeight  m := by
  induction l with
  | nil => simp [totalWeight]
  | cons a0 t ih => simp only [List.cons_append, totalWeight, ih]; omega
theorem weightedVruntime_xa_hh  (l m : List SchedEntity) : weightedVruntime  (l ++ m) = weightedVruntime  l + weightedVruntime  m := by
  induction l with
  | nil => simp [weightedVruntime]
  | cons a0 t ih => simp only [List.cons_append, weightedVruntime, ih]; omega
theorem removeEntity_pid_xn_hh (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) (hn : (l.map (·.pid)).Nodup) : ((removeEntity pid0 l).1.map (·.pid)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeEntity_pid_xp (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) (hn : NoDupNat (l.map (·.pid))) : NoDupNat ((removeEntity pid0 l).1.map (·.pid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeEntity_pid_xn_hh (h := h) (hn := hn)
theorem removeEntity_xz (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = false) : (removeEntity pid0 l).1 = l := by
  induction l with
  | nil => simp [removeEntity]
  | cons a0 t ih => simp only [removeEntity] at h ⊢; split <;> simp_all
theorem advanceEntity_yz_hh (pid0 delta0 : Nat) (l : List SchedEntity) (h : ∀ y ∈ l, y.pid ≠ pid0) : advanceEntity pid0 delta0 l = l := by
  induction l with
  | nil => simp [advanceEntity]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [advanceEntity, *]
theorem pickMinDlAux_pk  (l : List SchedEntity) : ∀ (best0 : Option SchedEntity) (e : SchedEntity) (h : pickMinDlAux best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [pickMinDlAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [pickMinDlAux] | (cases o <;> simp only [pickMinDlAux] at h <;> grind)
theorem totalWeight_ml_hh  (l : List SchedEntity) (e : SchedEntity) (h : e ∈ l) : totalWeight  [e] ≤ totalWeight  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalWeight]; omega
                    · have := ih g; simp only [totalWeight] at *; omega
grind_pattern totalWeight_ml_hh => totalWeight  l, e ∈ l
theorem weightedVruntime_ml_hh  (l : List SchedEntity) (e : SchedEntity) (h : e ∈ l) : weightedVruntime  [e] ≤ weightedVruntime  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [weightedVruntime]; omega
                    · have := ih g; simp only [weightedVruntime] at *; omega
grind_pattern weightedVruntime_ml_hh => weightedVruntime  l, e ∈ l
theorem totalWeight_advanceEntity_lx_hh  (pid0 delta0 : Nat) (l : List SchedEntity) : totalWeight  (advanceEntity pid0 delta0 l) ≤ totalWeight  l := by
  induction l with
  | nil => simp [advanceEntity, totalWeight]
  | cons a0 t ih => simp only [advanceEntity, totalWeight]; (repeat' split) <;> simp_all [totalWeight] <;> omega
grind_pattern totalWeight_advanceEntity_lx_hh => totalWeight  (advanceEntity pid0 delta0 l)
--auto
theorem av (k d : Nat) (l : List SchedEntity) : (advanceEntity k d l).map (fun e => e.pid) = l.map (fun e => e.pid) ∧ ∀ e ∈ advanceEntity k d l, ∃ x ∈ l, e.weight = x.weight ∧ e.slice = x.slice ∧ x.vruntime ≤ e.vruntime ∧ (0 < x.slice → x.vruntime < x.vdeadline → e.vruntime < e.vdeadline) := by
  induction l with
  | nil => simp [advanceEntity]
  | cons a t ih =>
    simp only [advanceEntity]; split
    · refine ⟨rfl, List.forall_mem_cons.2 ⟨⟨a, by simp, rfl, rfl, Nat.le_add_right _ _, fun h _ => ?_⟩, fun e he => ⟨e, List.mem_cons_of_mem _ he, rfl, rfl, Nat.le_refl _, fun _ h => h⟩⟩⟩
      dsimp only; split
      · rename_i c; simpa using c
      · omega
    · refine ⟨by simp only [List.map_cons, ih.1], List.forall_mem_cons.2 ⟨⟨a, by simp, rfl, rfl, Nat.le_refl _, fun _ h => h⟩, fun e he => ?_⟩⟩
      obtain ⟨x, x1, x2⟩ := ih.2 e he; exact ⟨x, List.mem_cons_of_mem _ x1, x2⟩
theorem rs (k : Nat) (l : List SchedEntity) : (removeEntity k l).1.Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeEntity]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons_cons _
theorem mo (l : List SchedEntity) : (∀ m, minVruntimeOpt l = some m → ∀ e ∈ l, m ≤ e.vruntime) ∧ (minVruntimeOpt l = none → l = []) := by
  induction l with
  | nil => simp [minVruntimeOpt]
  | cons a t ih =>
    refine ⟨fun m h e he => ?_, fun h => ?_⟩ <;> simp only [minVruntimeOpt] at h <;> split at h
    · rename_i c; cases h; rw [ih.2 c] at he; rw [List.mem_singleton.1 he]; exact Nat.le_refl _
    · rename_i z c; cases h; rcases List.mem_cons.1 he with g | g
      · rw [g]; exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih.1 _ c e g)
    · cases h
    · cases h
theorem ps (l : List SchedEntity) : ∀ b, ∃ e, pickMinDlAux (some b) l = some e ∧ (e = b ∨ e ∈ l) ∧ e.vdeadline ≤ b.vdeadline ∧ ∀ x ∈ l, e.vdeadline ≤ x.vdeadline := by
  induction l with
  | nil => intro b; exact ⟨b, rfl, Or.inl rfl, Nat.le_refl _, by simp⟩
  | cons a t ih =>
    intro b; simp only [pickMinDlAux]; by_cases c : a.vdeadline < b.vdeadline
    · rw [if_pos (by simpa using c)]; obtain ⟨e, e1, e2, e3, e4⟩ := ih a
      refine ⟨e, e1, Or.inr ?_, by omega, List.forall_mem_cons.2 ⟨e3, e4⟩⟩; rcases e2 with g | g
      · rw [g]; simp
      · exact List.mem_cons_of_mem _ g
    · rw [if_neg (by simpa using c)]; obtain ⟨e, e1, e2, e3, e4⟩ := ih b
      exact ⟨e, e1, e2.imp id (List.mem_cons_of_mem _), e3, List.forall_mem_cons.2 ⟨by omega, e4⟩⟩
theorem pn (l : List SchedEntity) (h : l ≠ []) : ∃ e, pickMinDlAux none l = some e ∧ e ∈ l ∧ ∀ x ∈ l, e.vdeadline ≤ x.vdeadline := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => obtain ⟨e, e1, e2, e3, e4⟩ := ps t a; exact ⟨e, e1, by rcases e2 with g | g; exact g ▸ List.mem_cons_self; exact List.mem_cons_of_mem _ g, List.forall_mem_cons.2 ⟨e3, e4⟩⟩
theorem pe (l : List SchedEntity) (e : SchedEntity) (h : pickEevdf l = some e) : e ∈ l ∧ isEligible l e = true ∧ ∀ x ∈ l, isEligible l x = true → e.vdeadline ≤ x.vdeadline := by
  unfold pickEevdf at h; by_cases c : l.filter (isEligible l) = []
  · rw [c] at h; cases h
  · obtain ⟨y, y1, y2, y3⟩ := pn _ c; rw [y1] at h; cases h; have z := List.mem_filter.1 y2; exact ⟨z.1, z.2, fun x hx q => y3 x (List.mem_filter.2 ⟨hx, q⟩)⟩
theorem wt (K T : Nat) (l : List SchedEntity) (h : ∀ e ∈ l, K + 1 ≤ e.vruntime * T) : (K + 1) * totalWeight l ≤ weightedVruntime l * T := by
  induction l with
  | nil => simp [totalWeight, weightedVruntime]
  | cons a t ih =>
    rw [List.forall_mem_cons] at h; have i := ih h.2; have j := Nat.mul_le_mul_left a.weight h.1
    simp only [totalWeight, weightedVruntime]; rw [Nat.mul_add, Nat.add_mul (a.weight * a.vruntime), Nat.mul_comm (K + 1) a.weight, Nat.mul_assoc]; exact Nat.add_le_add j i
theorem ex (l : List SchedEntity) (h : l ≠ []) : ∃ e ∈ l, isEligible l e = true := by
  apply Classical.byContradiction; intro n
  have w := wt (weightedVruntime l) (totalWeight l) l (fun e he => by
    have : ¬ isEligible l e = true := fun q => n ⟨e, he, q⟩
    unfold isEligible at this; simp at this; omega)
  rw [Nat.add_mul, Nat.one_mul] at w; have z : totalWeight l = 0 := by omega
  cases l with
  | nil => exact h rfl
  | cons a t => exact n ⟨a, by simp, by unfold isEligible; rw [z]; simp⟩
--nohint av
--nohint rs
--nohint mo
--nohint ps
--nohint pn
--nohint pe
--nohint wt
--nohint ex

set_option maxHeartbeats 0 in
theorem step_ok (s : EevdfState) (op : EevdfOp) (h : ValidEevdf s) : ValidEevdf (stepEevdf s op) := by
  simp only [ValidEevdf] at h
  cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEevdf]); (repeat' apply And.intro)))
  · grind [NoDupNat, totalWeight, totalWeight_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, NoDupNat_pid_ap_id]
  · grind [totalWeight, totalWeight_append, totalWeight_app_add]
  · grind [totalWeight, totalWeight_append, totalWeight_app_add]
  · grind [totalWeight, totalWeight_append, totalWeight_app_add]
  · grind [NoDupNat, totalWeight, weightedVruntime, totalWeight_append, weightedVruntime_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_pid_ap_id]
  · grind [totalWeight, weightedVruntime, totalWeight_append, weightedVruntime_append, totalWeight_app_add, weightedVruntime_app_add]
  · grind [totalWeight, weightedVruntime, totalWeight_append, weightedVruntime_append, totalWeight_app_add, weightedVruntime_app_add]
  · grind [totalWeight, weightedVruntime, totalWeight_append, weightedVruntime_append, totalWeight_app_add, weightedVruntime_app_add]
  · grind [NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, pickMinDlAux_pk]
  · intro e he; obtain ⟨x, x1, x2, x3, x4, x5⟩ := (av _ _ _).2 e he; have q := h.2.1 x x1; rw [x2, x3]; exact ⟨q.1, q.2.1, x5 q.2.1 q.2.2⟩
  · intro e he; have z := (mo _).2 (by assumption : minVruntimeOpt _ = none); rw [z] at he; cases he
  · grind [totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, advanceEntity, totalWeight_append, weightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, totalWeight_app_add, weightedVruntime_app_add, pickMinDlAux_pk]
  · grind [NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, pickMinDlAux_pk]
  · intro e he; obtain ⟨x, x1, x2, x3, x4, x5⟩ := (av _ _ _).2 e he; have q := h.2.1 x x1; rw [x2, x3]; exact ⟨q.1, q.2.1, x5 q.2.1 q.2.2⟩
  · intro e he; have a := (mo _).1 _ (by assumption) e he; obtain ⟨x, x1, x2, x3, x4, x5⟩ := (av _ _ _).2 e he; have q := h.2.2.1 x x1; exact Nat.max_le.2 ⟨Nat.le_trans q x4, a⟩
  · grind [totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, advanceEntity, totalWeight_append, weightedVruntime_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, totalWeight_app_add, weightedVruntime_app_add, pickMinDlAux_pk]
  · grind [NoDupNat, minVruntimeOpt, removeEntity, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz]
  · grind [minVruntimeOpt, removeEntity, removeEntity_pm, removeEntity_pl, removeEntity_pf, removeEntity_xl, removeEntity_xu, removeEntity_xv, removeEntity_xz]
  · grind [minVruntimeOpt, removeEntity, removeEntity_pm, removeEntity_pl, removeEntity_pf, removeEntity_xl, removeEntity_xu, removeEntity_xv, removeEntity_xz]
  · grind [minVruntimeOpt, removeEntity, removeEntity_pm, removeEntity_pl, removeEntity_pf, removeEntity_xl, removeEntity_xu, removeEntity_xv, removeEntity_xz]
  · grind [NoDupNat, minVruntimeOpt, removeEntity, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz]
  · grind [minVruntimeOpt, removeEntity, removeEntity_pm, removeEntity_pl, removeEntity_pf, removeEntity_xl, removeEntity_xu, removeEntity_xv, removeEntity_xz]
  · intro e he; have a := (mo _).1 _ (by assumption) e he; have q := h.2.2.1 e ((rs _ _).subset he); exact Nat.max_le.2 ⟨q, a⟩
  · grind [minVruntimeOpt, removeEntity, removeEntity_pm, removeEntity_pl, removeEntity_pf, removeEntity_xl, removeEntity_xu, removeEntity_xv, removeEntity_xz]
theorem run_ok (ops : List EevdfOp) : ∀ s, ValidEevdf s → ValidEevdf (runEevdf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEevdf (initEevdf ) := by
  first | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk]; done) | grind [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk] | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk]; omega)
theorem reach_ok  (ops : List EevdfOp) : ValidEevdf (runEevdf (initEevdf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEevdf (initEevdf ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk]; done) | grind [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk] | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk]; omega))
  · exact ex _ (by assumption)
  · rename_i l n; obtain ⟨e, e1, e2⟩ := ex l n; obtain ⟨y, y1, _⟩ := pn (l.filter (isEligible l)) (fun c => by have := List.mem_filter.2 ⟨e1, e2⟩; rw [c] at this; cases this); unfold pickEevdf; rw [y1]; rfl
  · exact (pe _ _ (by assumption)).1
  · exact (pe _ _ (by assumption)).2.1
  · exact (pe _ _ (by assumption)).2.2 _ (by assumption) (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVruntime, isEligible, pickMinDlAux, pickEevdf, minVruntimeOpt, removeEntity, advanceEntity, totalWeight_append, weightedVruntime_append, NoDupNat_append, advanceEntity_len_le, advanceEntity_len_eq, totalWeight_advanceEntity_eq, totalWeight_advanceEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_advanceEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, pickMinDlAux_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
