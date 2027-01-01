/-
  AutoPrize (autoprize.org), problem linux-sched-eevdf-vdeadline-lag-eligible
  Accepted 2026-12-31, proof id 59807, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_f (k : Nat) (l : List Nat) (h : memNat k l = false) : k ∉ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app (k : Nat) (l m : List Nat) : memNat k (l ++ m) = (memNat k l || memNat k m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem totalWeight_append (l m : List EevdfEntity) : totalWeight (l ++ m) = totalWeight l + totalWeight m := by
  induction l <;> first | grind [totalWeight] | grind (splits := 20) [totalWeight, Option.isSome]
theorem weightedVruntime_append (l m : List EevdfEntity) : weightedVruntime (l ++ m) = weightedVruntime l + weightedVruntime m := by
  induction l <;> first | grind [weightedVruntime] | grind (splits := 20) [weightedVruntime, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem chargeEntity_len_le (tid delta : Nat) (l : List EevdfEntity) : (chargeEntity tid delta l).length ≤ l.length := by
  induction l <;> first | grind [chargeEntity] | grind (splits := 20) [chargeEntity, Option.isSome]
theorem chargeEntity_len_eq (tid delta : Nat) (l : List EevdfEntity) : (chargeEntity tid delta l).length = l.length := by
  induction l <;> first | grind [chargeEntity] | grind (splits := 20) [chargeEntity, Option.isSome]
theorem totalWeight_chargeEntity_eq (tid delta : Nat) (l : List EevdfEntity) : totalWeight (chargeEntity tid delta l) = totalWeight l := by
  induction l <;> first | grind [chargeEntity, totalWeight] | grind (splits := 20) [chargeEntity, totalWeight, Option.isSome]
theorem totalWeight_chargeEntity_le (tid delta : Nat) (l : List EevdfEntity) : totalWeight (chargeEntity tid delta l) ≤ totalWeight l := by
  induction l <;> first | grind [chargeEntity, totalWeight] | grind (splits := 20) [chargeEntity, totalWeight, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem totalWeight_app_add  (l m : List EevdfEntity) : totalWeight  (l ++ m) = totalWeight  l + totalWeight  m := by
  induction l <;> first | grind [totalWeight] | grind (splits := 20) [totalWeight, Option.isSome]
theorem weightedVruntime_app_add  (l m : List EevdfEntity) : weightedVruntime  (l ++ m) = weightedVruntime  l + weightedVruntime  m := by
  induction l <;> first | grind [weightedVruntime] | grind (splits := 20) [weightedVruntime, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : EevdfEntity) (l : List EevdfEntity) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem chargeEntity_tid_s_hh (tid delta : Nat) (l : List EevdfEntity) : ((chargeEntity tid delta l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [chargeEntity]
  | cons a0 t ih =>
    simp only [chargeEntity, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_chargeEntity_id (tid delta : Nat) (l : List EevdfEntity) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((chargeEntity tid delta l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (chargeEntity_tid_s_hh tid delta l)
--w120
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem nds (l m : List Nat) (p : l.Sublist m) (h : NoDupNat m) : NoDupNat l := by rw [ndi] at *; exact h.sublist p
theorem nda (l : List Nat) (x : Nat) (h : NoDupNat l) (hx : x ∉ l) : NoDupNat (l ++ [x]) := by
  rw [ndi] at *; rw [List.nodup_append]; exact ⟨h, by simp, fun a ha b hb e => hx (by simp at hb; rw [← hb, ← e]; exact ha)⟩

theorem mm (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons a t ih => simp only [memNat]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, c]
theorem mv (l : List EevdfEntity) : ∀ e ∈ l, ∃ m, minVrtList l = some m ∧ m ≤ e.vruntime := by
  induction l with
  | nil => simp
  | cons a t ih => intro e he; simp only [minVrtList]; rcases List.mem_cons.1 he with g | g
                   · subst g; split
                     · exact ⟨_, rfl, Nat.le_refl _⟩
                     · exact ⟨_, rfl, Nat.min_le_left _ _⟩
                   · obtain ⟨m, h1, h2⟩ := ih e g; rw [h1]; exact ⟨_, rfl, Nat.le_trans (Nat.min_le_right _ _) h2⟩
theorem uv (c : Nat) (l : List EevdfEntity) (h : ∀ e ∈ l, 0 < e.weight ∧ 0 < e.slice ∧ c ≤ e.vruntime ∧ e.vruntime ≤ e.vdeadline) : ∀ e ∈ l, 0 < e.weight ∧ 0 < e.slice ∧ updateMinVrt c l ≤ e.vruntime ∧ e.vruntime ≤ e.vdeadline := by
  intro e he; have q := h e he; obtain ⟨m, h1, h2⟩ := mv l e he; refine ⟨q.1, q.2.1, ?_, q.2.2.2⟩
  simp only [updateMinVrt, h1]; exact Nat.max_le.2 ⟨q.2.2.1, h2⟩
theorem re (k : Nat) (l r : List EevdfEntity) (h : removeEntity k l = some r) : l.length = r.length + 1 ∧ r.Sublist l := by
  induction l generalizing r with
  | nil => simp [removeEntity] at h
  | cons a t ih => simp only [removeEntity] at h; split at h
                   · cases h; exact ⟨rfl, List.sublist_cons_self _ _⟩
                   · split at h
                     · cases h
                     · rename_i u e; cases h; have q := ih _ e; exact ⟨by simp [q.1], q.2.cons_cons a⟩
theorem ce (k d c : Nat) (l : List EevdfEntity) (h : ∀ e ∈ l, 0 < e.weight ∧ 0 < e.slice ∧ c ≤ e.vruntime ∧ e.vruntime ≤ e.vdeadline) : (chargeEntity k d l).length = l.length ∧ (chargeEntity k d l).map (fun e => e.tid) = l.map (fun e => e.tid) ∧ ∀ e ∈ chargeEntity k d l, 0 < e.weight ∧ 0 < e.slice ∧ c ≤ e.vruntime ∧ e.vruntime ≤ e.vdeadline := by
  induction l with
  | nil => simp [chargeEntity]
  | cons a t ih => have q := h a (by simp); have r := fun e he => h e (List.mem_cons_of_mem a he); simp only [chargeEntity]; split
                   · refine ⟨rfl, rfl, List.forall_mem_cons.2 ⟨⟨q.1, q.2.1, ?_, ?_⟩, r⟩⟩
                     · dsimp only; omega
                     · dsimp only; split <;> omega
                   · have z := ih r; exact ⟨by simp [z.1], by simp [z.2.1], List.forall_mem_cons.2 ⟨q, z.2.2⟩⟩
theorem v1 (s : EevdfState) (t w sl v : Nat) (h : ValidEevdf s) (h1 : ¬ (w == 0 || sl == 0 || memNat t (s.rq.map (fun e => e.tid))) = true) : ValidEevdf { s with rq := s.rq ++ [{ tid := t, weight := w, slice := sl, vruntime := Nat.max s.minVruntime v, vdeadline := Nat.max s.minVruntime v + sl }], minVruntime := updateMinVrt s.minVruntime (s.rq ++ [{ tid := t, weight := w, slice := sl, vruntime := Nat.max s.minVruntime v, vdeadline := Nat.max s.minVruntime v + sl }]), enqueuedTotal := s.enqueuedTotal + 1 } := by
  simp only [Bool.or_eq_true, beq_iff_eq, not_or, mm] at h1
  refine ⟨?_, uv _ _ fun e he => ?_, by have := h.2.2; simp only [List.length_append, List.length_singleton]; omega⟩
  · dsimp only; rw [List.map_append]; exact nda _ _ h.1 h1.2
  · rcases List.mem_append.1 he with g | g
    · exact h.2.1 e g
    · simp at g; subst g; exact ⟨by dsimp only; omega, by dsimp only; omega, Nat.le_max_left _ _, Nat.le_add_right _ _⟩
theorem v2 (s : EevdfState) (t : Nat) (r : List EevdfEntity) (h : ValidEevdf s) (h1 : removeEntity t s.rq = some r) : ValidEevdf { s with rq := r, minVruntime := updateMinVrt s.minVruntime r, dequeuedTotal := s.dequeuedTotal + 1 } := by
  have q := re _ _ _ h1; exact ⟨nds _ _ (q.2.map _) h.1, uv _ _ fun e he => h.2.1 e (q.2.subset he), by have := h.2.2; dsimp only; omega⟩
theorem v3 (s : EevdfState) (t d : Nat) (h : ValidEevdf s) : ValidEevdf { s with rq := chargeEntity t d s.rq, minVruntime := updateMinVrt s.minVruntime (chargeEntity t d s.rq), ticksTotal := s.ticksTotal + 1 } := by
  have q := ce t d _ _ h.2.1; exact ⟨by dsimp only; rw [q.2.1]; exact h.1, uv _ _ q.2.2, by dsimp only; rw [q.1]; exact h.2.2⟩
--stepalt have q := v1 s _ _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2
--stepalt have q := v2 s _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2
--stepalt have q := v3 s _ _ hv0; first | exact q.1 | exact q.2.1 | exact q.2.2

--nohint ndi
--nohint nds
--nohint nda
--nohint mm
--nohint mv
--nohint uv
--nohint re
--nohint ce
--nohint v1
--nohint v2
--nohint v3
theorem tw (m : Nat) (l : List EevdfEntity) (h : ∀ e ∈ l, m ≤ e.vruntime) : m * totalWeight l ≤ weightedVruntime l := by
  induction l with
  | nil => simp [totalWeight]
  | cons a t ih => have q := ih (fun e he => h e (by simp [he])); have r := Nat.mul_le_mul_left a.weight (h a (by simp)); simp only [totalWeight, weightedVruntime, Nat.mul_add]; rw [Nat.mul_comm m]; omega
theorem mx (l : List EevdfEntity) (h : l ≠ []) : ∃ e, e ∈ l ∧ ∀ x ∈ l, e.vruntime ≤ x.vruntime := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih => by_cases c : t = []
                   · subst c; exact ⟨a, by simp, by simp⟩
                   · obtain ⟨e, h1, h2⟩ := ih c; by_cases d : a.vruntime ≤ e.vruntime
                     · exact ⟨a, by simp, fun x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact Nat.le_refl _) (fun g => Nat.le_trans d (h2 x g))⟩
                     · exact ⟨e, by simp [h1], fun x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; omega) (h2 x)⟩
theorem ex (l : List EevdfEntity) (h : l ≠ []) : ∃ e, e ∈ l ∧ isEligible l e = true := by
  obtain ⟨e, h1, h2⟩ := mx l h; exact ⟨e, h1, decide_eq_true (tw _ _ h2)⟩
theorem pa (rq l : List EevdfEntity) : (pickEevdfAux rq l = none → ∀ x ∈ l, isEligible rq x ≠ true) ∧ ∀ e, pickEevdfAux rq l = some e → e ∈ l ∧ isEligible rq e = true ∧ ∀ x ∈ l, isEligible rq x = true → e.vdeadline ≤ x.vdeadline := by
  induction l with
  | nil => simp [pickEevdfAux]
  | cons a t ih => cases c : pickEevdfAux rq t with
    | none => have q := ih.1 c; by_cases d : isEligible rq a = true
              · simp only [pickEevdfAux, c, d, if_true]; refine ⟨by simp, fun e he => ?_⟩; cases he
                exact ⟨by simp, d, fun x hx hy => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact Nat.le_refl _) (fun g => absurd hy (q x g))⟩
              · simp only [pickEevdfAux, c, d, if_false]; exact ⟨fun _ x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact d) (q x), by simp⟩
    | some b => obtain ⟨q1, q2, q3⟩ := ih.2 b c; simp only [pickEevdfAux, c]; split
                · rename_i d; simp at d; refine ⟨by simp, fun e he => ?_⟩; cases he
                  exact ⟨by simp, d.1, fun x hx hy => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact Nat.le_refl _) (fun g => Nat.le_trans d.2 (q3 x g hy))⟩
                · rename_i d; simp at d; refine ⟨by simp, fun e he => ?_⟩; cases he
                  exact ⟨by simp [q1], q2, fun x hx hy => (List.mem_cons.1 hx).elim (fun g => by rw [g] at hy ⊢; exact Nat.le_of_lt (d hy)) (fun g => q3 x g hy)⟩
theorem cw (k d : Nat) (l : List EevdfEntity) (hd : 0 < d) (hw : ∀ e ∈ l, 0 < e.weight) (h : ∃ e ∈ l, e.tid = k) : weightedVruntime l < weightedVruntime (chargeEntity k d l) := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [chargeEntity]; split
                   · simp only [weightedVruntime, Nat.mul_add]; have := Nat.mul_pos (hw a (by simp)) hd; omega
                   · rename_i c; simp at c; simp only [weightedVruntime]
                     have := ih (fun e he => hw e (by simp [he])) (by obtain ⟨e, h1, h2⟩ := h; exact ⟨e, (List.mem_cons.1 h1).resolve_left (fun g => c (g ▸ h2)), h2⟩); omega
theorem ps (l : List EevdfEntity) (h : l ≠ []) : ∃ e, pickEevdf l = some e ∧ e ∈ l := by
  cases c : pickEevdf l with
  | some e => exact ⟨e, rfl, ((pa l l).2 e c).1⟩
  | none => obtain ⟨x, h1, h2⟩ := ex l h; exact absurd h2 ((pa l l).1 c x h1)
theorem gw (s : EevdfState) (h : ValidEevdf s) : ∀ e ∈ s.rq, 0 < e.weight := by
  intro e he; unfold ValidEevdf at h; first | exact (h.2.1 e he).1 | exact (h.1 e he).1 | exact (h.2.2.1 e he).1 | grind
--nohint tw
--nohint mx
--nohint ex
--nohint pa
--nohint cw
--nohint ps
--nohint gw
--genstep
theorem step_ok (s : EevdfState) (op : EevdfOp) (h : ValidEevdf s) : ValidEevdf (stepEevdf s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ _ hv0 (by assumption)) | (exact v2 s _ _ hv0 (by assumption)) | (exact v3 s _ _ hv0) | (simp only [ValidEevdf] at h ⊢; (repeat' apply And.intro) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind | trace_state)
--endgenstep


theorem run_ok (ops : List EevdfOp) : ∀ s, ValidEevdf s → ValidEevdf (runEevdf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEevdf (initEevdf ) := by
  first | (simp [ValidEevdf, initEevdf, NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id]; done) | grind [ValidEevdf, initEevdf, NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id] | (simp [ValidEevdf, initEevdf, NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id]; omega)
theorem reach_ok  (ops : List EevdfOp) : ValidEevdf (runEevdf (initEevdf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEevdf (initEevdf ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEevdf, initEevdf, NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id]; done) | grind [ValidEevdf, initEevdf, NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id] | (simp [ValidEevdf, initEevdf, NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id]; omega))
  · rename_i s h h1
    exact ex _ h1
  · rename_i r e h
    exact ((pa r r).2 e h).1
  · rename_i r e h
    exact ((pa r r).2 e h).2.1
  · rename_i r e h x h1 h2
    exact ((pa r r).2 e h).2.2 x h1 h2
  · rename_i s d h h1 h2
    obtain ⟨e, e1, e2⟩ := ps _ h1
    have z : ¬ (d == 0) = true := by simp; omega
    simp only [stepEevdf, if_neg z, e1]
  · rename_i s d h h1 h2
    obtain ⟨e, e1, e2⟩ := ps _ h1
    have z : ¬ (d == 0) = true := by simp; omega
    simp only [stepEevdf, if_neg z, e1]; exact cw _ _ _ h2 (gw s h) ⟨e, e2, rfl⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, totalWeight, weightedVruntime, isEligible, pickEevdfAux, pickEevdf, minVrtList, updateMinVrt, removeEntity, chargeEntity, memNat_iff, memNat_f, memNat_app, totalWeight_append, weightedVruntime_append, NoDupNat_append, chargeEntity_len_le, chargeEntity_len_eq, totalWeight_chargeEntity_eq, totalWeight_chargeEntity_le, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_chargeEntity_id]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
