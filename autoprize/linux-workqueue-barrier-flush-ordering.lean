/-
  AutoPrize (autoprize.org), problem linux-workqueue-barrier-flush-ordering
  Accepted 2026-12-31, proof id 59945, first solver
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
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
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
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--w147
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem mn (x : Nat) (l : List Nat) : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons a t ih => simp only [memNat]; split <;> simp_all
theorem rn (x : Nat) (l : List Nat) : ∀ r, removeNat x l = some r → l.Perm (x :: r) := by
  induction l with
  | nil => simp [removeNat]
  | cons a t ih => intro r e; simp only [removeNat] at e; split at e
                   · rename_i c; simp at c; cases e; rw [c]
                   · cases g : removeNat x t with
                     | none => rw [g] at e; cases e
                     | some z => rw [g] at e; cases e; exact ((ih z g).cons a).trans (List.Perm.swap _ _ _)
theorem pwa (l m : List WqEntry) : pendingWorkIds (l ++ m) = pendingWorkIds l ++ pendingWorkIds m ∧ pendingBarrierIds (l ++ m) = pendingBarrierIds l ++ pendingBarrierIds m := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => cases a <;> simp [pendingWorkIds, pendingBarrierIds, ih]
theorem ia (t b : Nat) (l : List WqEntry) (h : t ∈ pendingWorkIds l) : pendingWorkIds (insertAfterWork t b l) = pendingWorkIds l ∧ (pendingBarrierIds (insertAfterWork t b l)).Perm (b :: pendingBarrierIds l) ∧ ∀ e ∈ insertAfterWork t b l, e ∈ l ∨ e = .barrier b t := by
  induction l with
  | nil => simp [pendingWorkIds] at h
  | cons a r ih => cases a with
                   | work w => simp only [insertAfterWork]; split
                               · exact ⟨rfl, List.Perm.refl _, fun e he => by simp at he ⊢; rcases he with g | g | g <;> simp [g]⟩
                               · rename_i c; simp at c; obtain ⟨p, q, u⟩ := ih ((List.mem_cons.1 h).resolve_left (Ne.symm c)); refine ⟨by simp only [pendingWorkIds, p], q, fun e he => ?_⟩
                                 rcases List.mem_cons.1 he with g | g
                                 · simp [g]
                                 · rcases u e g with v | v <;> simp [v]
                   | barrier x y => obtain ⟨p, q, u⟩ := ih h; refine ⟨p, (q.cons x).trans (List.Perm.swap _ _ _), fun e he => ?_⟩
                                    rcases List.mem_cons.1 he with g | g
                                    · simp [g]
                                    · rcases u e g with v | v <;> simp [v]
theorem ps (R : List Nat) (l : List WqEntry) : ∀ w r, popStartable R l = some (w, r) → w ∉ R ∧ (pendingWorkIds l).Perm (w :: pendingWorkIds r) ∧ pendingBarrierIds r = pendingBarrierIds l ∧ ∀ e ∈ r, e ∈ l := by
  induction l with
  | nil => simp [popStartable]
  | cons a t ih => intro w r e; cases a with
                   | work v => simp only [popStartable] at e; split at e
                               · rename_i c; cases e; simp only [Bool.not_eq_true', ← Bool.not_eq_true, mn] at c; exact ⟨c, List.Perm.refl _, rfl, fun e he => by simp [he]⟩
                               · cases g : popStartable R t with
                                 | none => rw [g] at e; cases e
                                 | some z => rw [g] at e; cases e; obtain ⟨p, q, u, x⟩ := ih _ _ g; exact ⟨p, (q.cons v).trans (List.Perm.swap _ _ _), u, fun e he => by rcases List.mem_cons.1 he with j | j <;> simp [j, x e]⟩
                   | barrier x y => simp only [popStartable] at e; cases g : popStartable R t with
                                    | none => rw [g] at e; cases e
                                    | some z => rw [g] at e; cases e; obtain ⟨p, q, u, x⟩ := ih _ _ g; exact ⟨p, q, by simp only [pendingBarrierIds, u], fun e he => by rcases List.mem_cons.1 he with j | j <;> simp [j, x e]⟩
theorem eb (w : Nat) (l : List WqEntry) : pendingWorkIds (extractBarriersFor w l).2 = pendingWorkIds l ∧ (∀ a, (pendingBarrierIds l).count a = ((extractBarriersFor w l).1.map Prod.fst).count a + (pendingBarrierIds (extractBarriersFor w l).2).count a) ∧ (pendingBarrierIds l).length = (extractBarriersFor w l).1.length + (pendingBarrierIds (extractBarriersFor w l).2).length ∧ (∀ x ∈ (extractBarriersFor w l).1, x.2 = w) ∧ ∀ b t, WqEntry.barrier b t ∈ (extractBarriersFor w l).2 → WqEntry.barrier b t ∈ l ∧ t ≠ w := by
  induction l with
  | nil => simp [extractBarriersFor, pendingWorkIds, pendingBarrierIds]
  | cons a r ih => obtain ⟨p, q, u, v, x⟩ := ih; cases a with
                   | work y => simp only [extractBarriersFor]; exact ⟨by simp only [pendingWorkIds, p], q, u, v, fun b t h => by simp at h; have := x b t h; simp [this]⟩
                   | barrier y z => simp only [extractBarriersFor]; split
                                    · rename_i c; simp at c; refine ⟨p, fun a => ?_, by simp only [pendingBarrierIds, List.length_cons]; omega, fun e he => ?_, fun b t h => by have := x b t h; simp [this]⟩
                                      · have := q a; simp only [pendingBarrierIds, List.map_cons, List.count_cons]; omega
                                      · rcases List.mem_cons.1 he with g | g
                                        · rw [g]; exact c
                                        · exact v e g
                                    · rename_i c; simp at c; refine ⟨p, fun a => ?_, by simp only [pendingBarrierIds, List.length_cons]; omega, v, fun b t h => ?_⟩
                                      · have := q a; simp only [pendingBarrierIds, List.count_cons]; omega
                                      · rcases List.mem_cons.1 h with g | g
                                        · cases g; exact ⟨by simp, c⟩
                                        · have := x b t g; simp [this]
theorem rb (w : Nat) (l : List (Nat × Nat)) : (∀ a, (l.map Prod.fst).count a = (releaseWaitBarriers w l).1.count a + ((releaseWaitBarriers w l).2.map Prod.fst).count a) ∧ l.length = (releaseWaitBarriers w l).1.length + (releaseWaitBarriers w l).2.length ∧ ∀ x ∈ (releaseWaitBarriers w l).2, x ∈ l ∧ x.2 ≠ w := by
  induction l with
  | nil => simp [releaseWaitBarriers]
  | cons a r ih => obtain ⟨p, q, u⟩ := ih; obtain ⟨b, t⟩ := a; simp only [releaseWaitBarriers]; split
                   · refine ⟨fun a => ?_, by simp only [List.length_cons]; omega, fun x hx => by have := u x hx; simp [this]⟩
                     have := p a; simp only [List.map_cons, List.count_cons]; omega
                   · rename_i c; simp at c; refine ⟨fun a => ?_, by simp only [List.length_cons]; omega, fun x hx => ?_⟩
                     · have := p a; simp only [List.map_cons, List.count_cons]; omega
                     · rcases List.mem_cons.1 hx with g | g
                       · rw [g]; exact ⟨by simp, c⟩
                       · have := u x g; simp [this]
theorem pn (l r : List Nat) (h : ∀ a, r.count a = l.count a) (n : NoDupNat l) : NoDupNat r := by
  rw [ndi] at n ⊢; exact (List.perm_iff_count.2 h).nodup_iff.2 n
theorem na (x : Nat) (l : List Nat) (h : x ∉ l) (n : NoDupNat l) : NoDupNat (x :: l) := ⟨h, n⟩
theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h
  cases op with
  | queueWork w => simp only [stepWq]; split
                   · exact hh
                   · rename_i c; rw [mn] at c; have p := pwa s.pending [.work w]; refine ⟨b1, ?_, ?_, b4, fun b t hb => ?_, b6, ?_, b8, ?_⟩
                     · dsimp only; rw [p.1]; exact pn (w :: pendingWorkIds s.pending) _ (fun a => by simp [pendingWorkIds, List.count_append, List.count_cons]) (na _ _ c b2)
                     · simp only [allBarrierIds, p.2]; simpa [pendingBarrierIds, allBarrierIds] using b3
                     · dsimp only at hb ⊢; rw [p.1]; simp at hb; have := b5 b t hb; simp [this]
                     · dsimp only; rw [p.1]; simp [pendingWorkIds]; omega
                     · dsimp only; rw [p.2]; simp [pendingBarrierIds]; omega
  | insertBarrier b t => simp only [stepWq]; split
                         · exact hh
                         · rename_i c; rw [mn] at c; have N := na _ _ c b3; split
                           · rename_i d; rw [mn] at d; obtain ⟨p, q, u⟩ := ia t b _ d; have ql := q.length_eq; refine ⟨b1, by dsimp only; rw [p]; exact b2, pn _ _ (fun a => ?_) N, b4, fun x y hx => ?_, b6, by dsimp only; rw [p]; exact b7, b8, by simp only [List.length_cons] at ql; dsimp only; omega⟩
                             · have := q.count_eq a; simp only [allBarrierIds, List.count_append, List.count_cons] at this ⊢; omega
                             · dsimp only at hx ⊢; rw [p]; rcases u _ hx with g | g
                               · exact b5 x y g
                               · cases g; exact d
                           · split
                             · rename_i d; rw [mn] at d; refine ⟨b1, b2, pn _ _ (fun a => ?_) N, b4, b5, fun x hx => ?_, b7, b8, by simp only [List.length_append, List.length_singleton]; omega⟩
                               · simp only [allBarrierIds, List.map_append, List.count_append, List.count_cons, List.map_cons, List.map_nil, List.count_nil]; omega
                               · rcases List.mem_append.1 hx with g | g
                                 · exact b6 x g
                                 · simp at g; rw [g]; exact d
                             · refine ⟨b1, b2, pn _ _ (fun a => ?_) N, b4, b5, b6, b7, b8, by simp only [List.length_append, List.length_singleton]; omega⟩
                               simp only [allBarrierIds, List.count_append, List.count_cons, List.count_nil]; omega
  | startNext => simp only [stepWq]; split
                 · exact hh
                 · rename_i c; split
                   · exact hh
                   · rename_i w r e; obtain ⟨p, q, u, v⟩ := ps _ _ _ _ e; obtain ⟨p1, p2, p3, p4, p5⟩ := eb w r; have ql := q.length_eq; simp only [List.length_cons] at ql; rw [u] at p2 p3
                     refine ⟨pn _ _ (fun a => ?_) (na _ _ p b1), ?_, pn _ _ (fun a => ?_) b3, by simp only [List.length_append, List.length_singleton]; omega, fun b t hb => ?_, fun x hx => ?_, ?_, by simp only [List.length_append, List.length_singleton]; omega, by simp only [List.length_append]; omega⟩
                     · simp only [List.count_append, List.count_cons, List.count_nil]; omega
                     · dsimp only; rw [p1]; rw [ndi] at b2 ⊢; exact (List.nodup_cons.1 (q.nodup_iff.1 b2)).2
                     · have := p2 a; simp only [allBarrierIds, List.map_append, List.count_append]; omega
                     · dsimp only at hb ⊢; rw [p1]; have g := p5 b t hb; exact (List.mem_cons.1 (q.mem_iff.1 (b5 b t (v _ g.1)))).resolve_left g.2
                     · rcases List.mem_append.1 hx with g | g
                       · exact List.mem_append.2 (Or.inl (b6 x g))
                       · rw [p4 x g]; simp
                     · dsimp only; rw [p1]; simp only [List.length_append, List.length_singleton]; omega
  | finishWork w => simp only [stepWq]; split
                    · exact hh
                    · rename_i r e; have q := rn _ _ _ e; obtain ⟨p1, p2, p3⟩ := rb w s.waitBarriers; have ql := q.length_eq; simp only [List.length_cons] at ql
                      refine ⟨?_, b2, pn _ _ (fun a => ?_) b3, by dsimp only; omega, b5, fun x hx => ?_, by dsimp only; omega, by dsimp only; omega, by simp only [List.length_append]; omega⟩
                      · rw [ndi] at b1 ⊢; exact (List.nodup_cons.1 (q.nodup_iff.1 b1)).2
                      · have := p1 a; simp only [allBarrierIds, List.count_append]; omega
                      · have g := p3 x hx; exact (List.mem_cons.1 (q.mem_iff.1 (b6 x g.1))).resolve_left g.2

--nohint ndi
--nohint mn
--nohint rn
--nohint pwa
--nohint ia
--nohint ps
--nohint eb
--nohint rb
--nohint pn
--nohint na
--nohint step_ok
theorem rme (w b : Nat) (l : List (Nat × Nat)) (h : (b, w) ∈ l) : b ∈ (releaseWaitBarriers w l).1 := by
  induction l with
  | nil => simp at h
  | cons a t ih => obtain ⟨x, y⟩ := a; simp only [releaseWaitBarriers]; rcases List.mem_cons.1 h with g | g
                   · cases g; rw [if_pos (by simp)]; simp
                   · split
                     · exact List.mem_cons_of_mem _ (ih g)
                     · exact ih g
theorem rns (x : Nat) (l : List Nat) (h : x ∈ l) : removeNat x l ≠ none := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [removeNat]; split
                   · simp
                   · rename_i c; simp at c; have := ih ((List.mem_cons.1 h).resolve_left c); cases g : removeNat x t with
                     | none => exact absurd g this
                     | some z => simp
--nohint rme
--nohint rns


theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidWq (initWq cap) := by
  first | (simp [ValidWq, initWq, NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done) | grind [ValidWq, initWq, NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or] | (simp [ValidWq, initWq, NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; omega)
theorem reach_ok (cap : Nat) (ops : List WqOp) : ValidWq (runWq (initWq cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runWq (initWq cap) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done) | grind [ValidWq, initWq, NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or] | (simp [ValidWq, initWq, NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; omega))
  · (simp_all [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · rename_i s b w h h1 h2 h3
    have e2 : ¬ memNat w (pendingWorkIds s.pending) = true := by rw [mn]; exact h2
    have e3 : memNat w s.running = true := (mn _ _).2 h3
    simp only [stepWq, h1, if_neg e2, e3, if_true, Bool.false_eq_true, if_false]; split
    · rename_i e; exact absurd e (rns _ _ h3)
    · exact List.mem_append.2 (Or.inr (rme _ _ _ (by simp)))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, pendingWorkIds, pendingBarrierIds, insertAfterWork, popStartable, extractBarriersFor, releaseWaitBarriers, allBarrierIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
