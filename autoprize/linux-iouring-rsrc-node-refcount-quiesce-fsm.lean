/-
  AutoPrize (autoprize.org), problem linux-iouring-rsrc-node-refcount-quiesce-fsm
  Accepted 2026-12-31, proof id 60174, first solver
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
def DS (l : List (Nat × Nat)) : Prop := (l.map Prod.fst).Pairwise (fun a b => b < a)
theorem sd (l : List (Nat × Nat)) : strictDescIds l ↔ DS l := by
  unfold DS; induction l with
  | nil => simp [strictDescIds]
  | cons a t ih =>
    cases t with
    | nil => simp [strictDescIds]
    | cons b r =>
      obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; simp only [strictDescIds]; rw [ih]; show _ ∧ List.Pairwise _ (b1 :: r.map Prod.fst) ↔ List.Pairwise _ (a1 :: b1 :: r.map Prod.fst); rw [List.pairwise_cons (l := b1 :: _)]; constructor
      · intro ⟨h1, h2⟩; refine ⟨fun x hx => ?_, h2⟩; rcases List.mem_cons.1 hx with g | g
        · rw [g]; exact h1
        · exact Nat.lt_trans ((List.pairwise_cons.1 h2).1 x g) h1
      · intro ⟨h1, h2⟩; exact ⟨h1 b1 (by simp), h2⟩
theorem rd (n : Nat) (l : List (Nat × Nat)) (hp : ∀ p ∈ l, 0 < p.2) : ((releaseDraining n l).1.map Prod.fst).Sublist (l.map Prod.fst) ∧ (∀ p ∈ (releaseDraining n l).1, 0 < p.2) ∧ ((releaseDraining n l).2.1 = true → sumRefs l = sumRefs (releaseDraining n l).1 + 1) ∧ ((releaseDraining n l).2.2 = true → l.length = (releaseDraining n l).1.length + 1) ∧ (¬ (releaseDraining n l).2.2 = true → l.length = (releaseDraining n l).1.length) := by
  induction l with
  | nil => exact ⟨List.Sublist.refl _, hp, fun h => (by cases h), fun h => (by cases h), fun _ => rfl⟩
  | cons a t ih =>
    obtain ⟨i, r⟩ := a; have h := List.forall_mem_cons.1 hp; have hr : 0 < r := h.1; simp only [releaseDraining]; split
    · split
      · refine ⟨List.sublist_cons_self _ _, h.2, fun _ => ?_, fun _ => rfl, fun q => absurd rfl q⟩; simp only [sumRefs]; omega
      · refine ⟨List.Sublist.refl _, List.forall_mem_cons.2 ⟨by dsimp only; omega, h.2⟩, fun _ => ?_, fun q => (by cases q), fun _ => rfl⟩; simp only [sumRefs]; omega
    · have z := ih h.2; refine ⟨z.1.cons_cons _, List.forall_mem_cons.2 ⟨h.1, z.2.1⟩, fun q => ?_, fun q => ?_, fun q => ?_⟩
      · have := z.2.2.1 q; simp only [sumRefs]; omega
      · have := z.2.2.2.1 q; simp only [List.length_cons]; omega
      · have := z.2.2.2.2 q; simp only [List.length_cons]; omega
theorem rt (s : RsrcState) (h : ValidRsrc s) (n : Nat) : ((releaseDraining n s.draining).1.map Prod.fst).Sublist (s.draining.map Prod.fst) ∧ (∀ p ∈ (releaseDraining n s.draining).1, 0 < p.2) ∧ ((releaseDraining n s.draining).2.1 = true → sumRefs s.draining = sumRefs (releaseDraining n s.draining).1 + 1) ∧ ((releaseDraining n s.draining).2.2 = true → s.draining.length = (releaseDraining n s.draining).1.length + 1) ∧ (¬ (releaseDraining n s.draining).2.2 = true → s.draining.length = (releaseDraining n s.draining).1.length) := rd n s.draining (fun p hp => (h.2.2.2.1 p hp).1)
theorem rm (s : RsrcState) (h : ValidRsrc s) (n : Nat) (p : Nat × Nat) (hp : p ∈ (releaseDraining n s.draining).1) : ∃ q ∈ s.draining, q.1 = p.1 := List.mem_map.1 ((rt s h n).1.subset (List.mem_map.2 ⟨p, hp, rfl⟩))
theorem cs (s : RsrcState) (h : ValidRsrc s) (r : s.tableRegistered = true) : strictDescIds ((s.activeNodeId, s.activeInflight) :: s.draining) := by
  rw [sd]; refine List.pairwise_cons.2 ⟨fun x hx => ?_, (sd _).1 h.2.2.1⟩; obtain ⟨q, q1, q2⟩ := List.mem_map.1 hx; rw [← q2]; exact (h.2.2.2.2.1 r).2 q q1
--nohint DS
--nohint sd
--nohint rd
--nohint rt
--nohint rm
--nohint cs

set_option maxHeartbeats 0 in
theorem step_ok (s : RsrcState) (op : RsrcOp) (h : ValidRsrc s) : ValidRsrc (stepRsrc s op) := by
  have hv0 := h
  simp only [ValidRsrc] at h
  cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRsrc]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [strictDescIds]
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [sumRefs]
  · omega
  · omega
  · rename_i c _; simp only [Bool.and_eq_true] at c; exact cs s h c.1
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [sumRefs]
  · omega
  · omega
  · grind [strictDescIds]
  · grind []
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · exact cs s h (by assumption)
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [sumRefs]
  · omega
  · omega
  · grind [strictDescIds]
  · grind []
  · grind []
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · grind [strictDescIds]
  · grind []
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind [strictDescIds]
  · grind []
  · grind []
  · grind []
  · omega
  · grind [sumRefs]
  · omega
  · omega
  · exact (sd _).2 (((sd _).1 h.2.2.1).sublist (rt s h _).1)
  · intro p hp; obtain ⟨q, q1, q2⟩ := rm s h _ p hp; exact ⟨(rt s h _).2.1 p hp, q2 ▸ (h.2.2.2.1 q q1).2⟩
  · intro r; refine ⟨(h.2.2.2.2.1 r).1, fun p hp => ?_⟩; obtain ⟨q, q1, q2⟩ := rm s h _ p hp; exact q2 ▸ (h.2.2.2.2.1 r).2 q q1
  · grind [releaseDraining]
  · rename_i a b; have q := (rt s h _).2.2.2.1 b; have z := h.2.2.2.2.2.2.1; omega
  · rename_i a b; have q := (rt s h _).2.2.1 a; have z := h.2.2.2.2.2.2.2; omega
  · omega
  · omega
  · exact (sd _).2 (((sd _).1 h.2.2.1).sublist (rt s h _).1)
  · intro p hp; obtain ⟨q, q1, q2⟩ := rm s h _ p hp; exact ⟨(rt s h _).2.1 p hp, q2 ▸ (h.2.2.2.1 q q1).2⟩
  · intro r; refine ⟨(h.2.2.2.2.1 r).1, fun p hp => ?_⟩; obtain ⟨q, q1, q2⟩ := rm s h _ p hp; exact q2 ▸ (h.2.2.2.2.1 r).2 q q1
  · grind [releaseDraining]
  · rename_i a b; have q := (rt s h _).2.2.2.2 b; have z := h.2.2.2.2.2.2.1; omega
  · rename_i a b; have q := (rt s h _).2.2.1 a; have z := h.2.2.2.2.2.2.2; omega
theorem run_ok (ops : List RsrcOp) : ∀ s, ValidRsrc s → ValidRsrc (runRsrc s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (slots : Nat) : ValidRsrc (initRsrc slots) := by
  first | (simp [ValidRsrc, initRsrc, sumRefs, strictDescIds, releaseDraining]; done) | grind [ValidRsrc, initRsrc, sumRefs, strictDescIds, releaseDraining] | (simp [ValidRsrc, initRsrc, sumRefs, strictDescIds, releaseDraining]; omega)
theorem reach_ok (slots : Nat) (ops : List RsrcOp) : ValidRsrc (runRsrc (initRsrc slots) ops) := run_ok ops _ (init_ok slots)
grind_pattern reach_ok => runRsrc (initRsrc slots) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRsrc, initRsrc, sumRefs, strictDescIds, releaseDraining]; done) | grind [ValidRsrc, initRsrc, sumRefs, strictDescIds, releaseDraining] | (simp [ValidRsrc, initRsrc, sumRefs, strictDescIds, releaseDraining]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumRefs, strictDescIds, releaseDraining])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [sumRefs, strictDescIds, releaseDraining]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumRefs, strictDescIds, releaseDraining])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [sumRefs, strictDescIds, releaseDraining]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumRefs, strictDescIds, releaseDraining])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [sumRefs, strictDescIds, releaseDraining]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumRefs, strictDescIds, releaseDraining])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [sumRefs, strictDescIds, releaseDraining]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumRefs, strictDescIds, releaseDraining])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [sumRefs, strictDescIds, releaseDraining]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumRefs, strictDescIds, releaseDraining])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [sumRefs, strictDescIds, releaseDraining]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumRefs, strictDescIds, releaseDraining])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [sumRefs, strictDescIds, releaseDraining]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumRefs, strictDescIds, releaseDraining])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRsrc]) <;> (repeat' split) <;> first | rfl | grind [sumRefs, strictDescIds, releaseDraining]))
  · (simp_all [sumRefs, strictDescIds, releaseDraining, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace]; done)
  · (simp_all [sumRefs, strictDescIds, releaseDraining, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace]; done)
  · (simp_all [sumRefs, strictDescIds, releaseDraining, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace]; done)
  · (simp_all [sumRefs, strictDescIds, releaseDraining, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace]; done)
  · (simp_all [sumRefs, strictDescIds, releaseDraining, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace]; done)
  · (simp_all [sumRefs, strictDescIds, releaseDraining, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace]; done)
  · (simp_all [sumRefs, strictDescIds, releaseDraining, initRsrc, stepRsrc, runRsrc, ValidRsrc, rsrcWitnessTrace]; done)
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
