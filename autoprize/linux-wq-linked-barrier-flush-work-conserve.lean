/-
  AutoPrize (autoprize.org), problem linux-wq-linked-barrier-flush-work-conserve
  Accepted 2026-12-31, proof id 60267, first solver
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
theorem ha (w i : Nat) (l : List WqEntry) : hasPendingWork w (l ++ [.work i]) = (hasPendingWork w l || (i == w)) := by
  induction l with
  | nil => simp [hasPendingWork]
  | cons a t ih => cases a <;> simp [hasPendingWork, ih, Bool.or_assoc]
theorem na (i : Nat) (l : List WqEntry) (h : NoDupPendingWorks l) (g : hasPendingWork i l = false) : NoDupPendingWorks (l ++ [.work i]) := by
  induction l with
  | nil => exact ⟨rfl, trivial⟩
  | cons a t ih =>
    cases a with
    | work j =>
      simp only [hasPendingWork, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at g
      refine ⟨?_, ih h.2 g.2⟩; show hasPendingWork j (t ++ [.work i]) = false; rw [ha, h.1]; simpa using fun e => g.1 (Eq.symm e)
    | barrier b u => exact ih h g
theorem la (i : Nat) (l : List WqEntry) : ∀ c, LinkedBarriersValid c l → LinkedBarriersValid c (l ++ [.work i]) := by
  induction l with
  | nil => exact fun c _ => trivial
  | cons a t ih => intro c h; cases a with
    | work j => exact ih _ h
    | barrier b u => exact ⟨h.1, ih _ h.2⟩
theorem ca (i : Nat) (l : List WqEntry) : countWorks (l ++ [.work i]) = countWorks l + 1 ∧ countBarriers (l ++ [.work i]) = countBarriers l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => obtain ⟨x, y⟩ := ih; cases a with
    | work j => exact ⟨by show 1 + countWorks (t ++ [.work i]) = 1 + countWorks t + 1; omega, y⟩
    | barrier b u => exact ⟨x, by show 1 + countBarriers (t ++ [.work i]) = 1 + countBarriers t; omega⟩
theorem iw (w b i : Nat) (es : List WqEntry) : (insertAfterWork w b (.work i :: es)).1 = if i == w then .work i :: .barrier b w :: es else .work i :: (insertAfterWork w b es).1 := by
  simp only [insertAfterWork]; split <;> rfl
theorem ib (w b x t : Nat) (es : List WqEntry) : (insertAfterWork w b (.barrier x t :: es)).1 = .barrier x t :: (insertAfterWork w b es).1 := rfl
theorem hi (w b x : Nat) (l : List WqEntry) : hasPendingWork x (insertAfterWork w b l).1 = hasPendingWork x l := by
  induction l with
  | nil => rfl
  | cons a t ih => cases a with
    | work j => rw [iw]; split
                · rfl
                · simp only [hasPendingWork, ih]
    | barrier c u => rw [ib]; exact ih
theorem ni (w b : Nat) (l : List WqEntry) (h : NoDupPendingWorks l) : NoDupPendingWorks (insertAfterWork w b l).1 := by
  induction l with
  | nil => trivial
  | cons a t ih => cases a with
    | work j => rw [iw]; split
                · exact h
                · exact ⟨(hi w b j t).trans h.1, ih h.2⟩
    | barrier c u => rw [ib]; exact ih h
theorem li (w b : Nat) (l : List WqEntry) : ∀ c, LinkedBarriersValid c l → LinkedBarriersValid c (insertAfterWork w b l).1 := by
  induction l with
  | nil => exact fun c _ => trivial
  | cons a t ih => intro c h; cases a with
    | work j => rw [iw]; split
                · rename_i e; have e : j = w := by simpa using e
                  rw [← e]; exact ⟨rfl, h⟩
                · exact ih _ h
    | barrier d u => rw [ib]; exact ⟨h.1, ih _ h.2⟩
theorem ci (w b : Nat) (l : List WqEntry) : countWorks (insertAfterWork w b l).1 = countWorks l ∧ (hasPendingWork w l = true → countBarriers (insertAfterWork w b l).1 = countBarriers l + 1) := by
  induction l with
  | nil => exact ⟨rfl, fun h => (by cases h)⟩
  | cons a t ih => cases a with
    | work j => rw [iw]; split
                · refine ⟨rfl, fun _ => ?_⟩; simp only [countBarriers]; omega
                · rename_i e; refine ⟨?_, fun h => ?_⟩
                  · simp only [countWorks, ih.1]
                  · simp only [hasPendingWork, Bool.or_eq_true] at h; simp only [countBarriers]; exact ih.2 (h.resolve_left e)
    | barrier d u => rw [ib]; refine ⟨ih.1, fun h => ?_⟩; simp only [countBarriers]; have := ih.2 h; omega
theorem tb (w b t : Nat) (es : List WqEntry) : takeLinkedBarriers w (.barrier b t :: es) = if t == w then ((b, t) :: (takeLinkedBarriers w es).1, (takeLinkedBarriers w es).2) else ([], .barrier b t :: es) := rfl
theorem tk (w : Nat) (l : List WqEntry) (h : LinkedBarriersValid (some w) l) : LinkedBarriersValid none (takeLinkedBarriers w l).2 ∧ (∀ p ∈ (takeLinkedBarriers w l).1, p.2 = w) ∧ countBarriers l = (takeLinkedBarriers w l).1.length + countBarriers (takeLinkedBarriers w l).2 ∧ countWorks l = countWorks (takeLinkedBarriers w l).2 ∧ (NoDupPendingWorks l → NoDupPendingWorks (takeLinkedBarriers w l).2) := by
  induction l with
  | nil => exact ⟨trivial, fun p m => (by cases m), rfl, rfl, id⟩
  | cons a t ih => cases a with
    | work j => exact ⟨h, fun p m => (by cases m), (Nat.zero_add _).symm, rfl, id⟩
    | barrier b u =>
      have e : u = w := (Option.some.inj h.1).symm
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih h.2; rw [tb, if_pos (by simpa using e)]
      refine ⟨a1, List.forall_mem_cons.2 ⟨e, a2⟩, ?_, a4, a5⟩; simp only [countBarriers, List.length_cons]; omega
theorem rn (s : WqState) (h : ValidWq s) (e : s.running = none) : s.runningBarriers = [] :=
  List.eq_nil_iff_forall_not_mem.2 (fun p m => by have q := h.2.2.1 p m; rw [e] at q; cases q)
theorem pl (s : WqState) (h : ValidWq s) (i : Nat) (r : List WqEntry) (e : s.pending = .work i :: r) : LinkedBarriersValid (some i) r := by have q := h.2.1; rw [e] at q; exact q
--nohint ha
--nohint na
--nohint la
--nohint ca
--nohint iw
--nohint ib
--nohint hi
--nohint ni
--nohint li
--nohint ci
--nohint tb
--nohint tk
--nohint rn
--nohint pl

set_option maxHeartbeats 0 in
theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  have hv0 := h
  simp only [ValidWq] at h
  cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWq]); (repeat' apply And.intro)))
  · rename_i c; exact na _ _ h.1 (Bool.eq_false_iff.2 c)
  · exact la _ _ _ h.2.1
  · grind [hasPendingWork]
  · have := h.2.2.2.1; rw [(ca _ _).1]; omega
  · have := h.2.2.2.2; rw [(ca _ _).2]; omega
  · exact ni _ _ _ h.1
  · exact li _ _ _ _ h.2.1
  · grind [hasPendingWork]
  · rw [(ci _ _ _).1]; exact h.2.2.2.1
  · have := h.2.2.2.2; rw [(ci _ _ _).2 (by assumption)]; omega
  · grind [hasPendingWork, NoDupPendingWorks]
  · grind [hasPendingWork, LinkedBarriersValid]
  · grind [hasPendingWork]
  · omega
  · grind [hasPendingWork, countBarriers]
  · rename_i i r e1 e2; have q := h.1; rw [e2] at q; exact (tk _ _ (pl s h i r e2)).2.2.2.2 q.2
  · rename_i i r e1 e2; exact (tk _ _ (pl s h i r e2)).1
  · rename_i i r e1 e2; exact fun p m => congrArg some ((tk _ _ (pl s h i r e2)).2.1 p m).symm
  · rename_i i r e1 e2; have q := h.2.2.2.1; rw [e1, e2] at q; have t := (tk _ _ (pl s h i r e2)).2.2.2.1; simp [countWorks] at q; show countWorks (takeLinkedBarriers i r).2 + 1 + s.workDoneTotal = s.workEnqTotal; omega
  · rename_i i r e1 e2; have q := h.2.2.2.2; rw [e2, rn s h e1] at q; have t := (tk _ _ (pl s h i r e2)).2.2.1; simp only [countBarriers, List.length_nil] at q; show countBarriers (takeLinkedBarriers i r).2 + (takeLinkedBarriers i r).1.length + s.barrierDoneTotal = s.barrierEnqTotal; omega
  · grind [NoDupPendingWorks]
  · grind [LinkedBarriersValid]
  · grind []
  · grind [countWorks]
  · grind [countBarriers]
theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidWq (initWq ) := by
  first | (simp [ValidWq, initWq, hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers]; done) | grind [ValidWq, initWq, hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers] | (simp [ValidWq, initWq, hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers]; omega)
theorem reach_ok  (ops : List WqOp) : ValidWq (runWq (initWq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runWq (initWq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers]; done) | grind [ValidWq, initWq, hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers] | (simp [ValidWq, initWq, hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers]; omega))
  · (simp_all [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers, initWq, stepWq, runWq, ValidWq, wqWitnessTrace]; done)
  · (simp_all [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers, initWq, stepWq, runWq, ValidWq, wqWitnessTrace]; done)
  · (simp_all [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers, initWq, stepWq, runWq, ValidWq, wqWitnessTrace]; done)
  · (simp_all [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers, initWq, stepWq, runWq, ValidWq, wqWitnessTrace]; done)
  · (simp_all [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers, initWq, stepWq, runWq, ValidWq, wqWitnessTrace]; done)
  · (simp_all [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers, initWq, stepWq, runWq, ValidWq, wqWitnessTrace]; done)
  · (simp_all [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers, initWq, stepWq, runWq, ValidWq, wqWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [hasPendingWork, NoDupPendingWorks, LinkedBarriersValid, countWorks, countBarriers, insertAfterWork, takeLinkedBarriers]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
