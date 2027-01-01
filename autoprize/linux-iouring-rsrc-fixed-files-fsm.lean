/-
  AutoPrize (autoprize.org), problem linux-iouring-rsrc-fixed-files-fsm
  Accepted 2026-12-31, proof id 60243, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllSlotsValid_mem (l : List FixedSlot) (e : FixedSlot) (h : AllSlotsValid l) (hm : e ∈ l) : (e.fd = none → e.inflight = 0) := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem countOccupied_append (l m : List FixedSlot) : countOccupied (l ++ m) = countOccupied l + countOccupied m := by
  induction l <;> first | grind [countOccupied] | grind (splits := 20) [countOccupied, Option.isSome]
theorem sumInflight_append (l m : List FixedSlot) : sumInflight (l ++ m) = sumInflight l + sumInflight m := by
  induction l <;> first | grind [sumInflight] | grind (splits := 20) [sumInflight, Option.isSome]
theorem AllSlotsValid_append (l m : List FixedSlot) : AllSlotsValid (l ++ m) ↔ AllSlotsValid l ∧ AllSlotsValid m := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem AllSlotsValid_cat (l m : List FixedSlot) : AllSlotsValid (l ++ m) ↔ AllSlotsValid l ∧ AllSlotsValid m := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem AllSlotsValid_gp  (l : List FixedSlot) (x : FixedSlot) (h : AllSlotsValid l) (hm : x ∈ l) : ((x.fd = none → x.inflight = 0)) := by
  induction l <;> first | grind [AllSlotsValid] | grind (splits := 20) [AllSlotsValid, Option.isSome]
theorem countOccupied_app_add  (l m : List FixedSlot) : countOccupied  (l ++ m) = countOccupied  l + countOccupied  m := by
  induction l <;> first | grind [countOccupied] | grind (splits := 20) [countOccupied, Option.isSome]
theorem sumInflight_app_add  (l m : List FixedSlot) : sumInflight  (l ++ m) = sumInflight  l + sumInflight  m := by
  induction l <;> first | grind [sumInflight] | grind (splits := 20) [sumInflight, Option.isSome]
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
theorem countOccupied_ml_hh  (l : List FixedSlot) (e : FixedSlot) (h : e ∈ l) : countOccupied  [e] ≤ countOccupied  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countOccupied]; omega
                    · have := ih g; simp only [countOccupied] at *; omega
grind_pattern countOccupied_ml_hh => countOccupied  l, e ∈ l
theorem sumInflight_ml_hh  (l : List FixedSlot) (e : FixedSlot) (h : e ∈ l) : sumInflight  [e] ≤ sumInflight  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumInflight]; omega
                    · have := ih g; simp only [sumInflight] at *; omega
grind_pattern sumInflight_ml_hh => sumInflight  l, e ∈ l
--auto
def oc (x : FixedSlot) : Nat := if x.fd.isSome then 1 else 0
theorem se (i : Nat) (n x : FixedSlot) (l : List FixedSlot) (h : getSlot i l = some x) : (setSlot i n l).length = l.length ∧ countOccupied (setSlot i n l) + oc x = countOccupied l + oc n ∧ sumInflight (setSlot i n l) + x.inflight = sumInflight l + n.inflight ∧ (AllSlotsValid l → (x.fd = none → x.inflight = 0) ∧ ((n.fd = none → n.inflight = 0) → AllSlotsValid (setSlot i n l))) := by
  induction l generalizing i with
  | nil => cases i <;> cases h
  | cons a t ih =>
    cases i with
    | zero => cases h; refine ⟨rfl, ?_, ?_, fun v => ⟨v.1, fun w => ⟨w, v.2⟩⟩⟩
              · show oc n + countOccupied t + oc x = oc x + countOccupied t + oc n; omega
              · show n.inflight + sumInflight t + x.inflight = x.inflight + sumInflight t + n.inflight; omega
    | succ i => obtain ⟨a1, a2, a3, a4⟩ := ih i h; refine ⟨congrArg (· + 1) a1, ?_, ?_, fun v => ⟨(a4 v.2).1, fun w => ⟨v.1, (a4 v.2).2 w⟩⟩⟩
                · show oc a + countOccupied (setSlot i n t) + oc x = oc a + countOccupied t + oc n; omega
                · show a.inflight + sumInflight (setSlot i n t) + x.inflight = a.inflight + sumInflight t + n.inflight; omega
theorem re (n : Nat) : AllSlotsValid (List.replicate n { fd := none, inflight := 0 }) ∧ countOccupied (List.replicate n { fd := none, inflight := 0 }) = 0 ∧ sumInflight (List.replicate n { fd := none, inflight := 0 }) = 0 := by
  induction n with
  | zero => exact ⟨trivial, rfl, rfl⟩
  | succ n ih => exact ⟨⟨fun _ => rfl, ih.1⟩, by show 0 + countOccupied _ = 0; rw [ih.2.1], by show 0 + sumInflight _ = 0; rw [ih.2.2]⟩
theorem ol (l : List FixedSlot) : countOccupied l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => simp only [countOccupied, List.length_cons]; split <;> omega
theorem gen (s s' : FixedFilesState) (h : ValidFixedFiles s) (g : s.registered = true) (i : Nat) (n x : FixedSlot) (f : getSlot i s.slots = some x) (v : n.fd = none → n.inflight = 0)
    (e : s'.slots = setSlot i n s.slots) (e1 : s'.registered = s.registered) (e2 : s'.maxSlots = s.maxSlots) (e3 : s'.regCycles = s.regCycles) (e4 : s'.unregCycles = s.unregCycles)
    (a : countOccupied s.slots + oc n = countOccupied s.slots + oc x → True)
    (c1 : s'.activeCount + oc x = s.activeCount + oc n) (c2 : s'.totalInflight + x.inflight = s.totalInflight + n.inflight)
    (c3 : s'.installed = s'.removed + s'.drained + s'.activeCount) (c4 : s'.acquired = s'.released + s'.totalInflight) : ValidFixedFiles s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨p1, p2, p3, p4⟩ := se i n x _ f
  have o := ol (setSlot i n s.slots)
  have q : s'.activeCount = countOccupied s'.slots := by rw [e]; omega
  refine ⟨by rw [e2]; exact h1, fun z => ?_, fun _ => ?_, by rw [e]; exact (p4 h4).2 v, q, by rw [e]; omega, by rw [q, e]; exact o, by rw [e3, e4, e1]; exact h8, c3, c4⟩
  · rw [e1, g] at z; cases z
  · rw [e, p1, e2]; exact h3 g
theorem oi (x : FixedSlot) (h : x.fd.isSome = true) : oc x = 1 := if_pos h
theorem o0 (x : FixedSlot) (h : x.fd = none) : oc x = 0 := by simp [oc, h]
theorem step_ok (s : FixedFilesState) (op : FixedFilesOp) (h : ValidFixedFiles s) : ValidFixedFiles (stepFixedFiles s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases op with
  | registerTable n =>
    simp only [stepFixedFiles]; split
    · rename_i z; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at z; obtain ⟨⟨z, y⟩, w⟩ := z
      obtain ⟨g1, g2, g3⟩ := h2 z; rw [z] at h8; simp at h8
      refine ⟨h1, fun e => (by cases e), fun _ => ⟨by simpa using y, by simpa using w⟩, (re n).1, (re n).2.1.symm, (re n).2.2.symm, Nat.zero_le _, by simp [h8], ?_, ?_⟩
      · show s.installed = s.removed + s.drained + 0; omega
      · show s.acquired = s.released + 0; omega
    · exact h0
  | installSlot i d =>
    simp only [stepFixedFiles]; split
    · rename_i x g f; split
      · rename_i z; have z : x.fd = none := by simpa using z
        have k := ((se i x x _ f).2.2.2 h4).1 z; have k1 := o0 x z
        refine gen s _ h0 g i { fd := some d, inflight := 0 } x f (fun e => (by cases e)) rfl rfl rfl rfl rfl (fun _ => trivial) ?_ ?_ ?_ h10
        · show s.activeCount + 1 + oc x = s.activeCount + 1; omega
        · show s.totalInflight + x.inflight = s.totalInflight + 0; omega
        · show s.installed + 1 = s.removed + s.drained + (s.activeCount + 1); omega
      · exact h0
    · exact h0
  | removeSlot i =>
    simp only [stepFixedFiles]; split
    · rename_i x g f; split
      · rename_i z; simp only [Bool.and_eq_true, beq_iff_eq] at z; have k1 := oi x z.1
        have q := (se i { fd := none, inflight := 0 } x _ f).2.1; have q0 : oc { fd := none, inflight := 0 } = 0 := rfl
        refine gen s _ h0 g i { fd := none, inflight := 0 } x f (fun _ => rfl) rfl rfl rfl rfl rfl (fun _ => trivial) ?_ ?_ ?_ h10
        · show s.activeCount - 1 + oc x = s.activeCount + 0; omega
        · show s.totalInflight + x.inflight = s.totalInflight + 0; omega
        · show s.installed = s.removed + 1 + s.drained + (s.activeCount - 1); omega
      · exact h0
    · exact h0
  | acquireFixed i =>
    simp only [stepFixedFiles]; split
    · rename_i x g f; split
      · rename_i z
        refine gen s _ h0 g i { x with inflight := x.inflight + 1 } x f (fun e => ?_) rfl rfl rfl rfl rfl (fun _ => trivial) rfl ?_ h9 ?_
        · have e : x.fd = none := e; rw [e] at z; cases z
        · show s.totalInflight + 1 + x.inflight = s.totalInflight + (x.inflight + 1); omega
        · show s.acquired + 1 = s.released + (s.totalInflight + 1); omega
      · exact h0
    · exact h0
  | releaseFixed i =>
    simp only [stepFixedFiles]; split
    · rename_i x g f; split
      · rename_i z; have q := (se i { x with inflight := x.inflight - 1 } x _ f).2.2.1; have q : _ = _ + (x.inflight - 1) := q
        refine gen s _ h0 g i { x with inflight := x.inflight - 1 } x f (fun e => ?_) rfl rfl rfl rfl rfl (fun _ => trivial) rfl ?_ h9 ?_
        · have := ((se i x x _ f).2.2.2 h4).1 e; omega
        · show s.totalInflight - 1 + x.inflight = s.totalInflight + (x.inflight - 1); omega
        · show s.acquired = s.released + 1 + (s.totalInflight - 1); omega
      · exact h0
    · exact h0
  | unregisterTable =>
    simp only [stepFixedFiles]; split
    · rename_i z; simp only [Bool.and_eq_true, beq_iff_eq] at z; rw [z.1] at h8; simp at h8
      refine ⟨h1, fun _ => ⟨rfl, rfl, z.2⟩, fun e => (by cases e), trivial, rfl, z.2, Nat.le_refl _, by simp [h8], ?_, h10⟩
      show s.installed = s.removed + (s.drained + s.activeCount) + 0; omega
    · exact h0
--nohint oc
--nohint se
--nohint re
--nohint ol
--nohint gen
--nohint oi
--nohint o0



theorem run_ok (ops : List FixedFilesOp) : ∀ s, ValidFixedFiles s → ValidFixedFiles (runFixedFiles s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidFixedFiles (initFixedFiles cap) := by
  first | (simp [ValidFixedFiles, initFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]; done) | grind [ValidFixedFiles, initFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add] | (simp [ValidFixedFiles, initFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]; omega)
theorem reach_ok (cap : Nat) (ops : List FixedFilesOp) : ValidFixedFiles (runFixedFiles (initFixedFiles cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runFixedFiles (initFixedFiles cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFixedFiles, initFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]; done) | grind [ValidFixedFiles, initFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add] | (simp [ValidFixedFiles, initFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFixedFiles]) <;> (repeat' split) <;> first | rfl | grind [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]))
  · (simp_all [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, initFixedFiles, stepFixedFiles, runFixedFiles, ValidFixedFiles, fixedFilesWitnessTrace, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]; done)
  · (simp_all [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, initFixedFiles, stepFixedFiles, runFixedFiles, ValidFixedFiles, fixedFilesWitnessTrace, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]; done)
  · (simp_all [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, initFixedFiles, stepFixedFiles, runFixedFiles, ValidFixedFiles, fixedFilesWitnessTrace, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]; done)
  · (simp_all [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, initFixedFiles, stepFixedFiles, runFixedFiles, ValidFixedFiles, fixedFilesWitnessTrace, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]; done)
  · (simp_all [getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, initFixedFiles, stepFixedFiles, runFixedFiles, ValidFixedFiles, fixedFilesWitnessTrace, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]; done)
  · grind [ValidFixedFiles, stepFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]
  · grind [ValidFixedFiles, stepFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]
  · grind [ValidFixedFiles, stepFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]
  · grind [ValidFixedFiles, stepFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]
  · grind [ValidFixedFiles, stepFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]
  · grind [ValidFixedFiles, stepFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]
  · grind [ValidFixedFiles, stepFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]
  · grind [ValidFixedFiles, stepFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]
  · grind [ValidFixedFiles, stepFixedFiles, getSlot, setSlot, countOccupied, sumInflight, AllSlotsValid, AllSlotsValid_mem, countOccupied_append, sumInflight_append, AllSlotsValid_append, AllSlotsValid_cat, AllSlotsValid_gp, countOccupied_app_add, sumInflight_app_add]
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
  · decide +kernel
