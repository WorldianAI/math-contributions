/-
  AutoPrize (autoprize.org), problem linux-block-zoned-write-pointer-fsm
  Accepted 2026-12-31, proof id 60242, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllZonesValid_mem (l : List Zone) (e : Zone) (h : AllZonesValid l) (hm : e ∈ l) : ZoneValid e := by
  induction l <;> first | grind [AllZonesValid] | grind (splits := 20) [AllZonesValid, Option.isSome]
theorem countOpen_append (l m : List Zone) : countOpen (l ++ m) = countOpen l + countOpen m := by
  induction l <;> first | grind [countOpen] | grind (splits := 20) [countOpen, Option.isSome]
theorem AllZonesValid_append (l m : List Zone) : AllZonesValid (l ++ m) ↔ AllZonesValid l ∧ AllZonesValid m := by
  induction l <;> first | grind [AllZonesValid] | grind (splits := 20) [AllZonesValid, Option.isSome]
theorem AllZonesValid_cat (l m : List Zone) : AllZonesValid (l ++ m) ↔ AllZonesValid l ∧ AllZonesValid m := by
  induction l <;> first | grind [AllZonesValid] | grind (splits := 20) [AllZonesValid, Option.isSome]
theorem AllZonesValid_gp  (l : List Zone) (x : Zone) (h : AllZonesValid l) (hm : x ∈ l) : (ZoneValid x) := by
  induction l <;> first | grind [AllZonesValid] | grind (splits := 20) [AllZonesValid, Option.isSome]
theorem countOpen_app_add  (l m : List Zone) : countOpen  (l ++ m) = countOpen  l + countOpen  m := by
  induction l <;> first | grind [countOpen] | grind (splits := 20) [countOpen, Option.isSome]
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
theorem countOpen_ml_hh  (l : List Zone) (e : Zone) (h : e ∈ l) : countOpen  [e] ≤ countOpen  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countOpen]; omega
                    · have := ih g; simp only [countOpen] at *; omega
grind_pattern countOpen_ml_hh => countOpen  l, e ∈ l
--auto
def op (z : Zone) : Nat := if isOpenCond z.cond then 1 else 0
theorem se (i : Nat) (n x : Zone) (l : List Zone) (h : getZone i l = some x) : (setZone i n l).length = l.length ∧ countOpen (setZone i n l) + op x = countOpen l + op n ∧ op x ≤ countOpen l ∧ (AllZonesValid l → ZoneValid x ∧ (ZoneValid n → AllZonesValid (setZone i n l))) := by
  induction l generalizing i with
  | nil => cases i <;> cases h
  | cons a t ih =>
    cases i with
    | zero => cases h; refine ⟨rfl, ?_, ?_, fun v => ⟨v.1, fun w => ⟨w, v.2⟩⟩⟩
              · show op n + countOpen t + op x = op x + countOpen t + op n; omega
              · show op x ≤ op x + countOpen t; omega
    | succ i => obtain ⟨a1, a2, a3, a4⟩ := ih i h; refine ⟨congrArg (· + 1) a1, ?_, ?_, fun v => ⟨(a4 v.2).1, fun w => ⟨v.1, (a4 v.2).2 w⟩⟩⟩
                · show op a + countOpen (setZone i n t) + op x = op a + countOpen t + op n; omega
                · show op x ≤ op a + countOpen t; omega
theorem gen (s s' : ZonedState) (h : ValidZoned s) (i : Nat) (n x : Zone) (f : getZone i s.zones = some x) (v : ZoneValid x → ZoneValid n)
    (e : s'.zones = setZone i n s.zones) (e2 : s'.maxOpen = s.maxOpen)
    (c1 : op x ≤ s.openCount → s'.openCount + op x = s.openCount + op n) (c2 : s'.openCount ≤ s.maxOpen) : ValidZoned s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨p1, p2, p3, p4⟩ := se i n x _ f
  have c := c1 (by omega)
  exact ⟨by rw [e2]; exact h1, by rw [e, p1]; exact h2, by rw [e]; exact (p4 h3).2 (v (p4 h3).1), by rw [e]; omega, by rw [e2]; exact c2⟩
theorem cl (s : ZonedState) (z : Zone) (o : op z ≤ s.openCount) : (if isOpenCond z.cond then s.openCount - 1 else s.openCount) + op z = s.openCount := by
  revert o; simp only [op]; split <;> omega
theorem le (s : ZonedState) (z : Zone) (h : s.openCount ≤ s.maxOpen) : (if isOpenCond z.cond then s.openCount - 1 else s.openCount) ≤ s.maxOpen := by split <;> omega
theorem ne (z : Zone) (h : (z.cond == .empty || z.cond == .closed) = true) : op z = 0 ∧ (z.cond = .empty ∨ z.cond = .closed) := by
  obtain ⟨a, b, c⟩ := z; cases c <;> simp_all [op, isOpenCond] <;> rfl
theorem step_ok (s : ZonedState) (o : ZonedOp) (h : ValidZoned s) : ValidZoned (stepZoned s o) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases o with
  | appendWrite i l =>
    simp only [stepZoned]; split
    · rename_i z f; split
      · rename_i y; simp only [Bool.and_eq_true, decide_eq_true_eq] at y; obtain ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩ := y
        split
        · refine gen s _ h0 i { z with wp := z.cap, cond := .full } z f (fun v => ⟨v.1, Nat.le_refl _, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun _ => rfl⟩) rfl rfl (fun o => cl s z o) (le s z h5)
        · rename_i w; have w : z.wp + l ≠ z.cap := by simpa using w
          split
          · rename_i g; refine gen s _ h0 i { z with wp := z.wp + l } z f (fun v => ⟨v.1, y4, fun e => ?_, fun _ => ⟨by show 0 < z.wp + l; omega, by show z.wp + l < z.cap; omega⟩, fun _ => (by show z.wp + l < z.cap; omega), fun e => ?_, fun e => ?_⟩) rfl rfl (fun _ => rfl) h5
            all_goals (have e : z.cond = _ := e; rw [e] at g; cases g)
          · rename_i g; split
            · rename_i k; refine gen s _ h0 i { z with wp := z.wp + l, cond := .impOpen } z f (fun v => ⟨v.1, y4, fun e => (by cases e), fun _ => ⟨by show 0 < z.wp + l; omega, by show z.wp + l < z.cap; omega⟩, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e)⟩) rfl rfl (fun _ => ?_) k
              rw [show op z = 0 from if_neg g]; rfl
            · exact h0
      · exact h0
    · exact h0
  | explicitOpen i =>
    simp only [stepZoned]; split
    · rename_i z f; split
      · rename_i y; rw [Bool.and_eq_true, decide_eq_true_eq] at y; obtain ⟨q, w⟩ := ne z y.1
        refine gen s _ h0 i { z with cond := .expOpen } z f (fun v => ⟨v.1, v.2.1, fun e => (by cases e), fun e => (by cases e), fun _ => ?_, fun e => (by cases e), fun e => (by cases e)⟩) rfl rfl (fun _ => ?_) y.2
        · obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := v; show z.wp < z.cap; rcases w with w | w
          · rw [v3 w]; exact v1
          · exact (v6 w).2
        · rw [q]; rfl
      · exact h0
    · exact h0
  | closeZone i =>
    simp only [stepZoned]; split
    · rename_i z f; split
      · rename_i y; have q : op z = 1 := if_pos y
        refine gen s _ h0 i { z with cond := if z.wp == 0 then .empty else .closed } z f (fun v => ?_) rfl rfl (fun o => ?_) (by show s.openCount - 1 ≤ _; omega)
        · obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := v; by_cases w : z.wp = 0
          · rw [if_pos (by simpa using w)]; exact ⟨v1, v2, fun _ => w, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e)⟩
          · rw [if_neg (by simpa using w)]; refine ⟨v1, v2, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun _ => ⟨Nat.pos_of_ne_zero w, ?_⟩, fun e => (by cases e)⟩
            show z.wp < z.cap; cases c : z.cond <;> rw [c] at y
            all_goals first | (cases y; done) | exact (v4 c).2 | exact v5 c
        · have k : op { z with cond := if z.wp == 0 then .empty else .closed } = 0 := by simp only [op]; split <;> rfl
          rw [k]; show s.openCount - 1 + op z = _; omega
      · exact h0
    · exact h0
  | finishZone i =>
    simp only [stepZoned]; split
    · rename_i z f; split
      · refine gen s _ h0 i { z with wp := z.cap, cond := .full } z f (fun v => ⟨v.1, Nat.le_refl _, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun _ => rfl⟩) rfl rfl (fun o => cl s z o) (le s z h5)
      · exact h0
    · exact h0
  | resetZone i =>
    simp only [stepZoned]; split
    · rename_i z f; split
      · refine gen s _ h0 i { z with wp := 0, cond := .empty } z f (fun v => ⟨v.1, Nat.zero_le _, fun _ => rfl, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e)⟩) rfl rfl (fun o => cl s z o) (le s z h5)
      · exact h0
    · exact h0
  | markOffline i =>
    simp only [stepZoned]; split
    · rename_i z f; split
      · refine gen s _ h0 i { z with cond := .offline } z f (fun v => ⟨v.1, v.2.1, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e)⟩) rfl rfl (fun o => cl s z o) (le s z h5)
      · exact h0
    · exact h0
theorem re (n c : Nat) (h : 0 < c) : AllZonesValid (List.replicate n { cap := c, wp := 0, cond := .empty }) ∧ countOpen (List.replicate n { cap := c, wp := 0, cond := .empty }) = 0 := by
  induction n with
  | zero => exact ⟨trivial, rfl⟩
  | succ n ih => exact ⟨⟨⟨h, Nat.zero_le _, fun _ => rfl, fun e => (by cases e), fun e => (by cases e), fun e => (by cases e), fun e => (by cases e)⟩, ih.1⟩, by show 0 + countOpen _ = 0; rw [ih.2]⟩
theorem ini (a b c : Nat) : ValidZoned (initZoned a b c) := by
  have r := re (max 1 a) (max 1 b) (by omega)
  exact ⟨by show 0 < max 1 c; omega, by show 0 < (List.replicate (max 1 a) _).length; rw [List.length_replicate]; omega, r.1, r.2.symm, Nat.zero_le _⟩
theorem s1 (i : Nat) (n : Zone) (l : List Zone) : (setZone i n l).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a t ih => cases i with
    | zero => rfl
    | succ i => exact congrArg (· + 1) (ih i)
theorem s2 (s : ZonedState) (o : ZonedOp) : (stepZoned s o).zones.length = s.zones.length := by
  cases o <;> simp only [stepZoned] <;> repeat' split
  all_goals first | rfl | exact s1 _ _ _
theorem s3 (s : ZonedState) (l : List ZonedOp) : (runZoned s l).zones.length = s.zones.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih => exact (ih _).trans (s2 s a)
--nohint op
--nohint se
--nohint gen
--nohint cl
--nohint le
--nohint ne
--nohint re
--nohint ini
--nohint s1
--nohint s2
--nohint s3



theorem run_ok (ops : List ZonedOp) : ∀ s, ValidZoned s → ValidZoned (runZoned s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b c ops; exact run_ok ops _ (ini a b c)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]))
  · exact s3 _ _
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]))
  · grind [ValidZoned, stepZoned, isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]
  · grind [ValidZoned, stepZoned, isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]
  · grind [ValidZoned, stepZoned, isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]
  · grind [ValidZoned, stepZoned, isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]
  · grind [ValidZoned, stepZoned, isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]
  · grind [ValidZoned, stepZoned, isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]
  · grind [ValidZoned, stepZoned, isOpenCond, getZone, setZone, countOpen, ZoneValid, AllZonesValid, AllZonesValid_mem, countOpen_append, AllZonesValid_append, AllZonesValid_cat, AllZonesValid_gp, countOpen_app_add]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
