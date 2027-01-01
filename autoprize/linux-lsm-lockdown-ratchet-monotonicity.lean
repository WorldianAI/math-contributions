/-
  AutoPrize (autoprize.org), problem linux-lsm-lockdown-ratchet-monotonicity
  Accepted 2026-12-31, proof id 61155, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem StrictAscLevels_so (a : LockdownLevel) (l : List LockdownLevel) : StrictAscLevels (a :: l) ↔ (∀ x ∈ l, levelRank a < levelRank x) ∧ StrictAscLevels l := by
  induction l generalizing a <;> first | grind [StrictAscLevels] | grind (splits := 20) [StrictAscLevels, Option.isSome]
theorem StrictAscLevels_st (a : LockdownLevel) (l : List LockdownLevel) (h : StrictAscLevels (a :: l)) : StrictAscLevels l := by
  induction l <;> first | grind [StrictAscLevels] | grind (splits := 20) [StrictAscLevels, Option.isSome]
theorem StrictAscLevels_sa (b : LockdownLevel) (l : List LockdownLevel) (h : StrictAscLevels l) (h2 : ∀ x ∈ l, levelRank x < levelRank b) : StrictAscLevels (l ++ [b]) := by
  induction l <;> first | grind [StrictAscLevels, StrictAscLevels_so] | grind (splits := 20) [StrictAscLevels, StrictAscLevels_so, Option.isSome]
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
theorem StrictAscLevels_pw_hh (l : List LockdownLevel) : StrictAscLevels l ↔ l.Pairwise (fun uu vv => levelRank uu < levelRank vv) := by
  induction l with
  | nil => simp [StrictAscLevels]
  | cons a t ih => first | (simp only [StrictAscLevels, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [StrictAscLevels]
    | cons c u =>
      simp only [StrictAscLevels] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem StrictAscLevels_sl_hh (l m : List LockdownLevel) (h : m.Sublist l) (h2 : StrictAscLevels l) : StrictAscLevels m := by
  rw [StrictAscLevels_pw_hh] at *; exact h2.sublist h
theorem StrictAscLevels_tail_sq (l : List LockdownLevel) (h : StrictAscLevels l) : StrictAscLevels l.tail := StrictAscLevels_sl_hh _ _ (List.tail_sublist _) h
theorem StrictAscLevels_dropLast_sq (l : List LockdownLevel) (h : StrictAscLevels l) : StrictAscLevels l.dropLast := StrictAscLevels_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem la (x : LockdownLevel) (r : List LockdownLevel) (a : LockdownLevel) (h : StrictAscLevels (a :: r)) (e : (a :: r).getLast? = some x) : levelRank a + r.length ≤ levelRank x := by
  induction r generalizing a with
  | nil => cases e; exact Nat.le_refl _
  | cons b r ih => rw [List.getLast?_cons_cons] at e; have := ih b h.2 e; have := h.1; simp only [List.length_cons]; omega
theorem ap (x t : LockdownLevel) (g : levelRank x < levelRank t) (r : List LockdownLevel) (a : LockdownLevel) (h : StrictAscLevels (a :: r)) (e : (a :: r).getLast? = some x) : StrictAscLevels (a :: (r ++ [t])) := by
  induction r generalizing a with
  | nil => cases e; exact ⟨g, trivial⟩
  | cons b r ih => rw [List.getLast?_cons_cons] at e; exact ⟨h.1, ih b h.2 e⟩
theorem r2 (x : LockdownLevel) : levelRank x ≤ 2 := by cases x <;> decide
theorem step_ok (s : LockdownState) (o : LockdownOp) (h : ValidLockdown s) : ValidLockdown (stepLockdown s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases o with
  | setLevel t =>
    simp only [stepLockdown]; split
    · rename_i z
      cases e : s.history with
      | nil => rw [e] at h3; cases h3
      | cons a r =>
        rw [e] at h2 h3 h4; have l := la _ _ _ h2 h3; have k := r2 t; simp only [List.length_cons] at h4
        refine ⟨rfl, ap _ _ z _ _ h2 h3, by first | (simp; done) | (rw [List.getLast?_append]; rfl) | exact List.getLast?_concat, by simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil]; omega, by dsimp only; omega, h6, fun l m => ?_⟩
        dsimp only at m ⊢; rcases List.mem_append.1 m with m | m
        · have := h7 l (by rw [e]; exact m); omega
        · rw [List.mem_singleton.1 m]; exact Nat.le_refl _
    · exact h
  | checkHook c =>
    refine ⟨h1, h2, h3, h4, h5, ?_, h7⟩; simp only [stepLockdown]; split <;> omega
theorem mr (ops : List LockdownOp) (s : LockdownState) : levelRank s.level ≤ levelRank (runLockdown s ops).level := by
  induction ops generalizing s with
  | nil => exact Nat.le_refl _
  | cons o r ih =>
    refine Nat.le_trans ?_ (ih _); cases o with
    | setLevel t => simp only [stepLockdown]; split
                    · dsimp only; omega
                    · exact Nat.le_refl _
    | checkHook c => exact Nat.le_refl _
theorem q1 (s : LockdownState) (ops : List LockdownOp) (h : s.level = .integrity) : hookAllowed (runLockdown s ops).level .integritySensitive = false := by
  have := mr ops s; rw [h] at this; revert this; cases (runLockdown s ops).level <;> decide
theorem q2 (s : LockdownState) (ops : List LockdownOp) (h : s.level = .confidentiality) : (runLockdown s ops).level = .confidentiality := by
  have := mr ops s; rw [h] at this; revert this; cases (runLockdown s ops).level <;> decide
--nohint la
--nohint ap
--nohint r2
--nohint mr
--nohint q1
--nohint q2



theorem run_ok (ops : List LockdownOp) : ∀ s, ValidLockdown s → ValidLockdown (runLockdown s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initLvl : LockdownLevel) : ValidLockdown (initLockdown initLvl) := by
  first | (simp [ValidLockdown, initLockdown, levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq]; done) | grind [ValidLockdown, initLockdown, levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq] | (simp [ValidLockdown, initLockdown, levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq]; omega)
theorem reach_ok (initLvl : LockdownLevel) (ops : List LockdownOp) : ValidLockdown (runLockdown (initLockdown initLvl) ops) := run_ok ops _ (init_ok initLvl)
grind_pattern reach_ok => runLockdown (initLockdown initLvl) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLockdown, initLockdown, levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq]; done) | grind [ValidLockdown, initLockdown, levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq] | (simp [ValidLockdown, initLockdown, levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | rfl | grind [levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq]))
  · grind [ValidLockdown, stepLockdown, levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq]
  · grind [ValidLockdown, stepLockdown, levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq]
  · grind [ValidLockdown, stepLockdown, levelRank, hookAllowed, StrictAscLevels, StrictAscLevels_so, StrictAscLevels_st, StrictAscLevels_sa, StrictAscLevels_tail_sq, StrictAscLevels_dropLast_sq]
  · rename_i h; simp only [stepLockdown, q1 _ _ h]
  · rename_i h; simp only [stepLockdown, q1 _ _ h]; rfl
  · rename_i h; exact q2 _ _ h
  · rename_i h; simp only [stepLockdown, q2 _ _ h]; rfl
  · rename_i h; simp only [stepLockdown, q2 _ _ h]; rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
