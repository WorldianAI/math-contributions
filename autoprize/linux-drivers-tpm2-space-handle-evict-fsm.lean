/-
  AutoPrize (autoprize.org), problem linux-drivers-tpm2-space-handle-evict-fsm
  Accepted 2026-12-31, proof id 60188, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasHandle_iff (k : Nat) (l : List Nat) : hasHandle k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasHandle] | grind (splits := 20) [hasHandle, Option.isSome]
theorem hasHandle_f (k : Nat) (l : List Nat) (h : hasHandle k l = false) : k ∉ l := by
  induction l <;> first | grind [hasHandle] | grind (splits := 20) [hasHandle, Option.isSome]
theorem hasHandle_app (k : Nat) (l m : List Nat) : hasHandle k (l ++ m) = (hasHandle k l || hasHandle k m) := by
  induction l <;> first | grind [hasHandle] | grind (splits := 20) [hasHandle, Option.isSome]
theorem AllHandlesPos_mem (l : List Nat) (e : Nat) (h : AllHandlesPos l) (hm : e ∈ l) : 0 < e := by
  induction l <;> first | grind [AllHandlesPos] | grind (splits := 20) [AllHandlesPos, Option.isSome]
theorem AllHandlesPos_append (l m : List Nat) : AllHandlesPos (l ++ m) ↔ AllHandlesPos l ∧ AllHandlesPos m := by
  induction l <;> first | grind [AllHandlesPos] | grind (splits := 20) [AllHandlesPos, Option.isSome]
theorem NoDupHandle_append (l : List Nat) (a : Nat) (h : NoDupHandle l) (h2 : a ∉ l) : NoDupHandle (l ++ [a]) := by
  induction l <;> first | grind [NoDupHandle, hasHandle_iff] | grind (splits := 20) [NoDupHandle, hasHandle_iff, Option.isSome]
theorem removeHandle_len_le (h : Nat) (l : List Nat) : (removeHandle h l).length ≤ l.length := by
  induction l <;> first | grind [removeHandle] | grind (splits := 20) [removeHandle, Option.isSome]
theorem removeHandle_sub (h : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeHandle h l) : x ∈ l := by
  induction l <;> first | grind [removeHandle] | grind (splits := 20) [removeHandle, Option.isSome]
theorem NoDupHandle_app (l : List Nat) (m : List Nat) (h : NoDupHandle (l ++ m)) : NoDupHandle l := by
  induction l <;> first | grind [NoDupHandle] | grind (splits := 20) [NoDupHandle, Option.isSome]
theorem AllHandlesPos_cat (l m : List Nat) : AllHandlesPos (l ++ m) ↔ AllHandlesPos l ∧ AllHandlesPos m := by
  induction l <;> first | grind [AllHandlesPos] | grind (splits := 20) [AllHandlesPos, Option.isSome]
theorem NoDupHandle_cat (l m : List Nat) : NoDupHandle (l ++ m) ↔ NoDupHandle l ∧ NoDupHandle m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupHandle, hasHandle_iff] | grind (splits := 20) [NoDupHandle, hasHandle_iff, Option.isSome]
theorem hasHandle_gx (h : Nat) (l : List Nat) : hasHandle h l = true ↔ ∃ x ∈ l, (x == h) := by
  induction l <;> first | grind [hasHandle] | grind (splits := 20) [hasHandle, Option.isSome]
theorem removeHandle_gm (h : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeHandle h l) : x ∈ l := by
  induction l <;> first | grind [removeHandle] | grind (splits := 20) [removeHandle, Option.isSome]
theorem removeHandle_gi (h : Nat) (l : List Nat) (x : Nat) : x ∈ removeHandle h l ↔ x ∈ l ∧ ¬(x == h) := by
  induction l <;> first | grind [removeHandle] | grind (splits := 20) [removeHandle, Option.isSome]
theorem AllHandlesPos_gp  (l : List Nat) (x : Nat) (h : AllHandlesPos l) (hm : x ∈ l) : (0 < x) := by
  induction l <;> first | grind [AllHandlesPos] | grind (splits := 20) [AllHandlesPos, Option.isSome]
theorem hasHandle_app_or (h : Nat) (l m : List Nat) : hasHandle h (l ++ m) = (hasHandle h l || hasHandle h m) := by
  induction l <;> first | grind [hasHandle] | grind (splits := 20) [hasHandle, Option.isSome]
theorem NoDupHandle_n_hh (l : List Nat) : (NoDupHandle l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupHandle]
  | cons a0 t ih => first | (simp only [NoDupHandle, List.nodup_cons, ih]; done) | grind [NoDupHandle, List.nodup_cons]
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
theorem NoDupHandle_pw_hh (l : List Nat) : NoDupHandle l ↔ l.Pairwise (fun uu vv => uu ≠ vv) := by
  induction l with
  | nil => simp [NoDupHandle]
  | cons a t ih => first | (simp only [NoDupHandle, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupHandle]
    | cons c u =>
      simp only [NoDupHandle] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupHandle_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : NoDupHandle l) : NoDupHandle m := by
  rw [NoDupHandle_pw_hh] at *; exact h2.sublist h
theorem NoDupHandle_tail_sq (l : List Nat) (h : NoDupHandle l) : NoDupHandle l.tail := NoDupHandle_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupHandle_dropLast_sq (l : List Nat) (h : NoDupHandle l) : NoDupHandle l.dropLast := NoDupHandle_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeHandle_sb_hh (h0 : Nat) (l : List Nat) : (removeHandle h0 l).Sublist l := by
  induction l with
  | nil => simp [removeHandle]
  | cons a0 t ih => simp only [removeHandle]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupHandle_removeHandle_sq (h0 : Nat) (l : List Nat) (h : NoDupHandle l) : NoDupHandle (removeHandle h0 l) := NoDupHandle_sl_hh _ _ (removeHandle_sb_hh h0 l) h
--auto
theorem hm (k : Nat) (l : List Nat) : hasHandle k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [hasHandle]
  | cons a t ih => simp only [hasHandle, List.mem_cons]; split
                   · rename_i c; have c : a = k := by simpa using c
                     simp [c]
                   · rename_i c; have c : ¬ a = k := by simpa using c
                     rw [ih]; exact ⟨Or.inr, fun z => z.resolve_left (fun e => c e.symm)⟩
theorem ap (l : List Nat) : AllHandlesPos l ↔ ∀ x ∈ l, 0 < x := by
  induction l with
  | nil => simp [AllHandlesPos]
  | cons a t ih => simp only [AllHandlesPos, ih, List.forall_mem_cons]
theorem nd (l : List Nat) : NoDupHandle l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupHandle]
  | cons a t ih => simp only [NoDupHandle, ih, List.nodup_cons]; exact and_congr_left (fun _ => ⟨fun h m => h a m rfl, fun h y m e => h (e ▸ m)⟩)
theorem rs (k : Nat) (l : List Nat) : (removeHandle k l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeHandle]; split
                   · exact ih.cons _
                   · exact ih.cons₂ _
theorem rn (k : Nat) (l : List Nat) (h : k ∉ l) : removeHandle k l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.mem_cons, not_or] at h; simp only [removeHandle]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem rl (k : Nat) (l : List Nat) (n : NoDupHandle l) (h : hasHandle k l = true) : (removeHandle k l).length + 1 = l.length := by
  rw [nd] at n; rw [hm] at h; induction l with
  | nil => cases h
  | cons a t ih =>
    rw [List.nodup_cons] at n; simp only [removeHandle]; split
    · rename_i c; have c : a = k := by simpa using c
      rw [rn k t (c ▸ n.1)]; rfl
    · rename_i c; have c : ¬ a = k := by simpa using c
      simp only [List.length_cons]; rw [ih n.2 ((List.mem_cons.1 h).resolve_left (fun e => c e.symm))]
theorem pp (k : Nat) (l : List Nat) (h : AllHandlesPos l) : AllHandlesPos (removeHandle k l) := (ap _).2 (fun x m => (ap _).1 h x ((rs k l).subset m))
theorem np (k : Nat) (l : List Nat) (h : NoDupHandle l) : NoDupHandle (removeHandle k l) := (nd _).2 (((nd _).1 h).sublist (rs k l))
theorem hp (k : Nat) (l : List Nat) (h : AllHandlesPos l) (g : hasHandle k l = true) : 0 < k := (ap _).1 h k ((hm _ _).1 g)
--nohint hm
--nohint ap
--nohint nd
--nohint rs
--nohint rn
--nohint rl
--nohint pp
--nohint np
--nohint hp

set_option maxHeartbeats 0 in
theorem step_ok (s : TpmSpaceState) (op : TpmSpaceOp) (h : ValidTpmSpace s) : ValidTpmSpace (stepTpmSpace s op) := by
  simp only [ValidTpmSpace] at h
  cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTpmSpace]); (repeat' apply And.intro)))
  · omega
  · grind [hasHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, hasHandle_gx, hasHandle_app_or]
  · grind [hasHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, hasHandle_gx, hasHandle_app_or]
  · grind [hasHandle, AllHandlesPos, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, AllHandlesPos_cat, hasHandle_gx, AllHandlesPos_gp, hasHandle_app_or]
  · grind [hasHandle, AllHandlesPos, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, AllHandlesPos_cat, hasHandle_gx, AllHandlesPos_gp, hasHandle_app_or]
  · grind [hasHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, hasHandle_gx, hasHandle_app_or]
  · grind [hasHandle, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, NoDupHandle_append, NoDupHandle_app, NoDupHandle_cat, hasHandle_gx, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq]
  · grind [hasHandle, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, NoDupHandle_append, NoDupHandle_app, NoDupHandle_cat, hasHandle_gx, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq]
  · grind [hasHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, hasHandle_gx, hasHandle_app_or]
  · grind [hasHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, hasHandle_gx, hasHandle_app_or]
  · omega
  · grind [hasHandle, removeHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, removeHandle_len_le, removeHandle_sub, hasHandle_gx, removeHandle_gm, removeHandle_gi, hasHandle_app_or]
  · exact pp _ _ h.2.2.1
  · exact hp _ _ h.2.2.1 (by assumption)
  · grind [hasHandle, AllHandlesPos, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, AllHandlesPos_cat, hasHandle_gx, AllHandlesPos_gp, hasHandle_app_or]
  · exact np _ _ h.2.2.2.2.1
  · grind [hasHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, hasHandle_gx, hasHandle_app_or]
  · grind [hasHandle, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, NoDupHandle_append, NoDupHandle_app, NoDupHandle_cat, hasHandle_gx, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq]
  · grind [hasHandle, removeHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, removeHandle_len_le, removeHandle_sub, hasHandle_gx, removeHandle_gm, removeHandle_gi, hasHandle_app_or]
  · have := rl _ _ h.2.2.2.2.1 (by assumption); have := h.2.2.2.2.2.2.2; simp only [List.length_cons]; omega
  · omega
  · grind [hasHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, hasHandle_gx, hasHandle_app_or]
  · rename_i c; exact hp _ _ h.2.2.2.1 (Bool.and_eq_true_iff.1 c).1
  · grind [hasHandle, AllHandlesPos, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, AllHandlesPos_cat, hasHandle_gx, AllHandlesPos_gp, hasHandle_app_or]
  · exact pp _ _ h.2.2.2.1
  · grind [hasHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, hasHandle_gx, hasHandle_app_or]
  · grind [hasHandle, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, NoDupHandle_append, NoDupHandle_app, NoDupHandle_cat, hasHandle_gx, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq]
  · exact np _ _ h.2.2.2.2.2.1
  · grind [hasHandle, removeHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, removeHandle_len_le, removeHandle_sub, hasHandle_gx, removeHandle_gm, removeHandle_gi, hasHandle_app_or]
  · rename_i c; have := rl _ _ h.2.2.2.2.2.1 (Bool.and_eq_true_iff.1 c).1; have := h.2.2.2.2.2.2.2; simp only [List.length_cons]; omega
  · omega
  · grind [hasHandle, removeHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, removeHandle_len_le, removeHandle_sub, hasHandle_gx, removeHandle_gm, removeHandle_gi, hasHandle_app_or]
  · exact pp _ _ h.2.2.1
  · grind [hasHandle, AllHandlesPos, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, AllHandlesPos_cat, hasHandle_gx, AllHandlesPos_gp, hasHandle_app_or]
  · exact np _ _ h.2.2.2.2.1
  · grind [hasHandle, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, NoDupHandle_append, NoDupHandle_app, NoDupHandle_cat, hasHandle_gx, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq]
  · grind [hasHandle, removeHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, removeHandle_len_le, removeHandle_sub, hasHandle_gx, removeHandle_gm, removeHandle_gi, hasHandle_app_or]
  · have := rl _ _ h.2.2.2.2.1 (by assumption); have := h.2.2.2.2.2.2.2; omega
  · omega
  · omega
  · grind [hasHandle, AllHandlesPos, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, AllHandlesPos_cat, hasHandle_gx, AllHandlesPos_gp, hasHandle_app_or]
  · exact pp _ _ h.2.2.2.1
  · grind [hasHandle, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, NoDupHandle_append, NoDupHandle_app, NoDupHandle_cat, hasHandle_gx, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq]
  · exact np _ _ h.2.2.2.2.2.1
  · grind [hasHandle, removeHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, removeHandle_len_le, removeHandle_sub, hasHandle_gx, removeHandle_gm, removeHandle_gi, hasHandle_app_or]
  · have := rl _ _ h.2.2.2.2.2.1 (by assumption); have := h.2.2.2.2.2.2.2; omega
  · omega
  · grind [DisjointHandles]
  · grind [AllHandlesPos, DisjointHandles, AllHandlesPos_mem, AllHandlesPos_append, AllHandlesPos_cat, AllHandlesPos_gp]
  · grind [AllHandlesPos, DisjointHandles, AllHandlesPos_mem, AllHandlesPos_append, AllHandlesPos_cat, AllHandlesPos_gp]
  · grind [NoDupHandle, DisjointHandles, NoDupHandle_append, NoDupHandle_app, NoDupHandle_cat, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq]
  · grind [NoDupHandle, DisjointHandles, NoDupHandle_append, NoDupHandle_app, NoDupHandle_cat, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq]
  · grind [DisjointHandles]
  · grind [DisjointHandles]
theorem run_ok (ops : List TpmSpaceOp) : ∀ s, ValidTpmSpace s → ValidTpmSpace (runTpmSpace s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ms : Nat) : ValidTpmSpace (initTpmSpace ms) := by
  first | (simp [ValidTpmSpace, initTpmSpace, hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]; done) | grind [ValidTpmSpace, initTpmSpace, hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq] | (simp [ValidTpmSpace, initTpmSpace, hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]; omega)
theorem reach_ok (ms : Nat) (ops : List TpmSpaceOp) : ValidTpmSpace (runTpmSpace (initTpmSpace ms) ops) := run_ok ops _ (init_ok ms)
grind_pattern reach_ok => runTpmSpace (initTpmSpace ms) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTpmSpace, initTpmSpace, hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]; done) | grind [ValidTpmSpace, initTpmSpace, hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq] | (simp [ValidTpmSpace, initTpmSpace, hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | rfl | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | rfl | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | rfl | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | rfl | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | rfl | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTpmSpace]) <;> (repeat' split) <;> first | rfl | grind [hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]))
  · grind [ValidTpmSpace, stepTpmSpace, hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]
  · grind [ValidTpmSpace, stepTpmSpace, hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]
  · grind [ValidTpmSpace, stepTpmSpace, hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]
  · grind [ValidTpmSpace, stepTpmSpace, hasHandle, removeHandle, AllHandlesPos, NoDupHandle, DisjointHandles, hasHandle_iff, hasHandle_f, hasHandle_app, AllHandlesPos_mem, AllHandlesPos_append, NoDupHandle_append, removeHandle_len_le, removeHandle_sub, NoDupHandle_app, AllHandlesPos_cat, NoDupHandle_cat, hasHandle_gx, removeHandle_gm, removeHandle_gi, AllHandlesPos_gp, hasHandle_app_or, NoDupHandle_tail_sq, NoDupHandle_dropLast_sq, NoDupHandle_removeHandle_sq]
  · rfl
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
