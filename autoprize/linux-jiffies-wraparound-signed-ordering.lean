/-
  AutoPrize (autoprize.org), problem linux-jiffies-wraparound-signed-ordering
  Accepted 2026-12-31, proof id 61154, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : JiffyTimer) (l : List JiffyTimer) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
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
theorem NoDupNat_JiffyTimer_tid_uq_hh (l : List JiffyTimer) (hn : NoDupNat (l.map (·.tid))) (x y : JiffyTimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_JiffyTimer_tid_ax_hh (l : List JiffyTimer) (a : JiffyTimer) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
--auto
theorem ta (a b : Nat) (h : b < a + HALF32) (g : a < b + HALF32) : timeAfterEq (u32 a) (u32 b) = decide (b ≤ a) := by
  simp only [HALF32] at h g; by_cases z : b ≤ a
  · rw [decide_eq_true z]; show (!decide (2147483648 ≤ ((a % 4294967296 % 4294967296 + 4294967296 - b % 4294967296 % 4294967296) % 4294967296) % 4294967296)) = true; rw [decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false z]; show (!decide (2147483648 ≤ ((a % 4294967296 % 4294967296 + 4294967296 - b % 4294967296 % 4294967296) % 4294967296) % 4294967296)) = false; rw [decide_eq_true (by omega)]; rfl
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a r ih =>
    simp only [List.mem_cons, not_or] at g; refine ⟨fun m => ?_, ih h.2 g.2⟩
    rcases List.mem_append.1 m with m | m
    · exact h.1 m
    · exact g.1 (List.mem_singleton.1 m).symm
theorem nf (p : JiffyTimer → Bool) (l : List JiffyTimer) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((l.filter p).map (·.tid)) := by
  induction l with
  | nil => trivial
  | cons a r ih => rw [List.filter_cons]; split
                   · refine ⟨fun m => h.1 ?_, ih h.2⟩; obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨x, (List.mem_filter.1 m).1, q⟩
                   · exact ih h.2
theorem step_ok (s : JiffiesState) (o : JiffiesOp) (h : ValidJiffies s) : ValidJiffies (stepJiffies s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h
  cases o with
  | tick d =>
    simp only [stepJiffies]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, decide_eq_true_eq] at z
      refine ⟨by dsimp only; omega, rfl, rfl, h4, fun t m => ?_⟩; obtain ⟨a, b, c, e⟩ := h5 t m; have q := z.2 t m
      refine ⟨a, by dsimp only; omega, q, ?_⟩; rw [a]; exact ta _ _ (by omega) q
  | armTimer i d =>
    simp only [stepJiffies]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, not_exists, not_and] at z
      refine ⟨h1, h2, h3, ?_, fun t m => ?_⟩
      · dsimp only; rw [List.map_append]; refine na _ _ h4 fun m => ?_; obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact z.2 x m q
      · rcases List.mem_append.1 m with m | m
        · exact h5 t m
        · rw [List.mem_singleton.1 m]; have p : 0 < HALF32 := by decide
          refine ⟨rfl, by dsimp only; omega, by dsimp only; omega, ?_⟩; dsimp only; rw [h2]; exact ta _ _ (by omega) (by omega)
  | expireDue => exact ⟨h1, h2, h3, nf _ _ h4, fun t m => h5 t (List.mem_filter.1 m).1⟩
--nohint ta
--nohint na
--nohint nf



theorem run_ok (ops : List JiffiesOp) : ∀ s, ValidJiffies s → ValidJiffies (runJiffies s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (start64 : Nat) : ValidJiffies (initJiffiesState start64) := by
  first | (simp [ValidJiffies, initJiffiesState, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done) | grind [ValidJiffies, initJiffiesState, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id] | (simp [ValidJiffies, initJiffiesState, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; omega)
theorem reach_ok (start64 : Nat) (ops : List JiffiesOp) : ValidJiffies (runJiffies (initJiffiesState start64) ops) := run_ok ops _ (init_ok start64)
grind_pattern reach_ok => runJiffies (initJiffiesState start64) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [ValidJiffies, stepJiffies, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind [ValidJiffies, stepJiffies, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind [ValidJiffies, stepJiffies, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind [ValidJiffies, stepJiffies, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · (simp_all [W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, initJiffiesState, rejJif, stepJiffies, runJiffies, ValidJiffies, jiffiesWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done)
  · (simp_all [W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, initJiffiesState, rejJif, stepJiffies, runJiffies, ValidJiffies, jiffiesWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done)
  · grind [ValidJiffies, stepJiffies, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind [ValidJiffies, stepJiffies, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind [ValidJiffies, stepJiffies, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · (with_reducible apply run_ok; first | (simp [ValidJiffies, initJiffiesState, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; done) | grind [ValidJiffies, initJiffiesState, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id] | (simp [ValidJiffies, initJiffiesState, W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepJiffies]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepJiffies]) <;> (repeat' split) <;> first | rfl | grind [W32, HALF32, NoDupNat, u32, u32Sub, s32Neg, timeAfter, timeBefore, timeAfterEq, timeBeforeEq, rejJif, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]))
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
