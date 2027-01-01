/-
  AutoPrize (autoprize.org), problem linux-signal-posix-rt-pending-mask-rlimit
  Accepted 2026-12-31, proof id 60054, first solver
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
theorem removeFirstNat_pm (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ (removeFirstNat k l).1) : x ∈ l := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem removeFirstNat_pl (k : Nat) (l : List Nat) (h : (removeFirstNat k l).2 = true) : (removeFirstNat k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem removeFirstNat_pf (k : Nat) (l : List Nat) (h : (removeFirstNat k l).2 = false) : (removeFirstNat k l).1 = l := by
  induction l <;> first | grind [removeFirstNat] | grind (splits := 20) [removeFirstNat, Option.isSome]
theorem NoDupNat_removeFirstNat_pp (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeFirstNat k l).1 := by
  induction l <;> first | grind [removeFirstNat, NoDupNat, removeFirstNat_pm] | grind (splits := 20) [removeFirstNat, NoDupNat, removeFirstNat_pm, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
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
theorem removeFirstNat_xs_hh (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeFirstNat target0 l).1 = a ++ b ∧ (x == target0) := by
  induction l with
  | nil => simp [removeFirstNat] at h
  | cons a0 t ih =>
    simp only [removeFirstNat] at h ⊢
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
theorem removeFirstNat_xl (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = true) : (removeFirstNat target0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeFirstNat_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeFirstNat_xu (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = true) (y : Nat) (hy : y ∈ (removeFirstNat target0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeFirstNat_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem NoDupNat_dm_hh (a : List Nat) (x : Nat) (b : List Nat) (h : NoDupNat (a ++ x :: b)) : NoDupNat (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [NoDupNat] at h; exact h.2) | (cases b <;> grind [NoDupNat]) | grind [NoDupNat]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [NoDupNat] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, NoDupNat] at * <;> grind [NoDupNat]) | grind [NoDupNat]
theorem NoDupNat_removeFirstNat_xq (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = true) (hn : NoDupNat l) : NoDupNat (removeFirstNat target0 l).1 := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeFirstNat_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact NoDupNat_dm_hh _ _ _ hn
theorem removeFirstNat_xz (target0 : Nat) (l : List Nat) (h : (removeFirstNat target0 l).2 = false) : (removeFirstNat target0 l).1 = l := by
  induction l with
  | nil => simp [removeFirstNat]
  | cons a0 t ih => simp only [removeFirstNat] at h ⊢; split <;> simp_all
theorem popFirstUnblockedRt_xs_hh (blocked0 : List Nat) (l : List RtSig) (x : RtSig) (r : List RtSig) (h : (popFirstUnblockedRt blocked0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (!blocked0.contains x.sig) := by
  induction l generalizing r with
  | nil => simp [popFirstUnblockedRt] at h
  | cons a0 t ih =>
    simp only [popFirstUnblockedRt] at h ⊢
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
theorem popFirstUnblockedRt_xl (blocked0 : List Nat) (l : List RtSig) (x : RtSig) (r : List RtSig) (h : (popFirstUnblockedRt blocked0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := popFirstUnblockedRt_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem popFirstUnblockedRt_xm (blocked0 : List Nat) (l : List RtSig) (x : RtSig) (r : List RtSig) (h : (popFirstUnblockedRt blocked0 l) = some (x, r)) : x ∈ l ∧ (!blocked0.contains x.sig) := by
  obtain ⟨a, b, h1, h2, h3⟩ := popFirstUnblockedRt_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem popFirstUnblockedRt_xu (blocked0 : List Nat) (l : List RtSig) (x : RtSig) (r : List RtSig) (h : (popFirstUnblockedRt blocked0 l) = some (x, r)) (y : RtSig) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := popFirstUnblockedRt_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem pickMinUnblocked_pk_hh (blocked0 : List Nat) (l : List Nat) (e : Nat) (h : pickMinUnblocked blocked0 l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [pickMinUnblocked] at h
  | cons a0 t ih => first | grind [pickMinUnblocked] | (simp only [pickMinUnblocked] at h; (repeat' split at h) <;> grind)
grind_pattern pickMinUnblocked_pk_hh => pickMinUnblocked blocked0 l, some e
theorem pickMinUnblocked_pk (blocked0 : List Nat) (l : List Nat) (e : Nat) (h : pickMinUnblocked blocked0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [pickMinUnblocked] at h
  | cons a0 t ih => first | grind [pickMinUnblocked] | (simp only [pickMinUnblocked] at h; (repeat' split at h) <;> grind)
--auto
theorem rs (k : Nat) (l : List Nat) : (∀ x ∈ (removeFirstNat k l).1, x ∈ l) ∧ (k ∈ l → (removeFirstNat k l).1.length + 1 = l.length) := by
  induction l with
  | nil => simp [removeFirstNat]
  | cons a t ih =>
    by_cases c : a = k
    · subst c; simp [removeFirstNat]; intro x hx; exact Or.inr hx
    · refine ⟨?_, ?_⟩
      · intro x hx; simp [removeFirstNat, c] at hx; rcases hx with g | g
        · simp [g]
        · simp [ih.1 x g]
      · intro hm; have := ih.2 (by rcases List.mem_cons.1 hm with g | g; exact absurd g.symm c; exact g); simp [removeFirstNat, c]; omega
theorem pm (b l : List Nat) : ∀ x, pickMinUnblocked b l = some x → x ∈ l := by
  induction l with
  | nil => intro x h; simp [pickMinUnblocked] at h
  | cons a t ih => intro x h; simp only [pickMinUnblocked] at h; grind
--nohint rs
--nohint pm

set_option maxHeartbeats 0 in
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSig s) : ValidSig (stepSig s op) := by
  simp only [ValidSig] at h
  cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSig]); (repeat' apply And.intro)))
  · omega
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · omega
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · omega
  · grind []
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind [NoDupNat, removeFirstNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz]
  · intro x hx; exact h.2.2.2.2.1 x ((rs _ _).1 x hx)
  · omega
  · grind []
  · have := (rs 9 s.stdPending).2 (by simpa using ‹s.stdPending.contains 9 = true›); have := h.2.2.2.2.2.2.2.1; omega
  · omega
  · omega
  · grind [pickMinUnblocked, pickMinUnblocked_pk]
  · grind [pickMinUnblocked, pickMinUnblocked_pk]
  · grind [NoDupNat, removeFirstNat, pickMinUnblocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, pickMinUnblocked_pk]
  · intro x hx; exact h.2.2.2.2.1 x ((rs _ _).1 x hx)
  · omega
  · grind [pickMinUnblocked, pickMinUnblocked_pk]
  · have := (rs _ _).2 (pm _ _ _ (by assumption)); have := h.2.2.2.2.2.2.2.1; omega
  · omega
  · omega
  · grind [pickMinUnblocked, popFirstUnblockedRt, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]
  · grind [pickMinUnblocked, popFirstUnblockedRt, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]
  · grind [NoDupNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]
  · grind [pickMinUnblocked, popFirstUnblockedRt, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]
  · grind [pickMinUnblocked, popFirstUnblockedRt, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]
  · grind [pickMinUnblocked, popFirstUnblockedRt, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]
  · omega
  · grind [pickMinUnblocked, popFirstUnblockedRt, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]
theorem run_ok (ops : List SigOp) : ∀ s, ValidSig s → ValidSig (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSig (initSig ) := by
  first | (simp [ValidSig, initSig, NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]; done) | grind [ValidSig, initSig, NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk] | (simp [ValidSig, initSig, NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]; omega)
theorem reach_ok  (ops : List SigOp) : ValidSig (runSig (initSig ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSig (initSig ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSig, initSig, NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]; done) | grind [ValidSig, initSig, NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk] | (simp [ValidSig, initSig, NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]; omega))
  · (simp_all [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]; done)
  · (simp_all [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]; done)
  · (simp_all [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]; done)
  · (simp_all [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]; done)
  · (simp_all [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]; done)
  · (simp_all [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeFirstNat, pickMinUnblocked, popFirstUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstNat_pm, removeFirstNat_pl, removeFirstNat_pf, NoDupNat_removeFirstNat_pp, removeFirstNat_xl, removeFirstNat_xu, NoDupNat_removeFirstNat_xq, removeFirstNat_xz, popFirstUnblockedRt_xl, popFirstUnblockedRt_xm, popFirstUnblockedRt_xu, pickMinUnblocked_pk]))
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
