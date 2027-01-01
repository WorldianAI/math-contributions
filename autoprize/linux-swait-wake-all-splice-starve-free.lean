/-
  AutoPrize (autoprize.org), problem linux-swait-wake-all-splice-starve-free
  Accepted 2026-12-31, proof id 61235, first solver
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
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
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
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
theorem mn (x : Nat) (l : List Nat) : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | cons a t ih => simp only [memNat, Bool.or_eq_true, ih, beq_iff_eq, List.mem_cons]; exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl
theorem rn (x : Nat) (l r : List Nat) (h : removeNat x l = some r) : r.Sublist l ∧ r.length + 1 = l.length := by
  induction l generalizing r with
  | nil => cases h
  | cons a t ih => simp only [removeNat] at h; split at h
                   · cases h; exact ⟨List.sublist_cons_self _ _, rfl⟩
                   · split at h
                     · cases h
                     · rename_i q; cases h; have := ih _ q; exact ⟨this.1.cons₂ _, by simp only [List.length_cons]; omega⟩
theorem step_ok (s : SwaitState) (o : SwaitOp) (h : ValidSwait s) : ValidSwait (stepSwait s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h
  cases o with
  | prepareSwait i =>
    simp only [stepSwait]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, mn] at z
      refine ⟨na _ _ h1 z.1, h2, fun x m => ?_, by simp only [List.length_append, List.length_singleton]; omega, h5⟩
      rcases List.mem_append.1 m with m | m
      · exact h3 x m
      · rw [List.mem_singleton.1 m]; exact z.2
  | finishSwait i =>
    simp only [stepSwait]; split
    · exact h
    · rename_i r e; have := rn _ _ _ e; exact ⟨ns _ _ h1 this.1, h2, fun x m => h3 x (this.1.subset m), by (try dsimp only); omega, h5⟩
  | swakeUpOne =>
    simp only [stepSwait]; split
    · exact h
    · rename_i a t e; rw [e] at h1 h3 h4; exact ⟨h1.2, h2, fun x m => h3 x (List.mem_cons_of_mem _ m), by simp only [List.length_cons] at h4; (try dsimp only); omega, by simp only [List.length_append, List.length_singleton]; omega⟩
  | swakeUpAllSplice =>
    simp only [stepSwait]; split
    · rename_i e; rw [e] at h4; exact ⟨trivial, h1, fun x m => (by cases m), by simp only [List.length_nil] at h4 ⊢; omega, h5⟩
    · exact h
  | swakeUpAllStep =>
    simp only [stepSwait]; split
    · exact h
    · rename_i a t e; rw [e] at h2 h3 h4; exact ⟨h1, h2.2, fun x m k => h3 x m (List.mem_cons_of_mem _ k), by simp only [List.length_cons] at h4; (try dsimp only); omega, by simp only [List.length_append, List.length_singleton]; omega⟩
  | swakeUpAllDrain =>
    simp only [stepSwait]; exact ⟨h1, trivial, fun x m k => (by cases k), by simp only [List.length_nil]; omega, by simp only [List.length_append]; omega⟩
theorem cA (l : List Nat) (s : SwaitState) : (runSwait s (l.map SwaitOp.prepareSwait)).tmplist = s.tmplist ∧ (runSwait s (l.map SwaitOp.prepareSwait)).wokenLog = s.wokenLog ∧ (runSwait s (l.map SwaitOp.prepareSwait)).wokenAllCount = s.wokenAllCount := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a t ih =>
    have q : (stepSwait s (.prepareSwait a)).tmplist = s.tmplist ∧ (stepSwait s (.prepareSwait a)).wokenLog = s.wokenLog ∧ (stepSwait s (.prepareSwait a)).wokenAllCount = s.wokenAllCount := by
      simp only [stepSwait]; split <;> exact ⟨rfl, rfl, rfl⟩
    have := ih (stepSwait s (.prepareSwait a)); exact ⟨this.1.trans q.1, this.2.1.trans q.2.1, this.2.2.trans q.2.2⟩
theorem cD (l : List Nat) (s : SwaitState) (h : s.tmplist = l) : (runSwait s (drainSteps l.length)).tmplist = [] ∧ (runSwait s (drainSteps l.length)).wokenLog = s.wokenLog ++ l ∧ (runSwait s (drainSteps l.length)).wokenAllCount = s.wokenAllCount + l.length := by
  induction l generalizing s with
  | nil => exact ⟨h, (List.append_nil _).symm, rfl⟩
  | cons a t ih =>
    have q : stepSwait s .swakeUpAllStep = { s with tmplist := t, wokenLog := s.wokenLog ++ [a], wokenAllCount := s.wokenAllCount + 1 } := by simp only [stepSwait, h]
    simp only [List.length_cons, drainSteps, runSwait]; rw [q]; have := ih { s with tmplist := t, wokenLog := s.wokenLog ++ [a], wokenAllCount := s.wokenAllCount + 1 } rfl
    exact ⟨this.1, by rw [this.2.1]; simp, by rw [this.2.2]; (try dsimp only); omega⟩
theorem cE (l : List Nat) (s : SwaitState) : (runSwait (runSwait s (l.map SwaitOp.prepareSwait)) (drainSteps s.tmplist.length)).tmplist = [] ∧ (runSwait (runSwait s (l.map SwaitOp.prepareSwait)) (drainSteps s.tmplist.length)).wokenLog = s.wokenLog ++ s.tmplist ∧ (runSwait (runSwait s (l.map SwaitOp.prepareSwait)) (drainSteps s.tmplist.length)).wokenAllCount = s.wokenAllCount + s.tmplist.length := by
  obtain ⟨a, b, c⟩ := cA l s; have := cD _ _ a; rw [b, c] at this; exact this
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint mn
--nohint rn
--nohint cA
--nohint cD
--nohint cE



theorem run_ok (ops : List SwaitOp) : ∀ s, ValidSwait s → ValidSwait (runSwait s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSwait (initSwait ) := by
  first | (simp [ValidSwait, initSwait, NoDupNat, memNat, removeNat, rejSwait, drainSteps, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done) | grind [ValidSwait, initSwait, NoDupNat, memNat, removeNat, rejSwait, drainSteps, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or] | (simp [ValidSwait, initSwait, NoDupNat, memNat, removeNat, rejSwait, drainSteps, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; omega)
theorem reach_ok  (ops : List SwaitOp) : ValidSwait (runSwait (initSwait ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSwait (initSwait ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSwait, initSwait, NoDupNat, memNat, removeNat, rejSwait, drainSteps, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done) | grind [ValidSwait, initSwait, NoDupNat, memNat, removeNat, rejSwait, drainSteps, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or] | (simp [ValidSwait, initSwait, NoDupNat, memNat, removeNat, rejSwait, drainSteps, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; omega))
  · (simp_all [NoDupNat, memNat, removeNat, initSwait, rejSwait, stepSwait, runSwait, drainSteps, ValidSwait, swaitWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, initSwait, rejSwait, stepSwait, runSwait, drainSteps, ValidSwait, swaitWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, initSwait, rejSwait, stepSwait, runSwait, drainSteps, ValidSwait, swaitWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, initSwait, rejSwait, stepSwait, runSwait, drainSteps, ValidSwait, swaitWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · exact (cA _ _).1
  · exact (cE _ _).1
  · exact (cE _ _).2.1
  · exact (cE _ _).2.2
  · (simp_all [NoDupNat, memNat, removeNat, initSwait, rejSwait, stepSwait, runSwait, drainSteps, ValidSwait, swaitWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · rfl
  · (simp_all [NoDupNat, memNat, removeNat, initSwait, rejSwait, stepSwait, runSwait, drainSteps, ValidSwait, swaitWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_iff, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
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
