/-
  AutoPrize (autoprize.org), problem linux-workqueue-max-active-pending-flush
  Accepted 2026-12-31, proof id 60266, first solver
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
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem rp (x : Nat) (l : List Nat) : ∀ r, removeNat x l = some r → l.Perm (x :: r) := by
  induction l with
  | nil => intro r h; cases h
  | cons a t ih =>
    intro r h; simp only [removeNat] at h; split at h
    · rename_i c; cases h; have c : x = a := by simpa using c
      rw [c]
    · split at h
      · cases h
      · rename_i e; cases h; exact ((ih _ e).cons a).trans (List.Perm.swap _ _ _)
theorem rs (x : Nat) (l : List Nat) (h : x ∈ l) : ∃ r, removeNat x l = some r := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [removeNat]; split
    · exact ⟨_, rfl⟩
    · rename_i c; have c : ¬ x = a := by simpa using c
      obtain ⟨r, e⟩ := ih ((List.mem_cons.1 h).resolve_left c); rw [e]; exact ⟨_, rfl⟩
theorem np (x : Nat) (l m : List Nat) (h : NoDupNat l) (p : ∀ a, l.count a = (x :: m).count a) : NoDupNat m := by
  rw [nn] at h ⊢; exact (List.nodup_cons.1 ((List.perm_iff_count.2 p).nodup_iff.1 h)).2
theorem cw (s : PwqState) (x d : Nat) (t : List Nat) (h : ValidPwq s) (m : x ∈ s.running) (e : s.delayed = d :: t) : (stepPwq s (.completeWork x)).active = s.active ++ [d] ∧ (stepPwq s (.completeWork x)).delayed = t ∧ (stepPwq s (.completeWork x)).running.length + (stepPwq s (.completeWork x)).active.length = s.maxActive ∧ (stepPwq s (.completeWork x)).promotedTotal = s.promotedTotal + 1 := by
  obtain ⟨r, q⟩ := rs _ _ m; have L := (rp _ _ _ q).length_eq; have := h.2.2.2.2.1 (by rw [e]; simp)
  simp only [stepPwq, q, e, List.length_append, List.length_cons, List.length_nil] at L ⊢; exact ⟨trivial, trivial, by omega, trivial⟩
--nohint nn
--nohint rp
--nohint rs
--nohint np
--nohint cw

set_option maxHeartbeats 0 in
theorem step_ok (s : PwqState) (op : PwqOp) (h : ValidPwq s) : ValidPwq (stepPwq s op) := by
  have hv0 := h
  simp only [ValidPwq] at h
  cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPwq]); (repeat' apply And.intro)))
  · omega
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · omega
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]
  · omega
  · omega
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · omega
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · omega
  · grind [NoDupNat, removeNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · rename_i r f _ e; exact np _ _ _ h.2.2.1 (fun a => (rp _ _ _ f).count_eq a)
  · rename_i r f _ e; have L := (rp _ _ _ f).length_eq; have E := congrArg List.length e; simp only [List.length_cons, List.length_nil] at L E; have b1 := h.2.2.2.1; have b2 := h.2.2.2.2.2; try simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · grind [removeNat]
  · rename_i r f _ e; have L := (rp _ _ _ f).length_eq; have E := congrArg List.length e; simp only [List.length_cons, List.length_nil] at L E; have b1 := h.2.2.2.1; have b2 := h.2.2.2.2.2; try simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · omega
  · grind [NoDupNat, removeNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · rename_i r f _ d t e; exact np _ _ _ h.2.2.1 (fun a => (rp _ _ _ f).count_eq a)
  · rename_i r f _ d t e; have L := (rp _ _ _ f).length_eq; have E := congrArg List.length e; simp only [List.length_cons, List.length_nil] at L E; have b1 := h.2.2.2.1; have b2 := h.2.2.2.2.2; try simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rename_i r f _ d t e; have L := (rp _ _ _ f).length_eq; have E := congrArg List.length e; simp only [List.length_cons, List.length_nil] at L E; have b1 := h.2.2.2.1; have b2 := h.2.2.2.2.2; intro _; have b3 := h.2.2.2.2.1 (by rw [e]; simp); try simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rename_i r f _ d t e; have L := (rp _ _ _ f).length_eq; have E := congrArg List.length e; simp only [List.length_cons, List.length_nil] at L E; have b1 := h.2.2.2.1; have b2 := h.2.2.2.2.2; try simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · omega
  · rename_i w _ r f _ e; exact np w _ _ h.2.1 (fun a => by have q := (rp _ _ _ f).count_eq a; simp only [List.count_append, List.count_cons, List.count_nil] at q ⊢; omega)
  · grind [NoDupNat, removeNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · rename_i r f _ e; have L := (rp _ _ _ f).length_eq; have E := congrArg List.length e; simp only [List.length_cons, List.length_nil] at L E; have b1 := h.2.2.2.1; have b2 := h.2.2.2.2.2; try simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · grind [removeNat]
  · rename_i r f _ e; have L := (rp _ _ _ f).length_eq; have E := congrArg List.length e; simp only [List.length_cons, List.length_nil] at L E; have b1 := h.2.2.2.1; have b2 := h.2.2.2.2.2; try simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · omega
  · rename_i w _ r f _ d t e; exact np w _ _ h.2.1 (fun a => by have q := (rp _ _ _ f).count_eq a; rw [e]; simp only [List.count_append, List.count_cons, List.count_nil] at q ⊢; omega)
  · grind [NoDupNat, removeNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · rename_i r f _ d t e; have L := (rp _ _ _ f).length_eq; have E := congrArg List.length e; simp only [List.length_cons, List.length_nil] at L E; have b1 := h.2.2.2.1; have b2 := h.2.2.2.2.2; try simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rename_i r f _ d t e; have L := (rp _ _ _ f).length_eq; have E := congrArg List.length e; simp only [List.length_cons, List.length_nil] at L E; have b1 := h.2.2.2.1; have b2 := h.2.2.2.2.2; intro _; have b3 := h.2.2.2.2.1 (by rw [e]; simp); try simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rename_i r f _ d t e; have L := (rp _ _ _ f).length_eq; have E := congrArg List.length e; simp only [List.length_cons, List.length_nil] at L E; have b1 := h.2.2.2.1; have b2 := h.2.2.2.2.2; try simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · omega
  · rename_i w _ _ _ _ f; exact np w _ _ h.2.1 (fun a => by have q := (rp _ _ _ f).count_eq a; simp only [List.count_append, List.count_cons, List.count_nil] at q ⊢; omega)
  · grind [NoDupNat, removeNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · omega
  · grind [removeNat]
  · rename_i f; have L := (rp _ _ _ f).length_eq; simp only [List.length_cons] at L; have b2 := h.2.2.2.2.2; omega
theorem run_ok (ops : List PwqOp) : ∀ s, ValidPwq s → ValidPwq (runPwq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPwq, initPwq, NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done) | grind [ValidPwq, initPwq, NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or] | (simp [ValidPwq, initPwq, NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; omega))
  · (simp_all [NoDupNat, memNat, removeNat, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · exact (cw _ _ _ _ (by assumption) (by assumption) (by assumption)).1
  · exact (cw _ _ _ _ (by assumption) (by assumption) (by assumption)).2.1
  · exact (cw _ _ _ _ (by assumption) (by assumption) (by assumption)).2.2.1
  · exact (cw _ _ _ _ (by assumption) (by assumption) (by assumption)).2.2.2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
