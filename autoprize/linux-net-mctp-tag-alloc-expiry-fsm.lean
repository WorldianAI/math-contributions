/-
  AutoPrize (autoprize.org), problem linux-net-mctp-tag-alloc-expiry-fsm
  Accepted 2026-12-31, proof id 60205, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allTagValid_mem (l : List Nat) (e : Nat) (h : allTagValid l) (hm : e ∈ l) : e < maxMctpTags := by
  induction l <;> first | grind [allTagValid] | grind (splits := 20) [allTagValid, Option.isSome]
theorem allTagValid_append (l m : List Nat) : allTagValid (l ++ m) ↔ allTagValid l ∧ allTagValid m := by
  induction l <;> first | grind [allTagValid] | grind (splits := 20) [allTagValid, Option.isSome]
theorem noDup_append (l : List Nat) (a : Nat) (h : noDup l) (h2 : a ∉ l) : noDup (l ++ [a]) := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_app (l : List Nat) (m : List Nat) (h : noDup (l ++ m)) : noDup l := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem allTagValid_cat (l m : List Nat) : allTagValid (l ++ m) ↔ allTagValid l ∧ allTagValid m := by
  induction l <;> first | grind [allTagValid] | grind (splits := 20) [allTagValid, Option.isSome]
theorem noDup_cat (l m : List Nat) : noDup (l ++ m) ↔ noDup l ∧ noDup m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem allTagValid_gp  (l : List Nat) (x : Nat) (h : allTagValid l) (hm : x ∈ l) : (x < maxMctpTags) := by
  induction l <;> first | grind [allTagValid] | grind (splits := 20) [allTagValid, Option.isSome]
theorem noDup_nap (l m : List Nat) : noDup (l ++ m) ↔ noDup l ∧ noDup m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_nfi (p : Nat → Bool) (l : List Nat) (h : noDup l) : noDup (l.filter p) := by
  induction l <;> first | grind [noDup, List.mem_filter, List.filter_cons] | grind (splits := 20) [noDup, List.mem_filter, List.filter_cons, Option.isSome]
theorem noDup_ner (x : Nat) (l : List Nat) (h : noDup l) : noDup (l.erase x) := by
  induction l <;> first | grind [noDup, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [noDup, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem noDup_nfl (k : Nat) (l : List Nat) (h : noDup l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [noDup, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [noDup, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem noDup_n_hh (l : List Nat) : (noDup l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDup]
  | cons a0 t ih => first | (simp only [noDup, List.nodup_cons, ih]; done) | grind [noDup, List.nodup_cons]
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
theorem nn (l : List Nat) : noDup l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDup]
  | cons a t ih => simp only [noDup, List.nodup_cons, ih]
theorem ph (l : List Nat) : ∀ m : List Nat, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length := by
  induction l with
  | nil => intro m _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro m n s; rw [List.nodup_cons] at n; have ha := s a (by simp)
    have q := ih (m.erase a) n.2 (fun x hx => (List.mem_erase_of_ne (fun e : x = a => n.1 (e ▸ hx))).2 (s x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem ha] at q; have := List.length_pos_of_mem ha; rw [List.length_cons]; omega
theorem fl (lo k : Nat) (l : List Nat) (n : l.Nodup) (s : ∀ x ∈ l, lo ≤ x ∧ x < lo + k) : l.length ≤ k := by
  have q := ph l (List.range' lo k) n (fun x m => List.mem_range'_1.2 (s x m)); rwa [List.length_range'] at q
theorem ff (u : List Nat) (k : Nat) : ∀ c t, findFreeTagAux u c k = some t → c ≤ t ∧ t < c + k ∧ t ∉ u := by
  induction k with
  | zero => intro c t h; cases h
  | succ k ih =>
    intro c t h; simp only [findFreeTagAux] at h; split at h
    · rename_i z; cases h; exact ⟨Nat.le_refl _, by omega, by simpa using z⟩
    · have := ih _ _ h; exact ⟨by omega, by omega, this.2.2⟩
theorem fn (u : List Nat) (k : Nat) : ∀ c, findFreeTagAux u c k = none → ∀ x, c ≤ x → x < c + k → x ∈ u := by
  induction k with
  | zero => intro c h x a b; omega
  | succ k ih =>
    intro c h x a b; simp only [findFreeTagAux] at h; split at h
    · cases h
    · rename_i z; by_cases e : x = c
      · rw [e]; simpa using z
      · exact ih _ h x (by omega) (by omega)
theorem fc (u : List Nat) (c k : Nat) (h : findFreeTagAux u c k = none) : k ≤ u.length := by
  have q := ph (List.range' c k) u List.nodup_range' (fun x m => fn u k c h x (List.mem_range'_1.1 m).1 (List.mem_range'_1.1 m).2); rwa [List.length_range'] at q
theorem fg (u : List Nat) (c k t : Nat) (n : u.Nodup) (s : ∀ x ∈ u, c ≤ x ∧ x < c + k) (h : findFreeTagAux u c k = some t) : u.length + 1 ≤ k := by
  have q := ff _ _ _ _ h; exact fl c k (t :: u) (List.nodup_cons.2 ⟨q.2.2, n⟩) (List.forall_mem_cons.2 ⟨⟨q.1, q.2.1⟩, s⟩)
theorem av (l : List Nat) : allTagValid l ↔ ∀ x ∈ l, x < maxMctpTags := by
  induction l with
  | nil => simp [allTagValid]
  | cons a t ih => simp only [allTagValid, ih, List.forall_mem_cons]
theorem al (s : MctpState) (h : ValidMctp s) : ∀ x ∈ s.preallocTags ++ s.ephemeralTags, 0 ≤ x ∧ x < 0 + 8 := by
  intro x m; have : x < 8 := (List.mem_append.1 m).elim ((av _).1 h.1 x) ((av _).1 h.2.1 x)
  omega
theorem fs (s : MctpState) (h : ValidMctp s) (l : s.preallocTags.length + s.ephemeralTags.length < maxMctpTags) : ∃ t, findFreeTag (s.preallocTags ++ s.ephemeralTags) = some t := by
  cases e : findFreeTag (s.preallocTags ++ s.ephemeralTags) with
  | some t => exact ⟨t, rfl⟩
  | none => have q := fc _ 0 8 e; rw [List.length_append] at q; have l : _ < 8 := l; omega
theorem fz (s : MctpState) (h : ValidMctp s) (l : s.preallocTags.length + s.ephemeralTags.length = maxMctpTags) : findFreeTag (s.preallocTags ++ s.ephemeralTags) = none := by
  cases e : findFreeTag (s.preallocTags ++ s.ephemeralTags) with
  | none => rfl
  | some t => have q := fg _ 0 8 t ((nn _).1 h.2.2.1) (al s h) e; rw [List.length_append] at q; have l : _ = 8 := l; omega
--nohint nn
--nohint ph
--nohint fl
--nohint ff
--nohint fn
--nohint fc
--nohint fg
--nohint av
--nohint al
--nohint fs
--nohint fz

set_option maxHeartbeats 0 in
theorem step_ok (s : MctpState) (op : MctpOp) (h : ValidMctp s) : ValidMctp (stepMctp s op) := by
  have hv0 := h
  simp only [ValidMctp] at h
  cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMctp]); (repeat' apply And.intro)))
  · omega
  · grind [maxMctpTags, allTagValid, allTagValid_mem, allTagValid_append, allTagValid_cat, allTagValid_gp]
  · grind [maxMctpTags, allTagValid, allTagValid_mem, allTagValid_append, allTagValid_cat, allTagValid_gp]
  · (simp_all [Option.isSome]; done)
  · (simp_all [Option.isSome]; done)
  · rename_i t a c; simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at c; have a : t < 8 := Nat.lt_of_not_le a
    have q := fl 0 8 (t :: (s.preallocTags ++ s.ephemeralTags)) (List.nodup_cons.2 ⟨fun m => (List.mem_append.1 m).elim c.1 c.2, (nn _).1 h.2.2.1⟩) (List.forall_mem_cons.2 ⟨⟨by omega, by omega⟩, al s h⟩)
    rw [List.length_cons, List.length_append] at q; show _ ≤ 8; rw [List.length_cons]; omega
  · grind [maxMctpTags]
  · grind [maxMctpTags, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, allTagValid_cat, allTagValid_gp]
  · rename_i e; have q := (ff _ 8 0 _ e).2.1; show _ < 8; omega
  · grind [maxMctpTags, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, allTagValid_cat, allTagValid_gp]
  · rename_i e; rw [nn, List.perm_middle.nodup_iff, List.nodup_cons]; exact ⟨(ff _ 8 0 _ e).2.2, (nn _).1 h.2.2.1⟩
  · rename_i e; have q := fg _ 0 8 _ ((nn _).1 h.2.2.1) (al s h) e; rw [List.length_append] at q; show _ ≤ 8; rw [List.length_cons]; omega
  · grind [maxMctpTags, findFreeTagAux, findFreeTag]
  · grind [allTagValid, allTagValid_append, allTagValid_cat]
  · exact (av _).2 (fun x m => (av _).1 h.2.1 x (List.mem_of_mem_erase m))
  · grind [noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [maxMctpTags]
  · grind []
  · grind [allTagValid, allTagValid_append, allTagValid_cat]
  · exact (av _).2 (fun x m => (av _).1 h.2.1 x (List.mem_of_mem_erase m))
  · grind [noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [maxMctpTags]
  · grind []
  · exact (av _).2 (fun x m => (av _).1 h.1 x (List.mem_of_mem_erase m))
  · grind [allTagValid, allTagValid_append, allTagValid_cat]
  · grind [noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [maxMctpTags]
  · grind []
theorem run_ok (ops : List MctpOp) : ∀ s, ValidMctp s → ValidMctp (runMctp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMctp (initMctp ) := by
  first | (simp [ValidMctp, initMctp, maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done) | grind [ValidMctp, initMctp, maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl] | (simp [ValidMctp, initMctp, maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; omega)
theorem reach_ok  (ops : List MctpOp) : ValidMctp (runMctp (initMctp ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMctp (initMctp ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMctp, initMctp, maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done) | grind [ValidMctp, initMctp, maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl] | (simp [ValidMctp, initMctp, maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; omega))
  · rename_i s h l; obtain ⟨t, e⟩ := fs s h l; simp only [stepMctp, e, List.length_cons]
  · rename_i s h l; obtain ⟨t, e⟩ := fs s h l; simp only [stepMctp, e, List.length_cons]
  · rename_i s h l; obtain ⟨t, e⟩ := fs s h l; simp only [stepMctp, e, List.length_cons]
  · rename_i s h l; have e := fz s h l; simp only [stepMctp, e]
  · rename_i s h l; have e := fz s h l; simp only [stepMctp, e]
  · (simp_all [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, initMctp, stepMctp, runMctp, ValidMctp, mctpWitnessOps, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (simp_all [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, initMctp, stepMctp, runMctp, ValidMctp, mctpWitnessOps, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (simp_all [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, initMctp, stepMctp, runMctp, ValidMctp, mctpWitnessOps, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · grind [ValidMctp, stepMctp, maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [ValidMctp, stepMctp, maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [ValidMctp, stepMctp, maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | rfl | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | rfl | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | rfl | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | rfl | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | rfl | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | rfl | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | rfl | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMctp]) <;> (repeat' split) <;> first | rfl | grind [maxMctpTags, noDup, allTagValid, findFreeTagAux, findFreeTag, allTagValid_mem, allTagValid_append, noDup_append, noDup_app, allTagValid_cat, noDup_cat, allTagValid_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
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
