/-
  AutoPrize (autoprize.org), problem linux-irq-genirq-disable-depth-mask-balance
  Accepted 2026-12-31, proof id 59832, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findIrq_mem (k : Nat) (l : List IrqDesc) (e : IrqDesc) (h : findIrq k l = some e) : e ∈ l ∧ e.irq = k := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem findIrq_none (k : Nat) (l : List IrqDesc) (h : findIrq k l = none) : ∀ e ∈ l, e.irq ≠ k := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem findIrq_isNone (k : Nat) (l : List IrqDesc) (h : (findIrq k l).isSome = false) : findIrq k l = none := by
  induction l <;> first | grind [findIrq, Option.isSome] | grind (splits := 20) [findIrq, Option.isSome, Option.isSome]
theorem countInProgress_findIrq_le (k : Nat) (l : List IrqDesc) (e : IrqDesc) (h : findIrq k l = some e) : ((if e.inProgress then 1 else 0)) ≤ countInProgress l := by
  induction l <;> first | grind [findIrq, countInProgress] | grind (splits := 20) [findIrq, countInProgress, Option.isSome]
theorem sumHandled_findIrq_le (k : Nat) (l : List IrqDesc) (e : IrqDesc) (h : findIrq k l = some e) : (e.handledCount) ≤ sumHandled l := by
  induction l <;> first | grind [findIrq, sumHandled] | grind (splits := 20) [findIrq, sumHandled, Option.isSome]
theorem countInProgress_append (l m : List IrqDesc) : countInProgress (l ++ m) = countInProgress l + countInProgress m := by
  induction l <;> first | grind [countInProgress] | grind (splits := 20) [countInProgress, Option.isSome]
theorem sumHandled_append (l m : List IrqDesc) : sumHandled (l ++ m) = sumHandled l + sumHandled m := by
  induction l <;> first | grind [sumHandled] | grind (splits := 20) [sumHandled, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateIrq_len_le (irq : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) : (updateIrq irq fn l).length ≤ l.length := by
  induction l <;> first | grind [updateIrq] | grind (splits := 20) [updateIrq, Option.isSome]
theorem updateIrq_len_eq (irq : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) : (updateIrq irq fn l).length = l.length := by
  induction l <;> first | grind [updateIrq] | grind (splits := 20) [updateIrq, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findIrq_gs (irq : Nat) (l : List IrqDesc) (x : IrqDesc) (h : findIrq irq l = some x) : x ∈ l ∧ (x.irq == irq) := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem findIrq_gn (irq : Nat) (l : List IrqDesc) (h : findIrq irq l = none) : ∀ x ∈ l, ¬(x.irq == irq) := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countInProgress_app_add  (l m : List IrqDesc) : countInProgress  (l ++ m) = countInProgress  l + countInProgress  m := by
  induction l <;> first | grind [countInProgress] | grind (splits := 20) [countInProgress, Option.isSome]
theorem sumHandled_app_add  (l m : List IrqDesc) : sumHandled  (l ++ m) = sumHandled  l + sumHandled  m := by
  induction l <;> first | grind [sumHandled] | grind (splits := 20) [sumHandled, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_irq_ap_id (a : IrqDesc) (l : List IrqDesc) (h : NoDupNat (l.map (·.irq))) (h2 : ∀ x ∈ l, x.irq ≠ a.irq) : NoDupNat ((l ++ [a]).map (·.irq)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateIrq_irq_s_hh (irq : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) (hf_fn : ∀ x, (fn x).irq = x.irq) : ((updateIrq irq fn l).map (·.irq)).Sublist (l.map (·.irq)) := by
  induction l with
  | nil => simp [updateIrq]
  | cons a0 t ih =>
    simp only [updateIrq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_irq_updateIrq_id (irq : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) (hf_fn : ∀ x, (fn x).irq = x.irq) (h : NoDupNat (l.map (·.irq))) : NoDupNat ((updateIrq irq fn l).map (·.irq)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateIrq_irq_s_hh irq fn l hf_fn)
theorem countInProgress_findIrq_fle  (k0 : Nat) (l0 : List IrqDesc) (e0 : IrqDesc) (h : findIrq k0 l0 = some e0) : (if e0.inProgress then 1 else 0) ≤ countInProgress l0 := by
  induction l0 with
  | nil => simp [findIrq] at h
  | cons a0 t0 ih =>
    simp only [findIrq] at h; split at h
    · cases h; simp only [countInProgress]; omega
    · have := ih h; simp only [countInProgress]; omega
theorem sumHandled_findIrq_fle  (k0 : Nat) (l0 : List IrqDesc) (e0 : IrqDesc) (h : findIrq k0 l0 = some e0) : e0.handledCount ≤ sumHandled l0 := by
  induction l0 with
  | nil => simp [findIrq] at h
  | cons a0 t0 ih =>
    simp only [findIrq] at h; split at h
    · cases h; simp only [sumHandled]; omega
    · have := ih h; simp only [sumHandled]; omega
--w140
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem fi (k : Nat) (l : List IrqDesc) : ((findIrq k l).isSome ≠ true → ∀ x ∈ l, x.irq ≠ k) ∧ ∀ d, findIrq k l = some d → d ∈ l ∧ d.irq = k := by
  induction l with
  | nil => simp [findIrq]
  | cons a t ih => simp only [findIrq]; split
                   · rename_i c; simp at c; exact ⟨by simp, fun d e => by cases e; exact ⟨by simp, c⟩⟩
                   · rename_i c; simp at c; exact ⟨fun h x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact c) (ih.1 h x), fun d e => ⟨by simp [(ih.2 d e).1], (ih.2 d e).2⟩⟩
def ct (d : IrqDesc) : Nat := if d.inProgress then 1 else 0
theorem ap (x : IrqDesc) (l : List IrqDesc) : countInProgress (l ++ [x]) = countInProgress l + ct x ∧ sumHandled (l ++ [x]) = sumHandled l + x.handledCount := by
  induction l with
  | nil => simp [countInProgress, sumHandled, ct]
  | cons a t ih => simp only [List.cons_append, countInProgress, sumHandled]; omega
theorem un (k : Nat) (f : IrqDesc → IrqDesc) (l : List IrqDesc) (h : k ∉ l.map (fun d => d.irq)) : updateIrq k f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp at h; simp only [updateIrq]; rw [if_neg (by simpa using fun e => h.1 e.symm), ih (by simpa using h.2)]
theorem uu (k : Nat) (f : IrqDesc → IrqDesc) (hf : ∀ x, (f x).irq = x.irq) (l : List IrqDesc) (hn : (l.map (fun d => d.irq)).Nodup) (d : IrqDesc) (hd : d ∈ l) (hk : d.irq = k) : (updateIrq k f l).map (fun d => d.irq) = l.map (fun d => d.irq) ∧ countInProgress (updateIrq k f l) + ct d = countInProgress l + ct (f d) ∧ sumHandled (updateIrq k f l) + d.handledCount = sumHandled l + (f d).handledCount ∧ ∀ x ∈ updateIrq k f l, x ∈ l ∨ x = f d := by
  induction l with
  | nil => simp at hd
  | cons a t ih => rw [List.map_cons, List.nodup_cons] at hn; simp only [updateIrq]; split
                   · rename_i c; simp at c; have e : d = a := by rcases List.mem_cons.1 hd with g | g
                                                                 · exact g
                                                                 · exact absurd (List.mem_map.2 ⟨d, g, hk.trans c.symm⟩) hn.1
                     subst e; rw [un k f t (by rw [← c]; exact hn.1)]; refine ⟨by simp [hf], by simp only [countInProgress, ct]; omega, by simp only [sumHandled]; omega, fun x hx => ?_⟩
                     rcases List.mem_cons.1 hx with g | g <;> simp [g]
                   · rename_i c; simp at c; obtain ⟨a1, a2, a3, a4⟩ := ih hn.2 ((List.mem_cons.1 hd).resolve_left (fun e => c (e ▸ hk)))
                     refine ⟨by simp [a1], by simp only [countInProgress]; omega, by simp only [sumHandled]; omega, fun x hx => ?_⟩
                     rcases List.mem_cons.1 hx with g | g
                     · simp [g]
                     · rcases a4 x g with r | r <;> simp [r]
def P (d : IrqDesc) : Prop := d.hwMasked = decide (0 < d.depth) ∧ (d.hasHandler = false → 0 < d.depth ∧ d.inProgress = false)
theorem v0 (s : IrqState) (k : Nat) (f : IrqDesc → IrqDesc) (d : IrqDesc) (a b c g i : Nat) (h : ValidIrq s) (e : findIrq k s.descs = some d) (hf : ∀ x, (f x).irq = x.irq) (hp : P d → P (f d)) (h1 : ct (f d) + b + s.dispatchedTotal = ct d + s.completedTotal + a) (h2 : (f d).handledCount + s.completedTotal = d.handledCount + b) : ValidIrq ⟨updateIrq k f s.descs, a, b, c, g, i⟩ := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h; have w := (fi _ _).2 _ e; obtain ⟨a1, a2, a3, a4⟩ := uu k f hf _ ((ndi _).1 b1) d w.1 w.2
  have q : ∀ x ∈ updateIrq k f s.descs, P x := fun x hx => (a4 x hx).elim (fun g => ⟨b2 x g, b3 x g⟩) (fun g => by rw [g]; exact hp ⟨b2 d w.1, b3 d w.1⟩)
  exact ⟨by dsimp only; rw [a1]; exact b1, fun x hx => (q x hx).1, fun x hx => (q x hx).2, by dsimp only; omega, by dsimp only; omega⟩
theorem step_ok (s : IrqState) (op : IrqOp) (h : ValidIrq s) : ValidIrq (stepIrq s op) := by
  cases op with
  | allocIrq k => simp only [stepIrq]; split
                  · exact h
                  · rename_i c; obtain ⟨b1, b2, b3, b4, b5⟩ := h; have q := (fi _ _).1 c; have r := ap ⟨k, false, 1, true, false, false, 0⟩ s.descs; simp [ct] at r
                    refine ⟨(ndi _).2 ?_, fun x hx => ?_, fun x hx => ?_, by dsimp only; omega, by dsimp only; omega⟩
                    · rw [List.map_append]; refine List.nodup_append.2 ⟨(ndi _).1 b1, by simp, fun x hx y hy e => ?_⟩
                      obtain ⟨z, z1, z2⟩ := List.mem_map.1 hx; simp at hy; exact q z z1 (z2.trans (e.trans hy))
                    · rcases List.mem_append.1 hx with g | g
                      · exact b2 x g
                      · simp at g; rw [g]; rfl
                    · rcases List.mem_append.1 hx with g | g
                      · exact b3 x g
                      · simp at g; rw [g]; simp
  | requestIrq k => simp only [stepIrq]; (repeat' split) <;> first | exact h | skip
                    refine v0 s k _ _ _ _ _ _ _ h (by assumption) ?_ ?_ ?_ ?_
                    · intro x; rfl
                    · intro p; exact ⟨rfl, fun g => (by cases g)⟩
                    · first | (simp only [ct]; done) | (simp only [ct]; omega)
                    · first | (dsimp only; done) | (dsimp only; omega)
  | disableIrq k => simp only [stepIrq]; (repeat' split) <;> first | exact h | skip
                    refine v0 s k _ _ _ _ _ _ _ h (by assumption) ?_ ?_ ?_ ?_
                    · intro x; rfl
                    · intro p; exact ⟨by simp, fun g => ⟨Nat.succ_pos _, (p.2 g).2⟩⟩
                    · first | (simp only [ct]; done) | (simp only [ct]; omega)
                    · first | (dsimp only; done) | (dsimp only; omega)
  | enableIrq k => simp only [stepIrq]; split
                   · exact h
                   · rename_i d e; split
                     · exact h
                     · rename_i c; split
                       · exact h
                       · refine v0 s k _ d _ _ _ _ _ h e ?_ ?_ ?_ ?_
                         · intro x; rfl
                         · intro p; refine ⟨rfl, fun g => ?_⟩; dsimp only at g; simp [g] at c
                         · simp only [ct]; split
                           · rename_i z; simp at z; simp [z]; omega
                           · omega
                         · first | (dsimp only; done) | (dsimp only; omega)
  | triggerIrq k => simp only [stepIrq]; split
                    · exact h
                    · rename_i d e; split
                      · exact h
                      · rename_i c; split
                        · refine v0 s k _ d _ _ _ _ _ h e ?_ ?_ ?_ ?_
                          · intro x; rfl
                          · exact id
                          · first | (simp only [ct]; done) | (simp only [ct]; omega)
                          · first | (dsimp only; done) | (dsimp only; omega)
                        · rename_i z; simp at z; refine v0 s k _ d _ _ _ _ _ h e ?_ ?_ ?_ ?_
                          · intro x; rfl
                          · intro p; refine ⟨p.1, fun g => ?_⟩; dsimp only at g; simp [g] at c
                          · simp [ct, z]; omega
                          · first | (dsimp only; done) | (dsimp only; omega)
  | finishIrq k => simp only [stepIrq]; split
                   · exact h
                   · rename_i d e; split
                     · exact h
                     · rename_i c; simp at c; refine v0 s k _ d _ _ _ _ _ h e ?_ ?_ ?_ ?_
                       · intro x; rfl
                       · intro p; exact ⟨p.1, fun g => ⟨(p.2 g).1, rfl⟩⟩
                       · simp [ct, c]; omega
                       · first | (dsimp only; done) | (dsimp only; omega)
  | freeIrq k => simp only [stepIrq]; split
                 · exact h
                 · rename_i d e; split
                   · exact h
                   · rename_i c; simp at c; refine v0 s k _ d _ _ _ _ _ h e ?_ ?_ ?_ ?_
                     · intro x; rfl
                     · intro p; exact ⟨by simp, fun _ => ⟨Nat.succ_pos _, c.2⟩⟩
                     · first | (simp only [ct]; done) | (simp only [ct]; omega)
                     · first | (dsimp only; done) | (dsimp only; omega)

--nohint ndi
--nohint fi
--nohint ap
--nohint un
--nohint uu
--nohint v0
--nohint step_ok


theorem run_ok (ops : List IrqOp) : ∀ s, ValidIrq s → ValidIrq (runIrq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIrq (initIrq ) := by
  first | (simp [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]; done) | grind [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle] | (simp [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]; omega)
theorem reach_ok  (ops : List IrqOp) : ValidIrq (runIrq (initIrq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIrq (initIrq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]; done) | grind [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle] | (simp [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]; omega))
  · (simp_all [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]; done)
  · (simp_all [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]; done)
  · (simp_all [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]; done)
  · (simp_all [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]; done)
  · (simp_all [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]; done)
  · (simp_all [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findIrq, updateIrq, countInProgress, sumHandled, findIrq_mem, findIrq_none, findIrq_isNone, countInProgress_findIrq_le, sumHandled_findIrq_le, countInProgress_append, sumHandled_append, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countInProgress_app_add, sumHandled_app_add, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, countInProgress_findIrq_fle, sumHandled_findIrq_fle]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
