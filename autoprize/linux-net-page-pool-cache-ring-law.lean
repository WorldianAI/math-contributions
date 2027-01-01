/-
  AutoPrize (autoprize.org), problem linux-net-page-pool-cache-ring-law
  Accepted 2026-12-31, proof id 59835, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removePageId_mem (k : Nat) (l : List PpPage) (x : PpPage) (h : x ∈ removePageId k l) : x ∈ l := by
  induction l <;> first | grind [removePageId] | grind (splits := 20) [removePageId, Option.isSome]
theorem noDupNat_append (l : List Nat) (a : Nat) (h : noDupNat l) (h2 : a ∉ l) : noDupNat (l ++ [a]) := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem noDupNat_app (l : List Nat) (m : List Nat) (h : noDupNat (l ++ m)) : noDupNat l := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem hasPageId_ex_id (k : Nat) (l : List PpPage) : hasPageId k l = true ↔ ∃ e ∈ l, e.id = k := by
  induction l <;> first | grind [hasPageId] | grind (splits := 20) [hasPageId, Option.isSome]
theorem hasPageId_gx (pid : Nat) (l : List PpPage) : hasPageId pid l = true ↔ ∃ x ∈ l, ((x.id == pid)) := by
  induction l <;> first | grind [hasPageId] | grind (splits := 20) [hasPageId, Option.isSome]
theorem removePageId_gm (pid : Nat) (l : List PpPage) (x : PpPage) (h : x ∈ removePageId pid l) : x ∈ l := by
  induction l <;> first | grind [removePageId] | grind (splits := 20) [removePageId, Option.isSome]
theorem removePageId_gk (pid : Nat) (l : List PpPage) (x : PpPage) (h : x ∈ l) (hc : ¬(x.id == pid)) : x ∈ removePageId pid l := by
  induction l <;> first | grind [removePageId] | grind (splits := 20) [removePageId, Option.isSome]
theorem noDupNat_nap (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem noDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : noDupNat l) : noDupNat (l.filter p) := by
  induction l <;> first | grind [noDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [noDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem noDupNat_ner (x : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (l.erase x) := by
  induction l <;> first | grind [noDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [noDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem noDupNat_nfl (k : Nat) (l : List Nat) (h : noDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [noDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [noDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem hasPageId_app_or (pid : Nat) (l m : List PpPage) : hasPageId pid (l ++ m) = (hasPageId pid l || hasPageId pid m) := by
  induction l <;> first | grind [hasPageId] | grind (splits := 20) [hasPageId, Option.isSome]
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih]; done) | grind [noDupNat, List.nodup_cons]
--w143
theorem ndi (l : List Nat) : noDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem rp (k : Nat) (l : List PpPage) (h : hasPageId k l = true) : (l.map (·.id)).Perm (k :: (removePageId k l).map (·.id)) ∧ l.length = (removePageId k l).length + 1 := by
  induction l with
  | nil => simp [hasPageId] at h
  | cons a t ih => simp only [hasPageId, Bool.or_eq_true, beq_iff_eq] at h; simp only [removePageId]; split
                   · rename_i c; simp at c; subst c; exact ⟨List.Perm.refl _, rfl⟩
                   · rename_i c; simp at c; have q := ih (h.resolve_left c); exact ⟨(q.1.cons a.id).trans (List.Perm.swap _ _ _), by simp [q.2]⟩
theorem fd (s : PagePoolState) (h : ValidPagePool s) : ValidPagePool (finishIfDrained s) := by
  unfold finishIfDrained; split
  · rename_i c; simp at c; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h; simp [c] at b1
    exact ⟨by simp [c, b1], b2, b3, b4, b5, b6, b7, b8, b9, fun _ => ⟨c.1.1.1, c.1.1.2, c.1.2, c.2, b1.symm⟩⟩
  · exact h
theorem lv (s : PagePoolState) : liveIds s = s.inflight.map (·.id) ++ (s.cached.map (·.id) ++ s.ring.map (·.id)) := by simp [liveIds]
theorem rl (s : PagePoolState) (k : Nat) (h : ValidPagePool s) (c : hasPageId k s.inflight = true) : ValidPagePool (finishIfDrained { s with inflight := removePageId k s.inflight, allocated := s.allocated - 1, released := s.released + 1 }) := by
  refine fd _ ?_; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h; have q := rp _ _ c
  have p : (liveIds s).Perm (k :: ((removePageId k s.inflight).map (·.id) ++ (s.cached.map (·.id) ++ s.ring.map (·.id)))) := by rw [lv]; exact q.1.append_right _
  refine ⟨by dsimp only; omega, by dsimp only; omega, b3, b4, (ndi _).2 ?_, fun x hx => b6 x (p.symm.subset ?_), b7, b8, b9, fun g => ?_⟩
  · rw [lv]; exact (List.nodup_cons.1 (p.nodup_iff.1 ((ndi _).1 b5))).2
  · rw [lv] at hx; exact List.mem_cons_of_mem _ hx
  · have := (b10 g).2.1; rw [this] at q; simp at q
theorem mv (s t : PagePoolState) (h : ValidPagePool s) (p : (liveIds t).Perm (liveIds s)) (h1 : t.inflight.length + t.cached.length + t.ring.length = s.inflight.length + s.cached.length + s.ring.length) (h2 : t.allocated = s.allocated) (h3 : t.released = s.released) (h4 : t.nextId = s.nextId) (h5 : t.cached.length ≤ t.cacheCap) (h6 : t.ring.length ≤ t.ringCap) (h7 : ∀ p, p ∈ t.cached → p.dmaSynced = true) (h8 : ∀ p, p ∈ t.ring → p.dmaSynced = true) (h9 : t.destroying = false) (h0 : t.destroyed = false) : ValidPagePool t := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h
  exact ⟨by omega, by omega, h5, h6, (ndi _).2 (p.nodup_iff.2 ((ndi _).1 b5)), fun x hx => by rw [h4]; exact b6 x (p.subset hx), h7, h8, fun g => absurd (g.symm.trans h9) (by simp), fun g => absurd (g.symm.trans h0) (by simp)⟩
theorem step_ok (s : PagePoolState) (op : PpOp) (h : ValidPagePool s) : ValidPagePool (stepPP s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h
  have dd : s.destroying ≠ true → s.destroying = false ∧ s.destroyed = false := fun c => ⟨by simpa using c, by cases w : s.destroyed with
    | false => rfl
    | true => exact absurd (b10 w).1 c⟩
  cases op with
  | allocPage => simp only [stepPP]; split
                 · exact hh
                 · rename_i c; have d := dd c; split
                   · rename_i p r e; rw [e] at b7 b3; refine mv s _ hh ?_ (by simp [e]; omega) rfl rfl rfl (by simp at b3 ⊢; omega) b4 (fun x hx => b7 x (by simp [hx])) b8 d.1 d.2
                     simp only [lv, e, List.map_cons]; exact List.perm_middle.symm
                   · rename_i e; split
                     · rename_i p r g; rw [g] at b8 b4; refine mv s _ hh ?_ (by simp [e, g]; omega) rfl rfl rfl b3 (by simp at b4 ⊢; omega) b7 (fun x hx => b8 x (by simp [hx])) d.1 d.2
                       simp only [lv, e, g, List.map_cons, List.map_nil, List.nil_append]; exact List.perm_middle.symm
                     · rename_i g; have L : ∀ x, liveIds { s with inflight := { id := s.nextId, dmaSynced := false } :: s.inflight, allocated := s.allocated + 1, nextId := s.nextId + 1 } = x → x = s.nextId :: liveIds s := fun x hx => by rw [← hx, lv, lv]; rfl
                       refine ⟨by simp only [List.length_cons]; omega, by dsimp only; omega, b3, b4, ?_, fun x hx => ?_, b7, b8, b9, fun g => ?_⟩
                       · rw [L _ rfl]; exact ⟨fun hx => Nat.lt_irrefl _ (b6 _ hx), b5⟩
                       · rw [L _ rfl] at hx; dsimp only; rcases List.mem_cons.1 hx with z | z
                         · omega
                         · have := b6 x z; omega
                       · exact absurd (g.symm.trans d.2) (by simp)
  | recycleDirect k => simp only [stepPP]; split
                       · exact hh
                       · rename_i c; simp at c; have q := rp _ _ c; split
                         · rename_i d; simp at d; have e := dd (by simp [d.1]); refine mv s _ hh ?_ (by simp only [List.length_cons]; omega) rfl rfl rfl d.2 b4 (fun x hx => ?_) b8 e.1 e.2
                           · simp only [lv, List.map_cons]; exact List.perm_middle.trans (q.1.symm.append_right _)
                           · rcases List.mem_cons.1 hx with g | g
                             · rw [g]
                             · exact b7 x g
                         · split
                           · rename_i d; simp at d; have e := dd (by simp [d.1]); refine mv s _ hh ?_ (by simp only [List.length_cons]; omega) rfl rfl rfl b3 d.2 b7 (fun x hx => ?_) e.1 e.2
                             · simp only [lv, List.map_cons]; rw [← List.append_assoc]; refine List.perm_middle.trans ?_; rw [List.append_assoc]; exact q.1.symm.append_right _
                             · rcases List.mem_cons.1 hx with g | g
                               · rw [g]
                               · exact b8 x g
                           · exact rl s k hh c
  | recycleRing k => simp only [stepPP]; split
                     · exact hh
                     · rename_i c; simp at c; have q := rp _ _ c; split
                       · rename_i d; simp at d; have e := dd (by simp [d.1]); refine mv s _ hh ?_ (by simp only [List.length_cons]; omega) rfl rfl rfl b3 d.2 b7 (fun x hx => ?_) e.1 e.2
                         · simp only [lv, List.map_cons]; rw [← List.append_assoc]; refine List.perm_middle.trans ?_; rw [List.append_assoc]; exact q.1.symm.append_right _
                         · rcases List.mem_cons.1 hx with g | g
                           · rw [g]
                           · exact b8 x g
                       · exact rl s k hh c
  | destroy => simp only [stepPP]; split
               · exact hh
               · rename_i c; have d := dd c; refine fd _ ⟨by simp; omega, by dsimp only; omega, by simp, by simp, (ndi _).2 ?_, fun x hx => b6 x ?_, by simp, by simp, fun _ => ⟨rfl, rfl⟩, fun g => absurd (g.symm.trans d.2) (by simp)⟩
                 · have := (ndi _).1 b5; rw [lv] at this ⊢; simp only [List.map_nil, List.append_nil]; exact (List.nodup_append.1 this).1
                 · rw [lv] at hx ⊢; simp only [List.map_nil, List.append_nil] at hx; exact List.mem_append_left _ hx

--nohint ndi
--nohint rp
--nohint fd
--nohint lv
--nohint rl
--nohint mv
--nohint step_ok


theorem run_ok (ops : List PpOp) : ∀ s, ValidPagePool s → ValidPagePool (runPP s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cacheCap ringCap : Nat) : ValidPagePool (initPagePool cacheCap ringCap) := by
  first | (simp [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; done) | grind [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or] | (simp [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; omega)
theorem reach_ok (cacheCap ringCap : Nat) (ops : List PpOp) : ValidPagePool (runPP (initPagePool cacheCap ringCap) ops) := run_ok ops _ (init_ok cacheCap ringCap)
grind_pattern reach_ok => runPP (initPagePool cacheCap ringCap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; done) | grind [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or] | (simp [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; omega))
  · (have hr := step_ok _ ‹_› ‹_›; grind [ValidPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or])
  · grind [ValidPagePool, stepPP, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]
  · grind [ValidPagePool, stepPP, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]
  · grind [ValidPagePool, stepPP, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]
  · grind [ValidPagePool, stepPP, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]
  · grind [ValidPagePool, stepPP, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]
  · grind [ValidPagePool, stepPP, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]
  · (simp_all [hasPageId, removePageId, initPagePool, finishIfDrained, stepPP, runPP, noDupNat, liveIds, ValidPagePool, wPpOps, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; done)
  · grind [ValidPagePool, stepPP, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]
  · (with_reducible apply run_ok; first | (simp [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; done) | grind [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or] | (simp [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; done) | grind [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or] | (simp [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; done) | grind [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or] | (simp [ValidPagePool, initPagePool, hasPageId, removePageId, finishIfDrained, noDupNat, liveIds, removePageId_mem, noDupNat_append, noDupNat_app, noDupNat_cat, hasPageId_ex_id, hasPageId_gx, removePageId_gm, removePageId_gk, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, hasPageId_app_or]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
