/-
  AutoPrize (autoprize.org), problem linux-bpf-offload-stub-uaf-verifier-law
  Accepted 2026-12-31, proof id 60185, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findProg_mem (k : Nat) (l : List OffloadProg) (e : OffloadProg) (h : findProg k l = some e) : e ∈ l ∧ e.progId = k := by
  induction l <;> first | grind [findProg] | grind (splits := 20) [findProg, Option.isSome]
theorem findProg_none (k : Nat) (l : List OffloadProg) (h : findProg k l = none) : ∀ e ∈ l, e.progId ≠ k := by
  induction l <;> first | grind [findProg] | grind (splits := 20) [findProg, Option.isSome]
theorem findProg_isNone (k : Nat) (l : List OffloadProg) (h : (findProg k l).isSome = false) : findProg k l = none := by
  induction l <;> first | grind [findProg, Option.isSome] | grind (splits := 20) [findProg, Option.isSome, Option.isSome]
theorem noDupProgIds_append (l : List Nat) (a : Nat) (h : noDupProgIds l) (h2 : a ∉ l) : noDupProgIds (l ++ [a]) := by
  induction l <;> first | grind [noDupProgIds] | grind (splits := 20) [noDupProgIds, Option.isSome]
theorem noDupProgIds_app (l : List Nat) (m : List Nat) (h : noDupProgIds (l ++ m)) : noDupProgIds l := by
  induction l <;> first | grind [noDupProgIds] | grind (splits := 20) [noDupProgIds, Option.isSome]
theorem noDupProgIds_cat (l m : List Nat) : noDupProgIds (l ++ m) ↔ noDupProgIds l ∧ noDupProgIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupProgIds] | grind (splits := 20) [noDupProgIds, Option.isSome]
theorem findProg_gs (pid : Nat) (l : List OffloadProg) (x : OffloadProg) (h : findProg pid l = some x) : x ∈ l ∧ (x.progId == pid) := by
  induction l <;> first | grind [findProg] | grind (splits := 20) [findProg, Option.isSome]
theorem findProg_gn (pid : Nat) (l : List OffloadProg) (h : findProg pid l = none) : ∀ x ∈ l, ¬(x.progId == pid) := by
  induction l <;> first | grind [findProg] | grind (splits := 20) [findProg, Option.isSome]
theorem noDupProgIds_nap (l m : List Nat) : noDupProgIds (l ++ m) ↔ noDupProgIds l ∧ noDupProgIds m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [noDupProgIds] | grind (splits := 20) [noDupProgIds, Option.isSome]
theorem noDupProgIds_nfi (p : Nat → Bool) (l : List Nat) (h : noDupProgIds l) : noDupProgIds (l.filter p) := by
  induction l <;> first | grind [noDupProgIds, List.mem_filter, List.filter_cons] | grind (splits := 20) [noDupProgIds, List.mem_filter, List.filter_cons, Option.isSome]
theorem noDupProgIds_ner (x : Nat) (l : List Nat) (h : noDupProgIds l) : noDupProgIds (l.erase x) := by
  induction l <;> first | grind [noDupProgIds, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [noDupProgIds, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem noDupProgIds_nfl (k : Nat) (l : List Nat) (h : noDupProgIds l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [noDupProgIds, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [noDupProgIds, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem noDupProgIds_n_hh (l : List Nat) : (noDupProgIds l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupProgIds]
  | cons a0 t ih => first | (simp only [noDupProgIds, List.nodup_cons, ih]; done) | grind [noDupProgIds, List.nodup_cons]
theorem noDupProgIds_progId_ap_id (a : OffloadProg) (l : List OffloadProg) (h : noDupProgIds (l.map (·.progId))) (h2 : ∀ x ∈ l, x.progId ≠ a.progId) : noDupProgIds ((l ++ [a]).map (·.progId)) := by
  rw [noDupProgIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem noDupProgIds_OffloadProg_progId_uq_hh (l : List OffloadProg) (hn : noDupProgIds (l.map (·.progId))) (x y : OffloadProg) (hx : x ∈ l) (hy : y ∈ l) (e : x.progId = y.progId) : x = y := by
  rw [noDupProgIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupProgIds_OffloadProg_progId_ax_hh (l : List OffloadProg) (a : OffloadProg) (hn : noDupProgIds (l.map (·.progId))) (h : ∀ y ∈ l, y.progId ≠ a.progId) : noDupProgIds ((l ++ [a]).map (·.progId)) := by
  rw [noDupProgIds_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem findProg_pk_hh (pid0 : Nat) (l : List OffloadProg) (e : OffloadProg) (h : findProg pid0 l = some e) : e ∈ l ∧ (e.progId == pid0) := by
  induction l generalizing e with
  | nil => simp [findProg] at h
  | cons a0 t ih => first | grind [findProg] | (simp only [findProg] at h; (repeat' split at h) <;> grind)
grind_pattern findProg_pk_hh => findProg pid0 l, some e
theorem findProg_pk (pid0 : Nat) (l : List OffloadProg) (e : OffloadProg) (h : findProg pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findProg] at h
  | cons a0 t ih => first | grind [findProg] | (simp only [findProg] at h; (repeat' split at h) <;> grind)
--auto
--inv V2
def V2 (s : OffloadState) : Prop := ValidOffload s ∧ ∀ k, s.verifierOwner = some k → k < s.nextProgId
theorem v2 (s : OffloadState) (h : V2 s) : ValidOffload s := h.1
def PV (L : List Nat) (O : Option Nat) (N : Nat) (p : OffloadProg) : Prop := p.progId < N ∧ (p.phase = .active → ∃ d, p.boundDev = some d ∧ p.dispatch = .hwOffload d ∧ d ∈ L) ∧ (p.phase = .destroyed → p.boundDev = none ∧ p.dispatch = .stubNoop ∧ p.verifierOpsHeld = false) ∧ (p.verifierOpsHeld = true ↔ O = some p.progId)
theorem mk (s : OffloadState) (h : ValidOffload s) (G : OffloadProg → OffloadProg) (L : List Nat) (O : Option Nat) (N : Nat) (hG : ∀ x, (G x).progId = x.progId) (hb : ∀ p ∈ s.progs, PV L O N (G p)) (hk : ∀ k, O = some k → k < N) : V2 ⟨L, s.progs.map G, O, N⟩ := by
  refine ⟨⟨?_, fun p m => ?_⟩, hk⟩
  · have e : (s.progs.map G).map (·.progId) = s.progs.map (·.progId) := by rw [List.map_map]; exact List.map_congr_left (fun x _ => hG x)
    show noDupProgIds ((s.progs.map G).map (·.progId)); rw [e]; exact h.1
  · obtain ⟨x, x1, x2⟩ := List.mem_map.1 m; subst x2; exact hb x x1
theorem fu (l : List OffloadProg) (n : noDupProgIds (l.map (·.progId))) (x : OffloadProg) (m : x ∈ l) : findProg x.progId l = some x := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    simp only [findProg]; rcases List.mem_cons.1 m with g | g
    · rw [g, if_pos (by simp)]
    · rw [if_neg (by simp only [beq_iff_eq]; exact fun e => n.1 (List.mem_map.2 ⟨x, g, e.symm⟩))]; exact ih n.2 g
theorem fm (k : Nat) (l : List OffloadProg) (p : OffloadProg) (h : findProg k l = some p) : p ∈ l ∧ p.progId = k := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findProg] at h; split at h
    · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem nu (s : OffloadState) (h : V2 s) (C : OffloadProg → Bool) (L : List Nat) (O : Option Nat) (a : ∀ x ∈ s.progs, C x = true → O ≠ some x.progId) (b : ∀ x ∈ s.progs, ¬ C x = true → (O = some x.progId ↔ s.verifierOwner = some x.progId)) (c : ∀ k, O = some k → s.verifierOwner = some k) (d : ∀ x ∈ s.progs, ¬ C x = true → ∀ e, x.boundDev = some e → e ∈ s.liveDevs → e ∈ L) : V2 ⟨L, s.progs.map (fun x => if C x then neutralizeProg x else x), O, s.nextProgId⟩ := by
  refine mk s h.1 _ _ _ _ (by intro x; (try dsimp only); split <;> rfl) (fun x m => ?_) (fun k q => h.2 k (c k q)); have w := h.1.2 x m; (try dsimp only); split
  · rename_i q; exact ⟨w.1, fun z => (by cases z), fun _ => ⟨rfl, rfl, rfl⟩, fun z => (by cases z), fun z => absurd z (a x m q)⟩
  · rename_i q; refine ⟨w.1, fun z => ?_, w.2.2.1, w.2.2.2.trans (b x m q).symm⟩; obtain ⟨e, e1, e2, e3⟩ := w.2.1 z; exact ⟨e, e1, e2, d x m q e e1 e3⟩
theorem step_ok (s : OffloadState) (op : OffloadOp) (h : V2 s) : V2 (stepOffload s op) := by
  cases op with
  | registerDev k =>
    simp only [stepOffload]; split
    · exact h
    · refine ⟨⟨h.1.1, fun p m => ?_⟩, h.2⟩; have w := h.1.2 p m; exact ⟨w.1, fun z => by obtain ⟨e, e1, e2, e3⟩ := w.2.1 z; exact ⟨e, e1, e2, List.mem_cons_of_mem _ e3⟩, w.2.2⟩
  | bindProg k =>
    simp only [stepOffload]; split
    · rename_i c; refine ⟨⟨⟨fun m => ?_, h.1.1⟩, List.forall_mem_cons.2 ⟨⟨Nat.lt_succ_self _, fun _ => ⟨k, rfl, rfl, c⟩, fun z => (by cases z), fun z => (by cases z), fun z => ?_⟩, fun p m => ?_⟩⟩, fun k q => Nat.lt_succ_of_lt (h.2 k q)⟩
      · obtain ⟨x, x1, x2⟩ := List.mem_map.1 m; have x3 := (h.1.2 x x1).1; have x4 : x.progId = s.nextProgId := x2; omega
      · exact absurd (h.2 _ z) (Nat.lt_irrefl _)
      · have w := h.1.2 p m; exact ⟨Nat.lt_succ_of_lt w.1, w.2⟩
    · exact h
  | acquireVerifierOps k =>
    simp only [stepOffload]; split
    · rename_i p e1 e2; split
      · rename_i c; have f := fm _ _ _ e2
        have ph : ¬ p.phase = .destroyed := fun q => absurd c (by rw [q]; decide)
        refine mk s h.1 (fun x => if x.progId == k then { x with verifierOpsHeld := true } else x) s.liveDevs (some k) s.nextProgId (by intro x; (try dsimp only); split <;> rfl) (fun x m => ?_) (fun j q => by cases q; rw [← f.2]; exact (h.1.2 p f.1).1)
        have w := h.1.2 x m; (try dsimp only); split
        · rename_i q; have q : x.progId = k := by simpa using q
          have u := fu _ h.1.1 x m; rw [q, e2] at u; cases u; exact ⟨w.1, w.2.1, fun z => absurd z ph, fun _ => congrArg some q.symm, fun _ => rfl⟩
        · rename_i q; have q : x.progId ≠ k := by simpa using q
          refine ⟨w.1, w.2.1, w.2.2.1, fun z => ?_, fun z => absurd (Option.some.inj z).symm q⟩; have := w.2.2.2.1 z; rw [e1] at this; cases this
      · exact h
    · exact h
  | releaseVerifierOps k =>
    simp only [stepOffload]; split
    · rename_i c; have c : s.verifierOwner = some k := by simpa using c
      refine mk s h.1 (fun x => if x.progId == k then { x with verifierOpsHeld := false } else x) s.liveDevs none s.nextProgId (by intro x; (try dsimp only); split <;> rfl) (fun x m => ?_) (fun j q => by cases q)
      have w := h.1.2 x m; (try dsimp only); split
      · exact ⟨w.1, w.2.1, fun z => ⟨(w.2.2.1 z).1, (w.2.2.1 z).2.1, rfl⟩, fun z => (by cases z), fun z => (by cases z)⟩
      · rename_i q; have q : x.progId ≠ k := by simpa using q
        refine ⟨w.1, w.2.1, w.2.2.1, fun z => ?_, fun z => (by cases z)⟩; have := w.2.2.2.1 z; rw [c] at this; exact absurd (Option.some.inj this).symm q
    · exact h
  | unregisterDev k =>
    simp only [stepOffload]; refine nu s h (fun x => x.boundDev == some k) _ _ (fun x m c => ?_) (fun x m c => ?_) (fun j => ?_) (fun x m c e e1 e2 => ?_)
    · have c : x.boundDev = some k := by simpa using c
      split
      · intro z; cases z
      · split
        · rename_i e; split
          · intro z; cases z
          · rename_i q; intro z; rw [Option.some.inj z, fu _ h.1.1 x m] at e; cases e; exact q (by rw [c]; simp)
        · intro z; cases z
    · have c : ¬ x.boundDev = some k := by simpa using c
      split
      · rename_i e; rw [e]
      · rename_i j e; rw [e]; split
        · rename_i f; split
          · rename_i q; refine ⟨fun z => (by cases z), fun z => ?_⟩; rw [Option.some.inj z, fu _ h.1.1 x m] at f; cases f; exact absurd (by simpa using q) c
          · exact Iff.rfl
        · rename_i f; refine ⟨fun z => (by cases z), fun z => ?_⟩; rw [Option.some.inj z, fu _ h.1.1 x m] at f; cases f
    · split
      · intro z; cases z
      · rename_i e; rw [e]; split
        · split
          · intro z; cases z
          · exact id
        · intro z; cases z
    · refine List.mem_filter.2 ⟨e2, ?_⟩; simp only [bne_iff_ne]; intro z; exact c (by (try dsimp only); rw [e1, z]; simp)
  | destroyProg k =>
    simp only [stepOffload]; refine nu s h (fun x => x.progId == k) _ _ (fun x m c => ?_) (fun x m c => ?_) (fun j => ?_) (fun x m c e e1 e2 => e2)
    · have c : x.progId = k := by simpa using c
      rw [c]; split
      · intro z; cases z
      · rename_i q; intro z; exact q (by rw [z]; simp)
    · have c : ¬ x.progId = k := by simpa using c
      split
      · rename_i q; have q : s.verifierOwner = some k := by simpa using q
        rw [q]; exact ⟨fun z => (by cases z), fun z => absurd (Option.some.inj z).symm c⟩
      · exact Iff.rfl
    · split
      · intro z; cases z
      · exact id
theorem ii : V2 initOffload := ⟨⟨trivial, fun p m => (by cases m)⟩, fun k z => (by cases z)⟩
theorem rr (ops : List OffloadOp) : ∀ s, V2 s → V2 (runOffload s ops) := by
  induction ops with
  | nil => exact fun s h => h
  | cons a t ih => exact fun s h => ih _ (step_ok s a h)
--nohint mk
--nohint nu
--nohint fu
--nohint fm
--nohint V2
--nohint v2
--nohint PV
--nohint mk
--nohint fu
--nohint fm
--nohint nu



theorem run_ok (ops : List OffloadOp) : ∀ s, V2 s → V2 (runOffload s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : V2 (initOffload ) := by
  first | (simp [V2, initOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; done) | grind [V2, initOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr] | (simp [V2, initOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; omega)
theorem reach_ok  (ops : List OffloadOp) : V2 (runOffload (initOffload ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runOffload (initOffload ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · exact (((rr _ _ ii).1.2 _ (by assumption)).2.2.1 (by assumption)).1
  · exact (((rr _ _ ii).1.2 _ (by assumption)).2.2.1 (by assumption)).2.1
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · (simp_all [noDupProgIds, findProg, initOffload, neutralizeProg, stepOffload, runOffload, ValidOffload, wOffloadOps, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; done)
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · rename_i s k p h m z; simp only [stepOffload] at m; obtain ⟨x, x1, x2⟩ := List.mem_map.1 m; have w := h.2 x x1; split at x2
    · subst x2; cases z
    · rename_i c; subst x2; cases q : x.phase with
      | active => obtain ⟨e, e1, e2, _⟩ := w.2.1 q; rw [e2] at z; cases z; exact c (by rw [e1]; simp)
      | destroyed => rw [(w.2.2.1 q).2.1] at z; cases z
  · rename_i s op p h m d; have w := (h.2 p m).2.2.1 d
    cases op <;> simp only [stepOffload] <;> (repeat' split) <;> first
      | exact ⟨p, m, rfl, d, w.2.1, w.1⟩
      | exact ⟨p, List.mem_cons_of_mem _ m, rfl, d, w.2.1, w.1⟩
      | (refine ⟨_, List.mem_map_of_mem m, ?_⟩; (try dsimp only); split <;> first | exact ⟨rfl, d, w.2.1, w.1⟩ | exact ⟨rfl, rfl, rfl, rfl⟩)
  · (simp_all [noDupProgIds, findProg, initOffload, neutralizeProg, stepOffload, runOffload, ValidOffload, wOffloadOps, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; done)
  · (simp_all [noDupProgIds, findProg, initOffload, neutralizeProg, stepOffload, runOffload, ValidOffload, wOffloadOps, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; done)
  · (simp_all [noDupProgIds, findProg, initOffload, neutralizeProg, stepOffload, runOffload, ValidOffload, wOffloadOps, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; done)
  · (simp_all [noDupProgIds, findProg, initOffload, neutralizeProg, stepOffload, runOffload, ValidOffload, wOffloadOps, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; done)
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (simp_all [noDupProgIds, findProg, initOffload, neutralizeProg, stepOffload, runOffload, ValidOffload, wOffloadOps, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; done)
  · (simp_all [noDupProgIds, findProg, initOffload, neutralizeProg, stepOffload, runOffload, ValidOffload, wOffloadOps, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; done)
  · (simp_all [noDupProgIds, findProg, initOffload, neutralizeProg, stepOffload, runOffload, ValidOffload, wOffloadOps, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; done)
  · (simp_all [noDupProgIds, findProg, initOffload, neutralizeProg, stepOffload, runOffload, ValidOffload, wOffloadOps, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]; done)
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · grind [V2, stepOffload, noDupProgIds, findProg, neutralizeProg, ValidOffload, findProg_mem, findProg_none, findProg_isNone, noDupProgIds_append, noDupProgIds_app, noDupProgIds_cat, findProg_gs, findProg_gn, noDupProgIds_nap, noDupProgIds_nfi, noDupProgIds_ner, noDupProgIds_nfl, noDupProgIds_progId_ap_id, findProg_pk, ii, rr]
  · decide +kernel
