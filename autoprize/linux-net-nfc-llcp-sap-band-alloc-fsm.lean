/-
  AutoPrize (autoprize.org), problem linux-net-nfc-llcp-sap-band-alloc-fsm
  Accepted 2026-12-31, proof id 60206, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem noDup_append (l : List Nat) (a : Nat) (h : noDup l) (h2 : a ∉ l) : noDup (l ++ [a]) := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_app (l : List Nat) (m : List Nat) (h : noDup (l ++ m)) : noDup l := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_cat (l m : List Nat) : noDup (l ++ m) ↔ noDup l ∧ noDup m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem allInRange_gp (lo hi : Nat) (l : List Nat) : allInRange lo hi l ↔ ∀ x ∈ l, (lo ≤ x ∧ x < hi) := by
  induction l <;> first | grind [allInRange] | grind (splits := 20) [allInRange, Option.isSome]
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
theorem ff (u : List Nat) (k : Nat) : ∀ c t, findFreeAux u c k = some t → c ≤ t ∧ t < c + k ∧ t ∉ u := by
  induction k with
  | zero => intro c t h; cases h
  | succ k ih =>
    intro c t h; simp only [findFreeAux] at h; split at h
    · rename_i z; cases h; exact ⟨Nat.le_refl _, by omega, by simpa using z⟩
    · have := ih _ _ h; exact ⟨by omega, by omega, this.2.2⟩
theorem fn (u : List Nat) (k : Nat) : ∀ c, findFreeAux u c k = none → ∀ x, c ≤ x → x < c + k → x ∈ u := by
  induction k with
  | zero => intro c h x a b; omega
  | succ k ih =>
    intro c h x a b; simp only [findFreeAux] at h; split at h
    · cases h
    · rename_i z; by_cases e : x = c
      · rw [e]; simpa using z
      · exact ih _ h x (by omega) (by omega)
theorem fc (u : List Nat) (c k : Nat) (h : findFreeAux u c k = none) : k ≤ u.length := by
  have q := ph (List.range' c k) u List.nodup_range' (fun x m => fn u k c h x (List.mem_range'_1.1 m).1 (List.mem_range'_1.1 m).2); rwa [List.length_range'] at q
theorem fg (u : List Nat) (c k t : Nat) (n : u.Nodup) (s : ∀ x ∈ u, c ≤ x ∧ x < c + k) (h : findFreeAux u c k = some t) : u.length + 1 ≤ k := by
  have q := ff _ _ _ _ h; exact fl c k (t :: u) (List.nodup_cons.2 ⟨q.2.2, n⟩) (List.forall_mem_cons.2 ⟨⟨q.1, q.2.1⟩, s⟩)
theorem ar (lo hi : Nat) (l : List Nat) : allInRange lo hi l ↔ ∀ x ∈ l, lo ≤ x ∧ x < hi := by
  induction l with
  | nil => simp [allInRange]
  | cons a t ih => simp only [allInRange, ih, List.forall_mem_cons, and_assoc]
theorem r1 (s : LlcpSapState) (h : ValidLlcpSap s) : ∀ x ∈ s.sdpSaps, 16 ≤ x ∧ x < 16 + 16 := (ar 16 32 _).1 h.2.1
theorem r2 (s : LlcpSapState) (h : ValidLlcpSap s) : ∀ x ∈ s.localSaps, 32 ≤ x ∧ x < 32 + 32 := (ar 32 64 _).1 h.2.2.1
theorem s1 (s : LlcpSapState) (l : s.sdpSaps.length < 16) : ∃ t, findFreeSdp s.sdpSaps = some t := by
  cases e : findFreeSdp s.sdpSaps with
  | some t => exact ⟨t, rfl⟩
  | none => have q := fc _ 16 16 e; omega
theorem s2 (s : LlcpSapState) (l : s.localSaps.length < 32) : ∃ t, findFreeLocal s.localSaps = some t := by
  cases e : findFreeLocal s.localSaps with
  | some t => exact ⟨t, rfl⟩
  | none => have q := fc _ 32 32 e; omega
theorem z1 (s : LlcpSapState) (h : ValidLlcpSap s) (l : s.sdpSaps.length = 16) : findFreeSdp s.sdpSaps = none := by
  cases e : findFreeSdp s.sdpSaps with
  | none => rfl
  | some t => have q := fg _ 16 16 t ((nn _).1 h.2.2.2.2.1) (r1 s h) e; omega
theorem z2 (s : LlcpSapState) (h : ValidLlcpSap s) (l : s.localSaps.length = 32) : findFreeLocal s.localSaps = none := by
  cases e : findFreeLocal s.localSaps with
  | none => rfl
  | some t => have q := fg _ 32 32 t ((nn _).1 h.2.2.2.2.2.1) (r2 s h) e; omega
--nohint nn
--nohint ph
--nohint fl
--nohint ff
--nohint fn
--nohint fc
--nohint fg
--nohint ar
--nohint r1
--nohint r2
--nohint s1
--nohint s2
--nohint z1
--nohint z2

set_option maxHeartbeats 0 in
theorem step_ok (s : LlcpSapState) (op : LlcpSapOp) (h : ValidLlcpSap s) : ValidLlcpSap (stepLlcpSap s op) := by
  have hv0 := h
  simp only [ValidLlcpSap] at h
  cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLlcpSap]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [wkMax, allInRange, allInRange_gp]
  · grind [wkMax, sdpMin, sdpMax, allInRange, allInRange_gp]
  · grind [wkMax, localMin, localMax, allInRange, allInRange_gp]
  · grind [wkMax]
  · grind [wkMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [wkMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [wkMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · rename_i t a c; have a : t < 16 := Nat.lt_of_not_le a
    exact fl 0 16 (t :: s.wkSaps) (List.nodup_cons.2 ⟨by simpa using c, (nn _).1 h.2.2.2.1⟩) (List.forall_mem_cons.2 ⟨⟨by omega, by omega⟩, (ar 0 16 _).1 h.1⟩)
  · omega
  · omega
  · grind [wkMax]
  · omega
  · omega
  · grind [wkMax, sdpMin, allInRange, findFreeAux, findFreeSdp, allInRange_gp]
  · rename_i e; exact (ff _ 16 16 _ e).1
  · rename_i e; exact (ff _ 16 16 _ e).2.1
  · grind [sdpMin, sdpMax, allInRange, findFreeAux, findFreeSdp, allInRange_gp]
  · grind [sdpMin, localMin, localMax, allInRange, findFreeAux, findFreeSdp, allInRange_gp]
  · grind [sdpMin, noDup, findFreeAux, findFreeSdp, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · rename_i e; exact (ff _ 16 16 _ e).2.2
  · grind [sdpMin, noDup, findFreeAux, findFreeSdp, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [sdpMin, noDup, findFreeAux, findFreeSdp, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · omega
  · rename_i e; exact fg _ 16 16 _ ((nn _).1 h.2.2.2.2.1) (r1 s h) e
  · omega
  · omega
  · grind [sdpMin, findFreeAux, findFreeSdp]
  · omega
  · grind [wkMax, localMin, allInRange, findFreeAux, findFreeLocal, allInRange_gp]
  · grind [sdpMin, sdpMax, localMin, allInRange, findFreeAux, findFreeLocal, allInRange_gp]
  · rename_i e; exact (ff _ 32 32 _ e).1
  · rename_i e; exact (ff _ 32 32 _ e).2.1
  · grind [localMin, localMax, allInRange, findFreeAux, findFreeLocal, allInRange_gp]
  · grind [localMin, noDup, findFreeAux, findFreeLocal, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [localMin, noDup, findFreeAux, findFreeLocal, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · rename_i e; exact (ff _ 32 32 _ e).2.2
  · grind [localMin, noDup, findFreeAux, findFreeLocal, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · omega
  · omega
  · rename_i e; exact fg _ 32 32 _ ((nn _).1 h.2.2.2.2.2.1) (r2 s h) e
  · omega
  · omega
  · grind [localMin, findFreeAux, findFreeLocal]
  · grind [wkMax, localMax, allInRange, allInRange_gp]
  · grind [wkMax, sdpMin, sdpMax, localMax, allInRange, allInRange_gp]
  · grind [wkMax, localMin, localMax, allInRange, allInRange_gp]
  · grind [wkMax, localMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [wkMax, localMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [wkMax, localMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [wkMax, localMax]
  · omega
  · omega
  · grind [wkMax, localMax]
  · omega
  · omega
  · grind [wkMax, sdpMax, localMax, allInRange, allInRange_gp]
  · grind [wkMax, sdpMin, sdpMax, localMax, allInRange, allInRange_gp]
  · grind [wkMax, sdpMax, localMin, localMax, allInRange, allInRange_gp]
  · grind [wkMax, sdpMax, localMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [wkMax, sdpMax, localMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [wkMax, sdpMax, localMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · omega
  · grind [wkMax, sdpMax, localMax]
  · omega
  · omega
  · grind [wkMax, sdpMax, localMax]
  · omega
  · grind [wkMax, sdpMax, localMax, allInRange, allInRange_gp]
  · grind [wkMax, sdpMin, sdpMax, localMax, allInRange, allInRange_gp]
  · grind [wkMax, sdpMax, localMin, localMax, allInRange, allInRange_gp]
  · grind [wkMax, sdpMax, localMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [wkMax, sdpMax, localMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [wkMax, sdpMax, localMax, noDup, noDup_append, noDup_app, noDup_cat, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · omega
  · omega
  · grind [wkMax, sdpMax, localMax]
  · omega
  · omega
  · grind [wkMax, sdpMax, localMax]
theorem run_ok (ops : List LlcpSapOp) : ∀ s, ValidLlcpSap s → ValidLlcpSap (runLlcpSap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidLlcpSap (initLlcpSap ) := by
  first | (simp [ValidLlcpSap, initLlcpSap, wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done) | grind [ValidLlcpSap, initLlcpSap, wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl] | (simp [ValidLlcpSap, initLlcpSap, wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; omega)
theorem reach_ok  (ops : List LlcpSapOp) : ValidLlcpSap (runLlcpSap (initLlcpSap ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runLlcpSap (initLlcpSap ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLlcpSap, initLlcpSap, wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done) | grind [ValidLlcpSap, initLlcpSap, wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl] | (simp [ValidLlcpSap, initLlcpSap, wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; omega))
  · rename_i s h l; obtain ⟨t, e⟩ := s1 s l; simp only [stepLlcpSap, e, List.length_cons]
  · rename_i s h l; obtain ⟨t, e⟩ := s1 s l; simp only [stepLlcpSap, e, List.length_cons]
  · rename_i s h l; obtain ⟨t, e⟩ := s1 s l; simp only [stepLlcpSap, e, List.length_cons]
  · rename_i s h l; obtain ⟨t, e⟩ := s2 s l; simp only [stepLlcpSap, e, List.length_cons]
  · rename_i s h l; obtain ⟨t, e⟩ := s2 s l; simp only [stepLlcpSap, e, List.length_cons]
  · rename_i s h l; obtain ⟨t, e⟩ := s2 s l; simp only [stepLlcpSap, e, List.length_cons]
  · rename_i s h l; have e := z1 s h l; simp only [stepLlcpSap, e]
  · rename_i s h l; have e := z1 s h l; simp only [stepLlcpSap, e]
  · rename_i s h l; have e := z2 s h l; simp only [stepLlcpSap, e]
  · rename_i s h l; have e := z2 s h l; simp only [stepLlcpSap, e]
  · grind [ValidLlcpSap, stepLlcpSap, wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [ValidLlcpSap, stepLlcpSap, wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [ValidLlcpSap, stepLlcpSap, wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · grind [ValidLlcpSap, stepLlcpSap, wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]
  · (simp_all [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, initLlcpSap, stepLlcpSap, runLlcpSap, ValidLlcpSap, llcpWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (simp_all [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, initLlcpSap, stepLlcpSap, runLlcpSap, ValidLlcpSap, llcpWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (simp_all [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, initLlcpSap, stepLlcpSap, runLlcpSap, ValidLlcpSap, llcpWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (simp_all [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, initLlcpSap, stepLlcpSap, runLlcpSap, ValidLlcpSap, llcpWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | rfl | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | rfl | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | rfl | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | rfl | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | rfl | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | rfl | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | rfl | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | rfl | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLlcpSap]) <;> (repeat' split) <;> first | rfl | grind [wkMax, sdpMin, sdpMax, localMin, localMax, noDup, allInRange, findFreeAux, findFreeSdp, findFreeLocal, noDup_append, noDup_app, noDup_cat, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl]))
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
