/-
  AutoPrize (autoprize.org), problem linux-task-work-lifo-fifo-exited-gate
  Accepted 2026-12-31, proof id 61204, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeWork_mem (k : Nat) (l : List WorkItem) (x : WorkItem) (h : x ∈ removeWork k l) : x ∈ l := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem removeWork_gm (wid : Nat) (l : List WorkItem) (x : WorkItem) (h : x ∈ removeWork wid l) : x ∈ l := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem removeWork_gk (wid : Nat) (l : List WorkItem) (x : WorkItem) (h : x ∈ l) (hc : ¬(x.wid == wid)) : x ∈ removeWork wid l := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem StrictlyInc_so (a : Nat) (l : List Nat) : StrictlyInc (a :: l) ↔ (∀ x ∈ l, a < x) ∧ StrictlyInc l := by
  induction l generalizing a <;> first | grind [StrictlyInc] | grind (splits := 20) [StrictlyInc, Option.isSome]
theorem StrictlyInc_st (a : Nat) (l : List Nat) (h : StrictlyInc (a :: l)) : StrictlyInc l := by
  induction l <;> first | grind [StrictlyInc] | grind (splits := 20) [StrictlyInc, Option.isSome]
theorem StrictlyInc_sa (b : Nat) (l : List Nat) (h : StrictlyInc l) (h2 : ∀ x ∈ l, x < b) : StrictlyInc (l ++ [b]) := by
  induction l <;> first | grind [StrictlyInc, StrictlyInc_so] | grind (splits := 20) [StrictlyInc, StrictlyInc_so, Option.isSome]
theorem StrictlyDec_so (a : Nat) (l : List Nat) : StrictlyDec (a :: l) ↔ (∀ x ∈ l, x < a) ∧ StrictlyDec l := by
  induction l generalizing a <;> first | grind [StrictlyDec] | grind (splits := 20) [StrictlyDec, Option.isSome]
theorem StrictlyDec_st (a : Nat) (l : List Nat) (h : StrictlyDec (a :: l)) : StrictlyDec l := by
  induction l <;> first | grind [StrictlyDec] | grind (splits := 20) [StrictlyDec, Option.isSome]
theorem StrictlyDec_sa (b : Nat) (l : List Nat) (h : StrictlyDec l) (h2 : ∀ x ∈ l, b < x) : StrictlyDec (l ++ [b]) := by
  induction l <;> first | grind [StrictlyDec, StrictlyDec_so] | grind (splits := 20) [StrictlyDec, StrictlyDec_so, Option.isSome]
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
theorem NoDupNat_WorkItem_wid_uq_hh (l : List WorkItem) (hn : NoDupNat (l.map (·.wid))) (x y : WorkItem) (hx : x ∈ l) (hy : y ∈ l) (e : x.wid = y.wid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_WorkItem_wid_ax_hh (l : List WorkItem) (a : WorkItem) (hn : NoDupNat (l.map (·.wid))) (h : ∀ y ∈ l, y.wid ≠ a.wid) : NoDupNat ((l ++ [a]).map (·.wid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_WorkItem_seq_uq_hh (l : List WorkItem) (hn : NoDupNat (l.map (·.seq))) (x y : WorkItem) (hx : x ∈ l) (hy : y ∈ l) (e : x.seq = y.seq) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_WorkItem_seq_ax_hh (l : List WorkItem) (a : WorkItem) (hn : NoDupNat (l.map (·.seq))) (h : ∀ y ∈ l, y.seq ≠ a.seq) : NoDupNat ((l ++ [a]).map (·.seq)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeWork_rz_hh (wid0 : Nat) (l : List WorkItem) (h : ∀ y ∈ l, y.wid ≠ wid0) : removeWork wid0 l = l := by
  induction l with
  | nil => simp [removeWork]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeWork, *]
theorem removeWork_rk_hh (wid0 : Nat) (l : List WorkItem) (hn : (l.map (·.wid)).Nodup) (x : WorkItem) : x ∈ removeWork wid0 l ↔ x ∈ l ∧ x.wid ≠ wid0 := by
  induction l with
  | nil => simp [removeWork]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeWork_rz_hh wid0 t; have hm : ∀ y ∈ t, y.wid ≠ a0.wid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.wid = wid0
    · have w := hz (by rw [← c]; exact hm); simp [removeWork, c, w]; grind
    · simp [removeWork, c, i]; grind
theorem List_length_removeWork_rm_hh  (wid0 : Nat) (l : List WorkItem) (e : WorkItem) (hn : (l.map (·.wid)).Nodup) (hm : e ∈ l) (hk : e.wid = wid0) : List.length  (removeWork wid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeWork_rz_hh wid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeWork, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.wid = wid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeWork, List.length_cons, c] at *; omega
theorem removeWork_NoDupNat_ri (wid0 : Nat) (l : List WorkItem) (hn : NoDupNat (l.map (·.wid))) (x : WorkItem) (h : x ∈ removeWork wid0 l) : x ∈ l ∧ x.wid ≠ wid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeWork_rk_hh _ l hn x).1 h
theorem List_length_removeWork_NoDupNat_rp_hh  (wid0 : Nat) (l : List WorkItem) (e : WorkItem) (hn : NoDupNat (l.map (·.wid))) (hm : e ∈ l) (hk : e.wid = wid0) : List.length  (removeWork wid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeWork_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeWork_NoDupNat_rp_hh => List.length  (removeWork wid0 l), e ∈ l
theorem StrictlyInc_pw_hh (l : List Nat) : StrictlyInc l ↔ l.Pairwise (fun uu vv => uu < vv) := by
  induction l with
  | nil => simp [StrictlyInc]
  | cons a t ih => first | (simp only [StrictlyInc, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [StrictlyInc]
    | cons c u =>
      simp only [StrictlyInc] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem StrictlyInc_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : StrictlyInc l) : StrictlyInc m := by
  rw [StrictlyInc_pw_hh] at *; exact h2.sublist h
theorem StrictlyInc_tail_sq (l : List Nat) (h : StrictlyInc l) : StrictlyInc l.tail := StrictlyInc_sl_hh _ _ (List.tail_sublist _) h
theorem StrictlyInc_dropLast_sq (l : List Nat) (h : StrictlyInc l) : StrictlyInc l.dropLast := StrictlyInc_sl_hh _ _ (List.dropLast_sublist _) h
theorem StrictlyDec_pw_hh (l : List Nat) : StrictlyDec l ↔ l.Pairwise (fun uu vv => vv < uu) := by
  induction l with
  | nil => simp [StrictlyDec]
  | cons a t ih => first | (simp only [StrictlyDec, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [StrictlyDec]
    | cons c u =>
      simp only [StrictlyDec] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem StrictlyDec_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : StrictlyDec l) : StrictlyDec m := by
  rw [StrictlyDec_pw_hh] at *; exact h2.sublist h
theorem StrictlyDec_tail_sq (l : List Nat) (h : StrictlyDec l) : StrictlyDec l.tail := StrictlyDec_sl_hh _ _ (List.tail_sublist _) h
theorem StrictlyDec_dropLast_sq (l : List Nat) (h : StrictlyDec l) : StrictlyDec l.dropLast := StrictlyDec_sl_hh _ _ (List.dropLast_sublist _) h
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
theorem pn (l r : List Nat) (h : l.Perm r) (g : NoDupNat r) : NoDupNat l := (nd _).2 ((h.pairwise_iff (fun h => Ne.symm h)).2 ((nd _).1 g))
theorem ss (l : List Nat) : StrictlyInc l ↔ l.Pairwise (fun a b => a < b) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih =>
    cases r with
    | nil => exact ⟨fun _ => List.pairwise_singleton _ _, fun _ => trivial⟩
    | cons b t =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have q := ih.1 h.2; refine List.pairwise_cons.2 ⟨fun x m => ?_, q⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact h.1
        · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 q).1 x m)
      · have q := List.pairwise_cons.1 h; exact ⟨q.1 b (by simp), ih.2 q.2⟩
theorem sd (l : List Nat) : StrictlyDec l ↔ l.Pairwise (fun a b => b < a) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih =>
    cases r with
    | nil => exact ⟨fun _ => List.pairwise_singleton _ _, fun _ => trivial⟩
    | cons b t =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have q := ih.1 h.2; refine List.pairwise_cons.2 ⟨fun x m => ?_, q⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact h.1
        · exact (fun {a b c : Nat} (p : b < a) (q : c < b) => Nat.lt_trans q p) h.1 ((List.pairwise_cons.1 q).1 x m)
      · have q := List.pairwise_cons.1 h; exact ⟨q.1 b (by simp), ih.2 q.2⟩
theorem rw' (i : Nat) (l : List WorkItem) (h : l.any (fun w => w.wid == i) = true) : (l.map (·.wid)).Perm (i :: (removeWork i l).map (·.wid)) ∧ (removeWork i l).length + 1 = l.length ∧ (removeWork i l).Sublist l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [removeWork]; split
    · rename_i z; have z : a.wid = i := by simpa using z
      rw [← z]; exact ⟨List.Perm.refl _, rfl, List.sublist_cons_self _ _⟩
    · rename_i z; simp only [List.any_cons, Bool.or_eq_true] at h; obtain ⟨a1, a2, a3⟩ := ih (h.resolve_left z)
      exact ⟨(a1.cons a.wid).trans (List.Perm.swap _ _ _), congrArg (· + 1) a2, a3.cons₂ _⟩
theorem fin (s : TaskWorkState) (l : List WorkItem) (h : ValidTaskWork s) (e : s.head = .active l) (H : TaskWorkHead) (hH : pendingStack H = []) (a b : Nat) : ValidTaskWork ⟨H, s.nextSeq, s.executed ++ l.reverse, s.canceled, s.addedCount, a, b⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; simp only [allWids, e, pendingStack] at h1 h2 h3 h5 h7
  refine ⟨?_, ?_, ?_, ?_, fun x m => ?_, fun x m => ?_, fun x _ y m => ?_⟩
  · simp only [allWids, hH]; refine pn _ _ (List.perm_iff_count.2 fun x => ?_) h1
    simp only [List.map_append, List.map_reverse, List.count_append, List.count_reverse, List.map_nil, List.count_nil]; omega
  · simp only [hH, List.length_append, List.length_reverse, List.length_nil]; omega
  · simp only [hH]; trivial
  · (try dsimp only); rw [List.map_append, List.map_reverse]; refine (ss _).2 (List.pairwise_append.2 ⟨(ss _).1 h4, List.pairwise_reverse.2 ((sd _).1 h3), fun x m y n => ?_⟩)
    obtain ⟨x, m, q⟩ := List.mem_map.1 m; obtain ⟨y, n, r⟩ := List.mem_map.1 (List.mem_reverse.1 n); rw [← q, ← r]; exact h7 x m y n
  · (try dsimp only at m); rw [hH] at m; cases m
  · rcases List.mem_append.1 m with m | m
    · exact h6 x m
    · exact h5 x (List.mem_reverse.1 m)
  · (try dsimp only at m); rw [hH] at m; cases m
theorem step_ok (s : TaskWorkState) (o : TaskWorkOp) (h : ValidTaskWork s) : ValidTaskWork (stepTaskWork s o) := by
  cases o with
  | addWork i n =>
    simp only [stepTaskWork]; split
    · exact h
    · rename_i l e; split
      · exact h
      · rename_i z; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; simp only [allWids, e, pendingStack] at h1 h2 h3 h5 h7
        simp only [Bool.or_eq_true, not_or, List.any_eq_true, beq_iff_eq, not_exists, not_and] at z; obtain ⟨⟨z1, z2⟩, z3⟩ := z
        refine ⟨?_, ?_, ?_, h4, fun x m => ?_, fun x m => Nat.lt_succ_of_lt (h6 x m), fun x m y k => ?_⟩
        · show i ∉ l.map (·.wid) ++ s.executed.map (·.wid) ++ s.canceled ∧ NoDupNat (l.map (·.wid) ++ s.executed.map (·.wid) ++ s.canceled)
          refine ⟨fun m => ?_, h1⟩; rcases List.mem_append.1 m with m | m
          · rcases List.mem_append.1 m with m | m <;> obtain ⟨x, m, q⟩ := List.mem_map.1 m
            · exact z1 x m q
            · exact z2 x m q
          · exact z3 i m rfl
        · simp only [pendingStack, List.length_cons]; omega
        · refine (sd _).2 (List.pairwise_cons.2 ⟨fun x m => ?_, (sd _).1 h3⟩); obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q]; exact h5 y m
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (h5 x m)
        · rcases List.mem_cons.1 k with k | k
          · rw [k]; exact h6 x m
          · exact h7 x m y k
  | cancelWork i =>
    simp only [stepTaskWork]; split
    · exact h
    · rename_i l e; split
      · exact h
      · rename_i z; have z : l.any (fun w => w.wid == i) = true := by simpa using z
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; simp only [allWids, e, pendingStack] at h1 h2 h3 h5 h7; obtain ⟨a1, a2, a3⟩ := rw' i l z
        refine ⟨?_, ?_, (sd _).2 (((sd _).1 h3).sublist (a3.map _)), h4, fun x m => h5 x (a3.subset m), h6, fun x m y k => h7 x m y (a3.subset k)⟩
        · simp only [allWids, pendingStack]; refine pn _ _ (List.perm_iff_count.2 fun x => ?_) h1
          have c := a1.count_eq x; simp only [List.count_append, List.count_cons, List.count_nil] at c ⊢; omega
        · simp only [pendingStack, List.length_append, List.length_cons, List.length_nil]; omega
  | runWork =>
    simp only [stepTaskWork]; split
    · exact h
    · rename_i l e; exact fin s l h e _ rfl _ _
  | exitTaskWork =>
    simp only [stepTaskWork]; split
    · exact h
    · rename_i l e; exact fin s l h e _ rfl _ _
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint pn
--nohint ss
--nohint sd
--nohint rw
--nohint fin



theorem run_ok (ops : List TaskWorkOp) : ∀ s, ValidTaskWork s → ValidTaskWork (runTaskWork s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTaskWork (initTaskWork ) := by
  first | (simp [ValidTaskWork, initTaskWork, NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, rejTw, allWids, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; done) | grind [ValidTaskWork, initTaskWork, NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, rejTw, allWids, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq] | (simp [ValidTaskWork, initTaskWork, NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, rejTw, allWids, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; omega)
theorem reach_ok  (ops : List TaskWorkOp) : ValidTaskWork (runTaskWork (initTaskWork ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTaskWork (initTaskWork ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTaskWork, initTaskWork, NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, rejTw, allWids, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; done) | grind [ValidTaskWork, initTaskWork, NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, rejTw, allWids, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq] | (simp [ValidTaskWork, initTaskWork, NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, rejTw, allWids, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; omega))
  · (simp_all [NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, initTaskWork, rejTw, stepTaskWork, runTaskWork, allWids, ValidTaskWork, taskWorkWitness, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; done)
  · (simp_all [NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, initTaskWork, rejTw, stepTaskWork, runTaskWork, allWids, ValidTaskWork, taskWorkWitness, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; done)
  · rename_i s l h e; simp only [stepTaskWork, e]; exact (fin s l h e .workExited rfl 0 0).2.2.2.1
  · (simp_all [NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, initTaskWork, rejTw, stepTaskWork, runTaskWork, allWids, ValidTaskWork, taskWorkWitness, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; done)
  · (simp_all [NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, initTaskWork, rejTw, stepTaskWork, runTaskWork, allWids, ValidTaskWork, taskWorkWitness, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; done)
  · (simp_all [NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, initTaskWork, rejTw, stepTaskWork, runTaskWork, allWids, ValidTaskWork, taskWorkWitness, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; done)
  · (simp_all [NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, initTaskWork, rejTw, stepTaskWork, runTaskWork, allWids, ValidTaskWork, taskWorkWitness, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; done)
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTaskWork, NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, rejTw, allWids, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]
       | cons op t ih =>
         simp only [runTaskWork] at *
         have h1 := ih (stepTaskWork s op)
         cases op <;> simp only [stepTaskWork] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTaskWork, NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, rejTw, allWids, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTaskWork, NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, rejTw, allWids, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]
       | cons op t ih =>
         simp only [runTaskWork] at *
         have h1 := ih (stepTaskWork s op)
         cases op <;> simp only [stepTaskWork] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTaskWork, NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, rejTw, allWids, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq])
  · (simp_all [NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, initTaskWork, rejTw, stepTaskWork, runTaskWork, allWids, ValidTaskWork, taskWorkWitness, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; done)
  · (simp_all [NoDupNat, StrictlyInc, StrictlyDec, pendingStack, removeWork, initTaskWork, rejTw, stepTaskWork, runTaskWork, allWids, ValidTaskWork, taskWorkWitness, removeWork_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWork_gm, removeWork_gk, StrictlyInc_so, StrictlyInc_st, StrictlyInc_sa, StrictlyDec_so, StrictlyDec_st, StrictlyDec_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeWork_NoDupNat_ri, StrictlyInc_tail_sq, StrictlyInc_dropLast_sq, StrictlyDec_tail_sq, StrictlyDec_dropLast_sq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
