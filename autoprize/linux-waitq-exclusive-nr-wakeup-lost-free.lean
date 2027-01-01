/-
  AutoPrize (autoprize.org), problem linux-waitq-exclusive-nr-wakeup-lost-free
  Accepted 2026-12-31, proof id 61263, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allExcl_mem (l : List WaitEntry) (e : WaitEntry) (h : allExcl l) (hm : e ∈ l) : e.exclusive = true := by
  induction l <;> first | grind [allExcl] | grind (splits := 20) [allExcl, Option.isSome]
theorem allExcl_append (l m : List WaitEntry) : allExcl (l ++ m) ↔ allExcl l ∧ allExcl m := by
  induction l <;> first | grind [allExcl] | grind (splits := 20) [allExcl, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem allExcl_cat (l m : List WaitEntry) : allExcl (l ++ m) ↔ allExcl l ∧ allExcl m := by
  induction l <;> first | grind [allExcl] | grind (splits := 20) [allExcl, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem hasTid_ex_tid (k : Nat) (l : List WaitEntry) : hasTid k l = true ↔ ∃ e ∈ l, e.tid = k := by
  induction l <;> first | grind [hasTid] | grind (splits := 20) [hasTid, Option.isSome]
theorem hasTid_gx (tid : Nat) (l : List WaitEntry) : hasTid tid l = true ↔ ∃ x ∈ l, ((x.tid == tid)) := by
  induction l <;> first | grind [hasTid] | grind (splits := 20) [hasTid, Option.isSome]
theorem allExcl_gp  (l : List WaitEntry) (x : WaitEntry) (h : allExcl l) (hm : x ∈ l) : (x.exclusive = true) := by
  induction l <;> first | grind [allExcl] | grind (splits := 20) [allExcl, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem hasTid_app_or (tid : Nat) (l m : List WaitEntry) : hasTid tid (l ++ m) = (hasTid tid l || hasTid tid m) := by
  induction l <;> first | grind [hasTid] | grind (splits := 20) [hasTid, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : WaitEntry) (l : List WaitEntry) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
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
theorem NoDupNat_WaitEntry_tid_uq_hh (l : List WaitEntry) (hn : NoDupNat (l.map (·.tid))) (x y : WaitEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_WaitEntry_tid_ax_hh (l : List WaitEntry) (a : WaitEntry) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeEntry_xs_hh (tid0 : Nat) (l : List WaitEntry) (x : WaitEntry) (r : List WaitEntry) (h : (removeEntry tid0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.tid == tid0) := by
  induction l generalizing r with
  | nil => simp [removeEntry] at h
  | cons a0 t ih =>
    simp only [removeEntry] at h ⊢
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
theorem removeEntry_xl (tid0 : Nat) (l : List WaitEntry) (x : WaitEntry) (r : List WaitEntry) (h : (removeEntry tid0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntry_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeEntry_xm (tid0 : Nat) (l : List WaitEntry) (x : WaitEntry) (r : List WaitEntry) (h : (removeEntry tid0 l) = some (x, r)) : x ∈ l ∧ (x.tid == tid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntry_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeEntry_xu (tid0 : Nat) (l : List WaitEntry) (x : WaitEntry) (r : List WaitEntry) (h : (removeEntry tid0 l) = some (x, r)) (y : WaitEntry) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntry_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeEntry_xv (tid0 : Nat) (l : List WaitEntry) (x : WaitEntry) (r : List WaitEntry) (h : (removeEntry tid0 l) = some (x, r)) (y : WaitEntry) (hy : y ∈ l) (hc : ¬ (y.tid == tid0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntry_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem removeEntry_tid_xn_hh (tid0 : Nat) (l : List WaitEntry) (x : WaitEntry) (r : List WaitEntry) (h : (removeEntry tid0 l) = some (x, r)) (hn : (l.map (·.tid)).Nodup) : (r.map (·.tid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntry_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeEntry_tid_xp (tid0 : Nat) (l : List WaitEntry) (x : WaitEntry) (r : List WaitEntry) (h : (removeEntry tid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.tid))) : NoDupNat (r.map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeEntry_tid_xn_hh (h := h) (hn := hn)
theorem allExcl_dm_hh (a : List WaitEntry) (x : WaitEntry) (b : List WaitEntry) (h : allExcl (a ++ x :: b)) : allExcl (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [allExcl] at h; exact h.2) | (cases b <;> grind [allExcl]) | grind [allExcl]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [allExcl] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, allExcl] at * <;> grind [allExcl]) | grind [allExcl]
theorem allExcl_removeEntry_xq (tid0 : Nat) (l : List WaitEntry) (x : WaitEntry) (r : List WaitEntry) (h : (removeEntry tid0 l) = some (x, r)) (hn : allExcl l) : allExcl r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntry_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact allExcl_dm_hh _ _ _ hn
--auto
--auto
theorem cne (e : WaitEntry) (l : List WaitEntry) : countNonExcl (e :: l) = countNonExcl l + if e.exclusive then 0 else 1 := by
  unfold countNonExcl; rw [List.filter_cons]; cases e.exclusive <;> simp
theorem cle (e : WaitEntry) (l : List WaitEntry) : countExcl (e :: l) = countExcl l + if e.exclusive then 1 else 0 := by
  unfold countExcl; rw [List.filter_cons]; cases e.exclusive <;> simp
theorem ax (l : List WaitEntry) (h : allExcl l) : ExclSuffix l ∧ countNonExcl l = 0 := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons e t ih => obtain ⟨h1, h2⟩ := h; exact ⟨by simp only [ExclSuffix]; rw [if_pos h1]; exact h2, by rw [cne, h1, (ih h2).2]; rfl⟩
theorem w1 (n : Nat) (e : WaitEntry) (l : List WaitEntry) (h : e.exclusive = false) : wakeSplit n (e :: l) = (e :: (wakeSplit n l).1, (wakeSplit n l).2) := by simp [wakeSplit, h]
theorem w2 (e : WaitEntry) (l : List WaitEntry) (h : e.exclusive = true) : wakeSplit 0 (e :: l) = ([], e :: l) := by simp [wakeSplit, h]
theorem w3 (n : Nat) (e : WaitEntry) (l : List WaitEntry) (h : e.exclusive = true) : wakeSplit (n + 1) (e :: l) = (e :: (wakeSplit n l).1, (wakeSplit n l).2) := by simp [wakeSplit, h]
theorem ws (l : List WaitEntry) : ∀ n, ExclSuffix l → countNonExcl (wakeSplit n l).2 = 0 ∧ countNonExcl (wakeSplit n l).1 = countNonExcl l ∧ countExcl (wakeSplit n l).1 = min n (countExcl l) ∧ countExcl (wakeSplit n l).2 = countExcl l - min n (countExcl l) ∧ (l ≠ [] → n ≥ 1 → (wakeSplit n l).1.length ≥ 1) := by
  induction l with
  | nil => intro n _; exact ⟨rfl, rfl, (Nat.min_zero n).symm, by simp [wakeSplit, countExcl], fun h => absurd rfl h⟩
  | cons e t ih =>
    intro n h; simp only [ExclSuffix] at h; have A' := cne e t; have B' := cle e t
    cases b : e.exclusive with
    | false =>
      rw [b] at h A' B'; have h : ExclSuffix t := by simpa using h
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih n h; have A := cne e (wakeSplit n t).1; have B := cle e (wakeSplit n t).1; rw [b] at A B; simp at A B A' B'
      rw [w1 n e t b]; exact ⟨i1, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, fun _ _ => by simp⟩
    | true =>
      rw [b] at h A' B'; have h : allExcl t := by simpa using h
      obtain ⟨a1, a2⟩ := ax t h; simp at A' B'
      cases n with
      | zero => rw [w2 e t b]; exact ⟨by (try dsimp only); omega, by (try dsimp only); rw [show countNonExcl [] = 0 from rfl]; omega, by simp [countExcl], by simp, fun _ k => absurd k (by decide)⟩
      | succ n =>
        obtain ⟨i1, i2, i3, i4, i5⟩ := ih n a1; have A := cne e (wakeSplit n t).1; have B := cle e (wakeSplit n t).1; rw [b] at A B; simp at A B
        rw [w3 n e t b]; exact ⟨i1, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, fun _ _ => by simp⟩
theorem d1 (s : WaitQState) (n : Nat) : (stepWaitQ s (.wakeCommon n)).entries = (wakeSplit n s.entries).2 ∧ (stepWaitQ s (.wakeCommon n)).wokenNonExcl = s.wokenNonExcl + countNonExcl (wakeSplit n s.entries).1 ∧ (stepWaitQ s (.wakeCommon n)).wokenExcl = s.wokenExcl + countExcl (wakeSplit n s.entries).1 := ⟨rfl, rfl, rfl⟩
theorem d2 (s : WaitQState) (n : Nat) : (stepWaitQ s (.signalAndWake n)).entries = (wakeSplit n s.entries).2 ∧ (stepWaitQ s (.signalAndWake n)).wokenLog = s.wokenLog ++ (wakeSplit n s.entries).1.map (·.tid) := ⟨rfl, rfl⟩
--nohint cne
--nohint cle
--nohint ax
--nohint w1
--nohint w2
--nohint w3
--nohint ws
--nohint d1
--nohint d2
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
theorem ln (l : List WaitEntry) : l.length = countNonExcl l + countExcl l := by
  induction l with
  | nil => rfl
  | cons e t ih => rw [cne, cle, List.length_cons]; cases e.exclusive <;> simp <;> omega
def XP (a b : WaitEntry) : Prop := a.exclusive = true → b.exclusive = true
theorem ae (l : List WaitEntry) : allExcl l ↔ ∀ x ∈ l, x.exclusive = true := by
  induction l with
  | nil => simp [allExcl]
  | cons a t ih => simp only [allExcl, ih, List.mem_cons]; exact ⟨fun h x m => m.elim (fun e => by rw [e]; exact h.1) (h.2 x), fun h => ⟨h a (Or.inl rfl), fun x m => h x (Or.inr m)⟩⟩
theorem es (l : List WaitEntry) : ExclSuffix l ↔ l.Pairwise XP := by
  induction l with
  | nil => simp [ExclSuffix]
  | cons a t ih => rw [List.pairwise_cons]; simp only [ExclSuffix]; split
                   · rename_i z; rw [ae]; refine ⟨fun h => ⟨fun x m _ => h x m, ?_⟩, fun h x m => h.1 x m z⟩
                     exact List.pairwise_of_forall_mem_list fun x _ y m _ => h y m
                   · rename_i z; rw [ih]; exact ⟨fun h => ⟨fun x _ k => absurd k z, h⟩, fun h => h.2⟩
theorem ht (i : Nat) (l : List WaitEntry) (h : ¬ hasTid i l = true) : i ∉ l.map (·.tid) := by
  induction l with
  | nil => intro m; cases m
  | cons a t ih => simp only [hasTid, Bool.or_eq_true, not_or, beq_iff_eq] at h; intro m; rcases List.mem_cons.1 m with m | m
                   · exact h.1 m.symm
                   · exact ih h.2 m
theorem ca (l : List WaitEntry) (x : WaitEntry) : countNonExcl (l ++ [x]) = countNonExcl l + (if x.exclusive then 0 else 1) ∧ countExcl (l ++ [x]) = countExcl l + if x.exclusive then 1 else 0 := by
  induction l with
  | nil => rw [List.nil_append, cne, cle]; exact ⟨rfl, rfl⟩
  | cons a t ih => rw [List.cons_append, cne, cle, ih.1, ih.2, cne, cle]; exact ⟨by omega, by omega⟩
theorem re (i : Nat) (l : List WaitEntry) : ∀ x r, removeEntry i l = some (x, r) → r.Sublist l ∧ countNonExcl l = countNonExcl r + (if x.exclusive then 0 else 1) ∧ countExcl l = countExcl r + if x.exclusive then 1 else 0 := by
  induction l with
  | nil => intro x r h; cases h
  | cons a t ih =>
    intro x r h; simp only [removeEntry] at h; split at h
    · cases h; exact ⟨List.sublist_cons_self _ _, cne _ _, cle _ _⟩
    · split at h
      · cases h
      · rename_i y q e; cases h; obtain ⟨i1, i2, i3⟩ := ih _ _ e; rw [cne, cne, cle, cle, i2, i3]; exact ⟨i1.cons_cons a, by omega, by omega⟩
theorem wl (l : List WaitEntry) : ∀ n, (wakeSplit n l).2.Sublist l := by
  induction l with
  | nil => intro n; exact List.Sublist.refl _
  | cons e t ih => intro n; cases b : e.exclusive with
    | false => rw [w1 n e t b]; exact (ih n).trans (List.sublist_cons_self _ _)
    | true => cases n with
      | zero => rw [w2 e t b]; exact List.Sublist.refl _
      | succ n => rw [w3 n e t b]; exact (ih n).trans (List.sublist_cons_self _ _)
theorem dv (s : WaitQState) (n : Nat) (h : ValidWaitQ s) : ValidWaitQ (doWakeCommon s n) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; obtain ⟨i1, i2, i3, i4, -⟩ := ws _ n h2; have L := ln (wakeSplit n s.entries).1
  have E : doWakeCommon s n = { s with entries := (wakeSplit n s.entries).2, wokenLog := s.wokenLog ++ (wakeSplit n s.entries).1.map (·.tid), wokenNonExcl := s.wokenNonExcl + countNonExcl (wakeSplit n s.entries).1, wokenExcl := s.wokenExcl + countExcl (wakeSplit n s.entries).1 } := rfl
  rw [E]; exact ⟨ns _ _ h1 ((wl _ n).map _), (es _).2 (((es _).1 h2).sublist (wl _ n)), by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); rw [List.length_append, List.length_map]; omega⟩
theorem step_ok (s : WaitQState) (o : WaitQOp) (h : ValidWaitQ s) : ValidWaitQ (stepWaitQ s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h
  cases o with
  | prepareWait i b =>
    simp only [stepWaitQ]; split
    · exact h
    · rename_i z; have z := ht _ _ z; split
      · have c := ca s.entries ⟨i, true⟩; simp at c
        refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 z, (es _).2 (List.pairwise_append.2 ⟨(es _).1 h2, by simp, fun x _ y k => ?_⟩), by (try dsimp only); omega, by (try dsimp only); omega, h5⟩
        rw [List.mem_singleton.1 k]; exact fun _ => rfl
      · have a := cne ⟨i, false⟩ s.entries; have c := cle ⟨i, false⟩ s.entries; simp at a c
        exact ⟨⟨z, h1⟩, by simp only [ExclSuffix]; exact h2, by (try dsimp only); omega, by (try dsimp only); omega, h5⟩
  | finishWait i =>
    simp only [stepWaitQ]; split
    · exact h
    · rename_i e r q; obtain ⟨a1, a2, a3⟩ := re _ _ _ _ q
      exact ⟨ns _ _ h1 (a1.map _), (es _).2 (((es _).1 h2).sublist a1), by (try dsimp only); omega, by (try dsimp only); omega, h5⟩
  | wakeCommon n => exact dv s n h
  | signalAndWake n => exact dv { s with condReady := true } n h
  | wakeAll => have L := ln s.entries; refine ⟨trivial, trivial, ?_, ?_, ?_⟩ <;> simp [stepWaitQ, countNonExcl, countExcl] at L h3 h4 ⊢ <;> omega
  | resetCond => exact h
theorem ini : ValidWaitQ initWaitQ := ⟨trivial, trivial, rfl, rfl, rfl⟩
--nohint cne
--nohint cle
--nohint ax
--nohint w1
--nohint w2
--nohint w3
--nohint ws
--nohint d1
--nohint d2
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint ln
--nohint XP
--nohint ae
--nohint es
--nohint ht
--nohint ca
--nohint re
--nohint wl
--nohint dv
--nohint ini



theorem run_ok (ops : List WaitQOp) : ∀ s, ValidWaitQ s → ValidWaitQ (runWaitQ s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidWaitQ (initWaitQ ) := by
  first | (simp [ValidWaitQ, initWaitQ, NoDupNat, hasTid, removeEntry, countNonExcl, countExcl, allExcl, ExclSuffix, wakeSplit, doWakeCommon, allExcl_mem, allExcl_append, NoDupNat_append, NoDupNat_app, allExcl_cat, NoDupNat_cat, hasTid_ex_tid, hasTid_gx, allExcl_gp, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasTid_app_or, NoDupNat_tid_ap_id, removeEntry_xl, removeEntry_xm, removeEntry_xu, removeEntry_xv, NoDupNat_removeEntry_tid_xp, allExcl_removeEntry_xq]; done) | grind [ValidWaitQ, initWaitQ, NoDupNat, hasTid, removeEntry, countNonExcl, countExcl, allExcl, ExclSuffix, wakeSplit, doWakeCommon, allExcl_mem, allExcl_append, NoDupNat_append, NoDupNat_app, allExcl_cat, NoDupNat_cat, hasTid_ex_tid, hasTid_gx, allExcl_gp, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasTid_app_or, NoDupNat_tid_ap_id, removeEntry_xl, removeEntry_xm, removeEntry_xu, removeEntry_xv, NoDupNat_removeEntry_tid_xp, allExcl_removeEntry_xq] | (simp [ValidWaitQ, initWaitQ, NoDupNat, hasTid, removeEntry, countNonExcl, countExcl, allExcl, ExclSuffix, wakeSplit, doWakeCommon, allExcl_mem, allExcl_append, NoDupNat_append, NoDupNat_app, allExcl_cat, NoDupNat_cat, hasTid_ex_tid, hasTid_gx, allExcl_gp, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasTid_app_or, NoDupNat_tid_ap_id, removeEntry_xl, removeEntry_xm, removeEntry_xu, removeEntry_xv, NoDupNat_removeEntry_tid_xp, allExcl_removeEntry_xq]; omega)
theorem reach_ok  (ops : List WaitQOp) : ValidWaitQ (runWaitQ (initWaitQ ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runWaitQ (initWaitQ ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · rename_i h; rw [(d1 _ _).1]; exact (ws _ _ h.2.1).1
  · rename_i h; rw [(d1 _ _).2.1, (ws _ _ h.2.1).2.1]
  · rename_i h; rw [(d1 _ _).2.2, (ws _ _ h.2.1).2.2.1]
  · rename_i h; rw [(d1 _ _).1]; exact (ws _ _ h.2.1).2.2.2.1
  · rfl
  · rename_i h a b; rw [(d2 _ _).2, List.length_append, List.length_map]; have := (ws _ _ h.2.1).2.2.2.2 a b; omega
  · rename_i h a b; rw [(d2 _ _).1]; exact (ws _ _ h.2.1).1
  · rfl
  · (simp_all [NoDupNat, hasTid, removeEntry, countNonExcl, countExcl, allExcl, ExclSuffix, wakeSplit, initWaitQ, doWakeCommon, stepWaitQ, runWaitQ, ValidWaitQ, waitQWitness, allExcl_mem, allExcl_append, NoDupNat_append, NoDupNat_app, allExcl_cat, NoDupNat_cat, hasTid_ex_tid, hasTid_gx, allExcl_gp, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasTid_app_or, NoDupNat_tid_ap_id, removeEntry_xl, removeEntry_xm, removeEntry_xu, removeEntry_xv, NoDupNat_removeEntry_tid_xp, allExcl_removeEntry_xq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
