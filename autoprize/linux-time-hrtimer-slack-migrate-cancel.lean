/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-slack-migrate-cancel
  Accepted 2026-12-31, proof id 60067, first solver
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
theorem insertSorted_ins_len (t : HrTimer) (l : List HrTimer) : (insertSorted t l).length = l.length + 1 := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_ins (t : HrTimer) (l : List HrTimer) (x : HrTimer) : x ∈ insertSorted t l ↔ x = t ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem SortedByExpires_so (a : HrTimer) (l : List HrTimer) : SortedByExpires (a :: l) ↔ (∀ x ∈ l, a.expires ≤ x.expires) ∧ SortedByExpires l := by
  induction l generalizing a <;> first | grind [SortedByExpires] | grind (splits := 20) [SortedByExpires, Option.isSome]
theorem SortedByExpires_st (a : HrTimer) (l : List HrTimer) (h : SortedByExpires (a :: l)) : SortedByExpires l := by
  induction l <;> first | grind [SortedByExpires] | grind (splits := 20) [SortedByExpires, Option.isSome]
theorem SortedByExpires_sa (b : HrTimer) (l : List HrTimer) (h : SortedByExpires l) (h2 : ∀ x ∈ l, x.expires ≤ b.expires) : SortedByExpires (l ++ [b]) := by
  induction l <;> first | grind [SortedByExpires, SortedByExpires_so] | grind (splits := 20) [SortedByExpires, SortedByExpires_so, Option.isSome]
theorem insertSorted_mem (r x : HrTimer) (l : List HrTimer) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_SortedByExpires_si (r : HrTimer) (l : List HrTimer) (h : SortedByExpires l) : SortedByExpires (insertSorted r l) := by
  induction l <;> first | grind [insertSorted, SortedByExpires, SortedByExpires_so, insertSorted_mem] | grind (splits := 20) [insertSorted, SortedByExpires, SortedByExpires_so, insertSorted_mem, Option.isSome]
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
theorem NoDupNat_HrTimer_tid_uq_hh (l : List HrTimer) (hn : NoDupNat (l.map (·.tid))) (x y : HrTimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_HrTimer_tid_ax_hh (l : List HrTimer) (a : HrTimer) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeTimer_xs_hh (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.tid == tid0) := by
  induction l generalizing r with
  | nil => simp [removeTimer] at h
  | cons a0 t ih =>
    simp only [removeTimer] at h ⊢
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
theorem removeTimer_xl (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeTimer_xm (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) : x ∈ l ∧ (x.tid == tid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeTimer_xu (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) (y : HrTimer) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeTimer_xv (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) (y : HrTimer) (hy : y ∈ l) (hc : ¬ (y.tid == tid0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem removeTimer_tid_xn_hh (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) (hn : (l.map (·.tid)).Nodup) : (r.map (·.tid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeTimer_tid_xp (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.tid))) : NoDupNat (r.map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeTimer_tid_xn_hh (h := h) (hn := hn)
theorem SortedByExpires_dm_hh (a : List HrTimer) (x : HrTimer) (b : List HrTimer) (h : SortedByExpires (a ++ x :: b)) : SortedByExpires (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [SortedByExpires] at h; exact h.2) | (cases b <;> grind [SortedByExpires]) | grind [SortedByExpires]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [SortedByExpires] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, SortedByExpires] at * <;> grind [SortedByExpires]) | grind [SortedByExpires]
theorem SortedByExpires_removeTimer_xq (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) (hn : SortedByExpires l) : SortedByExpires r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact SortedByExpires_dm_hh _ _ _ hn
theorem insertSorted_ip_hh (t0 : HrTimer) (l : List HrTimer) : (insertSorted t0 l).Perm (t0 :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a0 t ih => simp only [insertSorted]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSorted_im_hh (t0 : HrTimer) (l : List HrTimer) (x : HrTimer) : x ∈ insertSorted t0 l ↔ x = t0 ∨ x ∈ l := by
  rw [(insertSorted_ip_hh t0 l).mem_iff, List.mem_cons]
grind_pattern insertSorted_im_hh => x ∈ insertSorted t0 l
theorem insertSorted_il_hh (t0 : HrTimer) (l : List HrTimer) : (insertSorted t0 l).length = l.length + 1 := by
  rw [(insertSorted_ip_hh t0 l).length_eq, List.length_cons]
grind_pattern insertSorted_il_hh => (insertSorted t0 l).length
theorem NoDupNat_insertSorted_tid_in (t0 : HrTimer) (l : List HrTimer) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ t0.tid) : NoDupNat ((insertSorted t0 l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; refine ((insertSorted_ip_hh t0 l).map (·.tid)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem SortedByExpires_pw_hh (l : List HrTimer) : SortedByExpires l ↔ l.Pairwise (fun uu vv => uu.expires ≤ vv.expires) := by
  induction l with
  | nil => simp [SortedByExpires]
  | cons a t ih => first | (simp only [SortedByExpires, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedByExpires]
    | cons c u =>
      simp only [SortedByExpires] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedByExpires_sl_hh (l m : List HrTimer) (h : m.Sublist l) (h2 : SortedByExpires l) : SortedByExpires m := by
  rw [SortedByExpires_pw_hh] at *; exact h2.sublist h
theorem SortedByExpires_tail_sq (l : List HrTimer) (h : SortedByExpires l) : SortedByExpires l.tail := SortedByExpires_sl_hh _ _ (List.tail_sublist _) h
theorem SortedByExpires_dropLast_sq (l : List HrTimer) (h : SortedByExpires l) : SortedByExpires l.dropLast := SortedByExpires_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
--nohint nn
theorem mg (k c : Nat) (l : List HrTimer) : ∀ r, migrateInQueue k c l = some r → r.map (fun t => t.tid) = l.map (fun t => t.tid) ∧ r.map (fun t => t.expires) = l.map (fun t => t.expires) ∧ ∀ x ∈ r, x ∈ l ∨ ∃ y ∈ l, x = { y with cpu := c } := by
  induction l with
  | nil => intro r h; simp [migrateInQueue] at h
  | cons a t ih =>
    intro r h; simp only [migrateInQueue] at h; split at h
    · cases h; refine ⟨by simp, by simp, fun x hx => ?_⟩; rcases List.mem_cons.1 hx with g | g
      · exact Or.inr ⟨a, by simp, g⟩
      · exact Or.inl (by simp [g])
    · rw [Option.map_eq_some_iff] at h; obtain ⟨u, h1, h2⟩ := h; subst h2; have w := ih u h1; refine ⟨by simp [w.1], by simp [w.2.1], fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with g | g
      · exact Or.inl (by simp [g])
      · rcases w.2.2 x g with q | ⟨y, q1, q2⟩
        · exact Or.inl (by simp [q])
        · exact Or.inr ⟨y, by simp [q1], q2⟩
theorem sm (l r : List HrTimer) (h : r.map (fun t => t.expires) = l.map (fun t => t.expires)) (hs : SortedByExpires l) : SortedByExpires r := by
  rw [SortedByExpires_pw_hh] at *; have a := (List.pairwise_map (f := fun t : HrTimer => t.expires) (R := (· ≤ ·)) (l := l)).2 hs
  rw [← h] at a; exact List.pairwise_map.1 a
theorem mk (k c : Nat) (l : List HrTimer) : ∀ r, migrateInQueue k c l = some r → k ∈ l.map (fun t => t.tid) := by
  induction l with
  | nil => intro r h; simp [migrateInQueue] at h
  | cons a t ih => intro r h; simp only [migrateInQueue] at h; split at h
                   · rename_i e; simp at e; simp [e]
                   · rw [Option.map_eq_some_iff] at h; obtain ⟨u, h1, _⟩ := h; exact List.mem_cons_of_mem _ (ih u h1)
theorem mr (s : HrState) (t : HrTimer) (c : Nat) (h : ValidHr s) (e : s.running = some t) : (stepHr s (HrOp.migrateCpu t.tid c)).migratedTotal = s.migratedTotal := by
  simp only [stepHr]; split
  · rfl
  · split
    · rfl
    · rename_i r g; exfalso; have m := mk _ _ _ _ g; have q := (nn _).1 h.2.1; simp only [allHrIds, e] at q
      exact (List.nodup_cons.1 q).1 m
--nohint mk
--nohint mr
--nohint mg
--nohint sm

set_option maxHeartbeats 0 in
theorem step_ok (s : HrState) (op : HrOp) (h : ValidHr s) : ValidHr (stepHr s op) := by
  have hv0 := h
  simp only [ValidHr] at h
  cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHr]); (repeat' apply And.intro)))
  · grind [memNat, SortedByExpires, insertSorted, allHrIds, memNat_iff, memNat_f, memNat_app, insertSorted_ins_len, insertSorted_ins, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, memNat_app_or, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]
  · grind [NoDupNat, memNat, insertSorted, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, insertSorted_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_insertSorted_tid_in]
  · grind [memNat, insertSorted, allHrIds, memNat_iff, memNat_f, memNat_app, insertSorted_ins_len, insertSorted_ins, insertSorted_mem, memNat_app_or]
  · grind [memNat, allHrIds, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · omega
  · grind [memNat, insertSorted, allHrIds, memNat_iff, memNat_f, memNat_app, insertSorted_ins_len, insertSorted_ins, insertSorted_mem, memNat_app_or]
  · grind [SortedByExpires, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]
  · grind [NoDupNat, allHrIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · grind []
  · omega
  · omega
  · grind [SortedByExpires, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]
  · have q := (nn _).1 h.2.1; simp only [allHrIds, *] at q; simp at q ⊢; grind
  · have q := h.2.1; simp only [allHrIds, *] at q; rw [nn] at *; simp at q ⊢; grind
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [SortedByExpires, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]
  · grind [NoDupNat, allHrIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · grind []
  · grind []
  · omega
  · grind [SortedByExpires, removeTimer, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, SortedByExpires_removeTimer_xq, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]
  · grind [NoDupNat, removeTimer, allHrIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp]
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · omega
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · grind [SortedByExpires, removeTimer, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, SortedByExpires_removeTimer_xq, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]
  · grind [NoDupNat, removeTimer, allHrIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp]
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · omega
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · exact sm _ _ (mg _ _ _ _ (by assumption)).2.1 h.1
  · have q := h.2.1; have m := (mg _ _ _ _ (by assumption)).1; simp only [allHrIds] at *; rw [m]; exact q
  · intro x hx; rcases (mg _ _ _ _ (by assumption)).2.2 x hx with g | ⟨y, g1, g2⟩
    · exact h.2.2.1 x g
    · subst g2; have := h.2.2.1 y g1; exact ⟨this.1, by simp only; omega⟩
  · grind [migrateInQueue]
  · omega
  · have m := congrArg List.length (mg _ _ _ _ (by assumption)).1; simp only [List.length_map] at m; have := h.2.2.2.2.2; omega
theorem run_ok (ops : List HrOp) : ∀ s, ValidHr s → ValidHr (runHr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (numCpus : Nat) : ValidHr (initHr numCpus) := by
  first | (simp [ValidHr, initHr, NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]; done) | grind [ValidHr, initHr, NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq] | (simp [ValidHr, initHr, NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]; omega)
theorem reach_ok (numCpus : Nat) (ops : List HrOp) : ValidHr (runHr (initHr numCpus) ops) := run_ok ops _ (init_ok numCpus)
grind_pattern reach_ok => runHr (initHr numCpus) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHr, initHr, NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]; done) | grind [ValidHr, initHr, NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq] | (simp [ValidHr, initHr, NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]; omega))
  · grind [ValidHr, stepHr, NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]
  · grind [ValidHr, stepHr, NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]
  · grind [ValidHr, stepHr, NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]
  · (simp_all [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, initHr, stepHr, runHr, ValidHr, hrWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]; done)
  · (simp_all [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, initHr, stepHr, runHr, ValidHr, hrWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]; done)
  · grind [ValidHr, stepHr, NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]
  · exact mr _ _ _ (by assumption) (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, SortedByExpires, insertSorted, removeTimer, migrateInQueue, allHrIds, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByExpires_so, SortedByExpires_st, SortedByExpires_sa, insertSorted_mem, insertSorted_SortedByExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedByExpires_removeTimer_xq, NoDupNat_insertSorted_tid_in, SortedByExpires_tail_sq, SortedByExpires_dropLast_sq]))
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
