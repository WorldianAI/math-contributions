/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-expiry-slack-cancel
  Accepted 2026-12-31, proof id 60254, first solver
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
theorem insertByHard_ins_len (t : HrTimer) (l : List HrTimer) : (insertByHard t l).length = l.length + 1 := by
  induction l <;> first | grind [insertByHard] | grind (splits := 20) [insertByHard, Option.isSome]
theorem insertByHard_ins (t : HrTimer) (l : List HrTimer) (x : HrTimer) : x ∈ insertByHard t l ↔ x = t ∨ x ∈ l := by
  induction l <;> first | grind [insertByHard] | grind (splits := 20) [insertByHard, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem SortedAscHard_so (a : HrTimer) (l : List HrTimer) : SortedAscHard (a :: l) ↔ (∀ x ∈ l, a.hardExp ≤ x.hardExp) ∧ SortedAscHard l := by
  induction l generalizing a <;> first | grind [SortedAscHard] | grind (splits := 20) [SortedAscHard, Option.isSome]
theorem SortedAscHard_st (a : HrTimer) (l : List HrTimer) (h : SortedAscHard (a :: l)) : SortedAscHard l := by
  induction l <;> first | grind [SortedAscHard] | grind (splits := 20) [SortedAscHard, Option.isSome]
theorem SortedAscHard_sa (b : HrTimer) (l : List HrTimer) (h : SortedAscHard l) (h2 : ∀ x ∈ l, x.hardExp ≤ b.hardExp) : SortedAscHard (l ++ [b]) := by
  induction l <;> first | grind [SortedAscHard, SortedAscHard_so] | grind (splits := 20) [SortedAscHard, SortedAscHard_so, Option.isSome]
theorem insertByHard_mem (r x : HrTimer) (l : List HrTimer) (h : x ∈ insertByHard r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertByHard] | grind (splits := 20) [insertByHard, Option.isSome]
theorem insertByHard_SortedAscHard_si (r : HrTimer) (l : List HrTimer) (h : SortedAscHard l) : SortedAscHard (insertByHard r l) := by
  induction l <;> first | grind [insertByHard, SortedAscHard, SortedAscHard_so, insertByHard_mem] | grind (splits := 20) [insertByHard, SortedAscHard, SortedAscHard_so, insertByHard_mem, Option.isSome]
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
theorem NoDupNat_tid_ap_id (a : HrTimer) (l : List HrTimer) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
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
theorem NoDupNat_HrTimer_tid_uq_hh (l : List HrTimer) (hn : NoDupNat (l.map (·.tid))) (x y : HrTimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_HrTimer_tid_ax_hh (l : List HrTimer) (a : HrTimer) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_HrTimer_hardExp_uq_hh (l : List HrTimer) (hn : NoDupNat (l.map (·.hardExp))) (x y : HrTimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.hardExp = y.hardExp) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_HrTimer_hardExp_ax_hh (l : List HrTimer) (a : HrTimer) (hn : NoDupNat (l.map (·.hardExp))) (h : ∀ y ∈ l, y.hardExp ≠ a.hardExp) : NoDupNat ((l ++ [a]).map (·.hardExp)) := by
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
theorem removeTimer_hardExp_xn_hh (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) (hn : (l.map (·.hardExp)).Nodup) : (r.map (·.hardExp)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeTimer_hardExp_xp (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.hardExp))) : NoDupNat (r.map (·.hardExp)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeTimer_hardExp_xn_hh (h := h) (hn := hn)
theorem SortedAscHard_dm_hh (a : List HrTimer) (x : HrTimer) (b : List HrTimer) (h : SortedAscHard (a ++ x :: b)) : SortedAscHard (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [SortedAscHard] at h; exact h.2) | (cases b <;> grind [SortedAscHard]) | grind [SortedAscHard]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [SortedAscHard] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, SortedAscHard] at * <;> grind [SortedAscHard]) | grind [SortedAscHard]
theorem SortedAscHard_removeTimer_xq (tid0 : Nat) (l : List HrTimer) (x : HrTimer) (r : List HrTimer) (h : (removeTimer tid0 l) = some (x, r)) (hn : SortedAscHard l) : SortedAscHard r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact SortedAscHard_dm_hh _ _ _ hn
theorem insertByHard_ip_hh (t0 : HrTimer) (l : List HrTimer) : (insertByHard t0 l).Perm (t0 :: l) := by
  induction l with
  | nil => simp [insertByHard]
  | cons a0 t ih => simp only [insertByHard]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertByHard_im_hh (t0 : HrTimer) (l : List HrTimer) (x : HrTimer) : x ∈ insertByHard t0 l ↔ x = t0 ∨ x ∈ l := by
  rw [(insertByHard_ip_hh t0 l).mem_iff, List.mem_cons]
grind_pattern insertByHard_im_hh => x ∈ insertByHard t0 l
theorem insertByHard_il_hh (t0 : HrTimer) (l : List HrTimer) : (insertByHard t0 l).length = l.length + 1 := by
  rw [(insertByHard_ip_hh t0 l).length_eq, List.length_cons]
grind_pattern insertByHard_il_hh => (insertByHard t0 l).length
theorem NoDupNat_insertByHard_tid_in (t0 : HrTimer) (l : List HrTimer) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ t0.tid) : NoDupNat ((insertByHard t0 l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; refine ((insertByHard_ip_hh t0 l).map (·.tid)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem NoDupNat_insertByHard_hardExp_in (t0 : HrTimer) (l : List HrTimer) (hn : NoDupNat (l.map (·.hardExp))) (h : ∀ y ∈ l, y.hardExp ≠ t0.hardExp) : NoDupNat ((insertByHard t0 l).map (·.hardExp)) := by
  rw [NoDupNat_n_hh] at hn ⊢; refine ((insertByHard_ip_hh t0 l).map (·.hardExp)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem SortedAscHard_pw_hh (l : List HrTimer) : SortedAscHard l ↔ l.Pairwise (fun uu vv => uu.hardExp ≤ vv.hardExp) := by
  induction l with
  | nil => simp [SortedAscHard]
  | cons a t ih => first | (simp only [SortedAscHard, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedAscHard]
    | cons c u =>
      simp only [SortedAscHard] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedAscHard_sl_hh (l m : List HrTimer) (h : m.Sublist l) (h2 : SortedAscHard l) : SortedAscHard m := by
  rw [SortedAscHard_pw_hh] at *; exact h2.sublist h
theorem SortedAscHard_tail_sq (l : List HrTimer) (h : SortedAscHard l) : SortedAscHard l.tail := SortedAscHard_sl_hh _ _ (List.tail_sublist _) h
theorem SortedAscHard_dropLast_sq (l : List HrTimer) (h : SortedAscHard l) : SortedAscHard l.dropLast := SortedAscHard_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem mn (x : Nat) (l : List Nat) (h : ¬memNat x l = true) : x ∉ l := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [memNat] at h; split at h
                   · exact absurd rfl h
                   · rename_i c; simp at c; simp only [List.mem_cons, not_or]; exact ⟨c, ih h⟩
theorem ip (x : HrTimer) (l : List HrTimer) : (insertByHard x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a t ih => simp only [insertByHard]; split
                   · exact List.Perm.refl _
                   · exact (ih.cons a).trans (List.Perm.swap _ _ _)
theorem so (l : List HrTimer) : SortedAscHard l ↔ l.Pairwise (fun a b => a.hardExp ≤ b.hardExp) := by
  induction l with
  | nil => simp [SortedAscHard]
  | cons a t ih =>
    cases t with
    | nil => simp [SortedAscHard]
    | cons b r =>
      simp only [SortedAscHard]; rw [ih, List.pairwise_cons (a := a)]; constructor
      · intro h; refine ⟨fun x hx => ?_, h.2⟩
        rcases List.mem_cons.1 hx with g | g
        · rw [g]; exact h.1
        · exact Nat.le_trans h.1 ((List.pairwise_cons.1 h.2).1 x g)
      · intro h; exact ⟨h.1 b (by simp), h.2⟩
theorem si (x : HrTimer) (l : List HrTimer) (h : SortedAscHard l) : SortedAscHard (insertByHard x l) := by
  rw [so] at h ⊢
  induction l with
  | nil => simp [insertByHard]
  | cons a t ih =>
    rw [List.pairwise_cons] at h; simp only [insertByHard]; split
    · rename_i c; rw [List.pairwise_cons]; refine ⟨fun y hy => ?_, List.pairwise_cons.2 h⟩
      rcases List.mem_cons.1 hy with g | g
      · rw [g]; exact c
      · exact Nat.le_trans c (h.1 y g)
    · rename_i c; rw [List.pairwise_cons]; refine ⟨fun y hy => ?_, ih h.2⟩
      rcases List.mem_cons.1 ((ip x t).mem_iff.1 hy) with g | g
      · rw [g]; omega
      · exact h.1 y g
def up (n : Nat) (t : HrTimer) : Option HrTimer :=
  if t.softExp ≤ n then (if t.period == 0 then none else some { tid := t.tid, softExp := n + t.period, hardExp := n + t.period + (t.hardExp - t.softExp), period := t.period }) else some t
theorem fp (n : Nat) (l : List HrTimer) : (fireDue n l).2.2.Perm (l.filterMap (up n)) ∧ SortedAscHard (fireDue n l).2.2 ∧ (fireDue n l).2.2.length + (fireDue n l).2.1 = l.length := by
  induction l with
  | nil => exact ⟨List.Perm.refl _, trivial, rfl⟩
  | cons a t ih =>
    rcases e : fireDue n t with ⟨p, q, r⟩; rw [e] at ih; obtain ⟨i1, i2, i3⟩ := ih; simp only at i1 i2 i3
    by_cases c : a.softExp ≤ n
    · by_cases d : (a.period == 0) = true
      · rw [List.filterMap_cons_none (by simp only [up, if_pos c, if_pos d])]
        simp only [fireDue, e, if_pos c, if_pos d, List.length_cons]; exact ⟨i1, i2, by omega⟩
      · rw [List.filterMap_cons_some (by simp only [up, if_pos c, if_neg d]; rfl)]
        simp only [fireDue, e, if_pos c, if_neg d, List.length_cons]
        refine ⟨(ip _ _).trans (i1.cons _), si _ _ i2, ?_⟩
        rw [(ip _ _).length_eq, List.length_cons]; omega
    · rw [List.filterMap_cons_some (by simp only [up, if_neg c]; rfl)]
      simp only [fireDue, e, if_neg c, List.length_cons]
      refine ⟨(ip _ _).trans (i1.cons _), si _ _ i2, ?_⟩
      rw [(ip _ _).length_eq, List.length_cons]; omega
theorem ut (n : Nat) (l : List HrTimer) : ((l.filterMap (up n)).map (fun t => t.tid)).Sublist (l.map (fun t => t.tid)) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih =>
    by_cases c : a.softExp ≤ n
    · by_cases d : (a.period == 0) = true
      · rw [List.filterMap_cons_none (by simp only [up, if_pos c, if_pos d])]; exact ih.cons _
      · rw [List.filterMap_cons_some (by simp only [up, if_pos c, if_neg d]; rfl)]; exact ih.cons_cons _
    · rw [List.filterMap_cons_some (by simp only [up, if_neg c]; rfl)]; exact ih.cons_cons _
theorem st (s : HrBaseState) (n : Nat) (h : s.now ≤ n) : (stepHrBase s (.runQueues n)).active = (fireDue n s.active).2.2 := by
  simp only [stepHrBase]; rw [if_neg (by omega)]
--nohint nn
--nohint mn
--nohint ip
--nohint so
--nohint si
--nohint up
--nohint fp
--nohint ut
--nohint st

set_option maxHeartbeats 0 in
theorem step_ok (s : HrBaseState) (op : HrOp) (h : ValidHrBase s) : ValidHrBase (stepHrBase s op) := by
  simp only [ValidHrBase] at h
  cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHrBase]); (repeat' apply And.intro)))
  · have q := h.1; rw [nn] at q ⊢; rw [((ip _ _).map (fun t : HrTimer => t.tid)).nodup_iff, List.map_cons, List.nodup_cons]; exact ⟨mn _ _ (by assumption), q⟩
  · grind [memNat, insertByHard, SortedAscHard, memNat_iff, memNat_f, memNat_app, insertByHard_ins_len, insertByHard_ins, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, memNat_app_or, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]
  · grind [memNat, insertByHard, memNat_iff, memNat_f, memNat_app, insertByHard_ins_len, insertByHard_ins, insertByHard_mem, memNat_app_or]
  · grind [memNat, insertByHard, memNat_iff, memNat_f, memNat_app, insertByHard_ins_len, insertByHard_ins, insertByHard_mem, memNat_app_or]
  · grind [NoDupNat, removeTimer, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp]
  · grind [SortedAscHard, removeTimer, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, SortedAscHard_removeTimer_xq, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · have q := h.1; rw [nn] at q ⊢; rw [((fp _ _).1.map (fun t : HrTimer => t.tid)).nodup_iff]; exact q.sublist (ut _ _)
  · exact (fp _ _).2.1
  · intro x hx; obtain ⟨y, y1, y2⟩ := List.mem_filterMap.1 ((fp _ _).1.mem_iff.1 hx); have q := h.2.2.1 y y1
    simp only [up] at y2; split at y2
    · split at y2
      · cases y2
      · cases y2; exact Nat.le_add_right _ _
    · cases y2; exact q
  · rename_i n _; have q := (fp n s.active).2.2; have r := h.2.2.2
    have t : (fireDue n s.active).2.2.length + s.canceledTotal + (s.finishedTotal + (fireDue n s.active).2.1) = s.startedTotal := by omega
    exact t
theorem run_ok (ops : List HrOp) : ∀ s, ValidHrBase s → ValidHrBase (runHrBase s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHrBase (initHrBase ) := by
  first | (simp [ValidHrBase, initHrBase, NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]; done) | grind [ValidHrBase, initHrBase, NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq] | (simp [ValidHrBase, initHrBase, NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]; omega)
theorem reach_ok  (ops : List HrOp) : ValidHrBase (runHrBase (initHrBase ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHrBase (initHrBase ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHrBase, initHrBase, NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]; done) | grind [ValidHrBase, initHrBase, NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq] | (simp [ValidHrBase, initHrBase, NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]; omega))
  · grind [ValidHrBase, stepHrBase, NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]
  · rename_i s n v e t ht; rw [st _ _ e] at ht; obtain ⟨y, y1, y2⟩ := List.mem_filterMap.1 ((fp _ _).1.mem_iff.1 ht)
    simp only [up] at y2; split at y2
    · split at y2
      · cases y2
      · rename_i d; simp at d; cases y2; show n < n + y.period; omega
    · cases y2; omega
  · rename_i s n v e t ht f; rw [st _ _ e]; exact (fp _ _).1.mem_iff.2 (List.mem_filterMap.2 ⟨t, ht, by simp only [up]; rw [if_neg (by omega)]⟩)
  · rename_i s n t v e ht f g; rw [st _ _ e]
    refine ⟨{ tid := t.tid, softExp := n + t.period, hardExp := n + t.period + (t.hardExp - t.softExp), period := t.period }, (fp _ _).1.mem_iff.2 (List.mem_filterMap.2 ⟨t, ht, ?_⟩), rfl, rfl, rfl⟩
    simp only [up]; rw [if_pos f, if_neg (by simp; omega)]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrBase]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, insertByHard, SortedAscHard, removeTimer, fireDue, memNat_iff, memNat_f, memNat_app, NoDupNat_append, insertByHard_ins_len, insertByHard_ins, NoDupNat_app, NoDupNat_cat, SortedAscHard_so, SortedAscHard_st, SortedAscHard_sa, insertByHard_mem, insertByHard_SortedAscHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, NoDupNat_removeTimer_hardExp_xp, SortedAscHard_removeTimer_xq, NoDupNat_insertByHard_tid_in, NoDupNat_insertByHard_hardExp_in, SortedAscHard_tail_sq, SortedAscHard_dropLast_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
