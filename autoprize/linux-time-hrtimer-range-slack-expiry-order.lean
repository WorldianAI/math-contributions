/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-range-slack-expiry-order
  Accepted 2026-12-31, proof id 60041, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem insertSorted_ins_len (t : Hrtimer) (l : List Hrtimer) : (insertSorted t l).length = l.length + 1 := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_ins (t : Hrtimer) (l : List Hrtimer) (x : Hrtimer) : x ∈ insertSorted t l ↔ x = t ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem SortedByHard_so (a : Hrtimer) (l : List Hrtimer) : SortedByHard (a :: l) ↔ (∀ x ∈ l, a.hardExpires ≤ x.hardExpires) ∧ SortedByHard l := by
  induction l generalizing a <;> first | grind [SortedByHard] | grind (splits := 20) [SortedByHard, Option.isSome]
theorem SortedByHard_st (a : Hrtimer) (l : List Hrtimer) (h : SortedByHard (a :: l)) : SortedByHard l := by
  induction l <;> first | grind [SortedByHard] | grind (splits := 20) [SortedByHard, Option.isSome]
theorem SortedByHard_sa (b : Hrtimer) (l : List Hrtimer) (h : SortedByHard l) (h2 : ∀ x ∈ l, x.hardExpires ≤ b.hardExpires) : SortedByHard (l ++ [b]) := by
  induction l <;> first | grind [SortedByHard, SortedByHard_so] | grind (splits := 20) [SortedByHard, SortedByHard_so, Option.isSome]
theorem insertSorted_mem (r x : Hrtimer) (l : List Hrtimer) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_SortedByHard_si (r : Hrtimer) (l : List Hrtimer) (h : SortedByHard l) : SortedByHard (insertSorted r l) := by
  induction l <;> first | grind [insertSorted, SortedByHard, SortedByHard_so, insertSorted_mem] | grind (splits := 20) [insertSorted, SortedByHard, SortedByHard_so, insertSorted_mem, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem removeTimer_pm (k : Nat) (l : List Hrtimer) (x : Hrtimer) (h : x ∈ (removeTimer k l).1) : x ∈ l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pl (k : Nat) (l : List Hrtimer) (h : (removeTimer k l).2 = true) : (removeTimer k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pf (k : Nat) (l : List Hrtimer) (h : (removeTimer k l).2 = false) : (removeTimer k l).1 = l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem SortedByHard_removeTimer_pp (k : Nat) (l : List Hrtimer) (h : SortedByHard l) : SortedByHard (removeTimer k l).1 := by
  induction l <;> first | grind [removeTimer, SortedByHard, removeTimer_pm, SortedByHard_so] | grind (splits := 20) [removeTimer, SortedByHard, removeTimer_pm, SortedByHard_so, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_id_ap_id (a : Hrtimer) (l : List Hrtimer) (h : NoDupNat (l.map (·.id))) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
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
theorem NoDupNat_Hrtimer_id_uq_hh (l : List Hrtimer) (hn : NoDupNat (l.map (·.id))) (x y : Hrtimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Hrtimer_id_ax_hh (l : List Hrtimer) (a : Hrtimer) (hn : NoDupNat (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_ExpiredRec_id_uq_hh (l : List ExpiredRec) (hn : NoDupNat (l.map (·.id))) (x y : ExpiredRec) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_ExpiredRec_id_ax_hh (l : List ExpiredRec) (a : ExpiredRec) (hn : NoDupNat (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeTimer_xs_hh (id0 : Nat) (l : List Hrtimer) (h : (removeTimer id0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeTimer id0 l).1 = a ++ b ∧ (x.id == id0) := by
  induction l with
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
theorem removeTimer_xl (id0 : Nat) (l : List Hrtimer) (h : (removeTimer id0 l).2 = true) : (removeTimer id0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeTimer_xu (id0 : Nat) (l : List Hrtimer) (h : (removeTimer id0 l).2 = true) (y : Hrtimer) (hy : y ∈ (removeTimer id0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeTimer_id_xn_hh (id0 : Nat) (l : List Hrtimer) (h : (removeTimer id0 l).2 = true) (hn : (l.map (·.id)).Nodup) : ((removeTimer id0 l).1.map (·.id)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeTimer_id_xp (id0 : Nat) (l : List Hrtimer) (h : (removeTimer id0 l).2 = true) (hn : NoDupNat (l.map (·.id))) : NoDupNat ((removeTimer id0 l).1.map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeTimer_id_xn_hh (h := h) (hn := hn)
theorem SortedByHard_dm_hh (a : List Hrtimer) (x : Hrtimer) (b : List Hrtimer) (h : SortedByHard (a ++ x :: b)) : SortedByHard (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [SortedByHard] at h; exact h.2) | (cases b <;> grind [SortedByHard]) | grind [SortedByHard]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [SortedByHard] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, SortedByHard] at * <;> grind [SortedByHard]) | grind [SortedByHard]
theorem SortedByHard_removeTimer_xq (id0 : Nat) (l : List Hrtimer) (h : (removeTimer id0 l).2 = true) (hn : SortedByHard l) : SortedByHard (removeTimer id0 l).1 := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact SortedByHard_dm_hh _ _ _ hn
theorem removeTimer_xz (id0 : Nat) (l : List Hrtimer) (h : (removeTimer id0 l).2 = false) : (removeTimer id0 l).1 = l := by
  induction l with
  | nil => simp [removeTimer]
  | cons a0 t ih => simp only [removeTimer] at h ⊢; split <;> simp_all
theorem insertSorted_ip_hh (t0 : Hrtimer) (l : List Hrtimer) : (insertSorted t0 l).Perm (t0 :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a0 t ih => simp only [insertSorted]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSorted_im_hh (t0 : Hrtimer) (l : List Hrtimer) (x : Hrtimer) : x ∈ insertSorted t0 l ↔ x = t0 ∨ x ∈ l := by
  rw [(insertSorted_ip_hh t0 l).mem_iff, List.mem_cons]
grind_pattern insertSorted_im_hh => x ∈ insertSorted t0 l
theorem insertSorted_il_hh (t0 : Hrtimer) (l : List Hrtimer) : (insertSorted t0 l).length = l.length + 1 := by
  rw [(insertSorted_ip_hh t0 l).length_eq, List.length_cons]
grind_pattern insertSorted_il_hh => (insertSorted t0 l).length
theorem NoDupNat_insertSorted_id_in (t0 : Hrtimer) (l : List Hrtimer) (hn : NoDupNat (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ t0.id) : NoDupNat ((insertSorted t0 l).map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; refine ((insertSorted_ip_hh t0 l).map (·.id)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem SortedByHard_pw_hh (l : List Hrtimer) : SortedByHard l ↔ l.Pairwise (fun uu vv => uu.hardExpires ≤ vv.hardExpires) := by
  induction l with
  | nil => simp [SortedByHard]
  | cons a t ih => first | (simp only [SortedByHard, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedByHard]
    | cons c u =>
      simp only [SortedByHard] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedByHard_sl_hh (l m : List Hrtimer) (h : m.Sublist l) (h2 : SortedByHard l) : SortedByHard m := by
  rw [SortedByHard_pw_hh] at *; exact h2.sublist h
theorem SortedByHard_tail_sq (l : List Hrtimer) (h : SortedByHard l) : SortedByHard l.tail := SortedByHard_sl_hh _ _ (List.tail_sublist _) h
theorem SortedByHard_dropLast_sq (l : List Hrtimer) (h : SortedByHard l) : SortedByHard l.dropLast := SortedByHard_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
theorem ed (n : Nat) (l : List Hrtimer) : (expirePrefix n l).2.Sublist l ∧ (expirePrefix n l).1.length + (expirePrefix n l).2.length = l.length ∧ ∀ r ∈ (expirePrefix n l).1, r.softExpires ≤ r.fireTime := by
  induction l with
  | nil => simp [expirePrefix]
  | cons a t ih => simp only [expirePrefix]; split
                   · rename_i c; refine ⟨ih.1.cons _, by simp only [List.length_cons]; omega, fun r hr => ?_⟩
                     rcases List.mem_cons.1 hr with g | g
                     · rw [g]; simpa using c
                     · exact ih.2.2 r g
                   · simp
theorem es (n : Nat) (a : Hrtimer) (t : List Hrtimer) (h : a.softExpires ≤ n) : (expirePrefix n (a :: t)).2.length < (a :: t).length := by
  have := (ed n t).1.length_le; simp only [expirePrefix, h, decide_true, if_true, List.length_cons]; omega
--nohint nn
--nohint ed
--nohint es

set_option maxHeartbeats 0 in
theorem step_ok (s : HrtimerState) (op : HrtimerOp) (h : ValidHrtimer s) : ValidHrtimer (stepHrtimer s op) := by
  simp only [ValidHrtimer] at h
  cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHrtimer]); (repeat' apply And.intro)))
  · rw [nn, ((insertSorted_ip_hh _ _).map _).nodup_iff, List.map_cons, List.nodup_cons]; exact ⟨by have q := ‹¬(List.map _ _).contains _ = true›; rw [List.contains_iff_mem] at q; exact q, (nn _).1 h.1⟩
  · grind [SortedByHard, insertSorted, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, SortedByHard_tail_sq, SortedByHard_dropLast_sq]
  · grind [insertSorted, insertSorted_ins_len, insertSorted_ins, insertSorted_mem]
  · grind [insertSorted, insertSorted_ins_len, insertSorted_ins, insertSorted_mem]
  · omega
  · grind []
  · rw [nn]; exact ((nn _).1 h.1).sublist ((ed _ _).1.map _)
  · exact SortedByHard_sl_hh _ _ (ed _ _).1 h.2.1
  · intro t ht; exact h.2.2.1 t ((ed _ _).1.subset ht)
  · have := (ed s.now s.queue).2.1; have := h.2.2.2.1; omega
  · grind [expirePrefix]
  · intro r hr; rcases List.mem_append.1 hr with g | g
    · exact h.2.2.2.2.2 r g
    · exact (ed _ _).2.2 r g
  · grind [NoDupNat, removeTimer, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, removeTimer_xz]
  · grind [SortedByHard, removeTimer, SortedByHard_so, SortedByHard_st, SortedByHard_sa, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, removeTimer_xl, removeTimer_xu, SortedByHard_removeTimer_xq, removeTimer_xz, SortedByHard_tail_sq, SortedByHard_dropLast_sq]
  · grind [removeTimer, removeTimer_pm, removeTimer_pl, removeTimer_pf, removeTimer_xl, removeTimer_xu, removeTimer_xz]
  · grind [removeTimer, removeTimer_pm, removeTimer_pl, removeTimer_pf, removeTimer_xl, removeTimer_xu, removeTimer_xz]
  · omega
  · grind [removeTimer, removeTimer_pm, removeTimer_pl, removeTimer_pf, removeTimer_xl, removeTimer_xu, removeTimer_xz]
theorem run_ok (ops : List HrtimerOp) : ∀ s, ValidHrtimer s → ValidHrtimer (runHrtimer s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHrtimer (initHrtimer ) := by
  first | (simp [ValidHrtimer, initHrtimer, NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]; done) | grind [ValidHrtimer, initHrtimer, NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq] | (simp [ValidHrtimer, initHrtimer, NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]; omega)
theorem reach_ok  (ops : List HrtimerOp) : ValidHrtimer (runHrtimer (initHrtimer ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHrtimer (initHrtimer ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHrtimer, initHrtimer, NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]; done) | grind [ValidHrtimer, initHrtimer, NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq] | (simp [ValidHrtimer, initHrtimer, NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]; omega))
  · grind [ValidHrtimer, stepHrtimer, NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]
  · (simp_all [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, initHrtimer, stepHrtimer, runHrtimer, ValidHrtimer, hrtimerWitnessTrace, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]; done)
  · simp only [stepHrtimer]; rw [‹HrtimerState.queue _ = _›]; exact es _ _ _ (by assumption)
  · (simp_all [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, initHrtimer, stepHrtimer, runHrtimer, ValidHrtimer, hrtimerWitnessTrace, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]; done)
  · (simp_all [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, initHrtimer, stepHrtimer, runHrtimer, ValidHrtimer, hrtimerWitnessTrace, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedByHard, insertSorted, removeTimer, expirePrefix, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedByHard_removeTimer_pp, NoDupNat_id_ap_id, removeTimer_xl, removeTimer_xu, NoDupNat_removeTimer_id_xp, SortedByHard_removeTimer_xq, removeTimer_xz, NoDupNat_insertSorted_id_in, SortedByHard_tail_sq, SortedByHard_dropLast_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
