/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-expiry-slack-monotonic
  Accepted 2026-12-31, proof id 60066, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findTimer_mem (k : Nat) (l : List Hrtimer) (e : Hrtimer) (h : findTimer k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [findTimer] | grind (splits := 20) [findTimer, Option.isSome]
theorem findTimer_none (k : Nat) (l : List Hrtimer) (h : findTimer k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [findTimer] | grind (splits := 20) [findTimer, Option.isSome]
theorem findTimer_isNone (k : Nat) (l : List Hrtimer) (h : (findTimer k l).isSome = false) : findTimer k l = none := by
  induction l <;> first | grind [findTimer, Option.isSome] | grind (splits := 20) [findTimer, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem insertHrtimer_ins_len (t : Hrtimer) (l : List Hrtimer) : (insertHrtimer t l).length = l.length + 1 := by
  induction l <;> first | grind [insertHrtimer] | grind (splits := 20) [insertHrtimer, Option.isSome]
theorem insertHrtimer_ins (t : Hrtimer) (l : List Hrtimer) (x : Hrtimer) : x ∈ insertHrtimer t l ↔ x = t ∨ x ∈ l := by
  induction l <;> first | grind [insertHrtimer] | grind (splits := 20) [insertHrtimer, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findTimer_gs (tid : Nat) (l : List Hrtimer) (x : Hrtimer) (h : findTimer tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [findTimer] | grind (splits := 20) [findTimer, Option.isSome]
theorem findTimer_gn (tid : Nat) (l : List Hrtimer) (h : findTimer tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [findTimer] | grind (splits := 20) [findTimer, Option.isSome]
theorem SortedBySoft_so (a : Hrtimer) (l : List Hrtimer) : SortedBySoft (a :: l) ↔ (∀ x ∈ l, a.softExpires ≤ x.softExpires) ∧ SortedBySoft l := by
  induction l generalizing a <;> first | grind [SortedBySoft] | grind (splits := 20) [SortedBySoft, Option.isSome]
theorem SortedBySoft_st (a : Hrtimer) (l : List Hrtimer) (h : SortedBySoft (a :: l)) : SortedBySoft l := by
  induction l <;> first | grind [SortedBySoft] | grind (splits := 20) [SortedBySoft, Option.isSome]
theorem SortedBySoft_sa (b : Hrtimer) (l : List Hrtimer) (h : SortedBySoft l) (h2 : ∀ x ∈ l, x.softExpires ≤ b.softExpires) : SortedBySoft (l ++ [b]) := by
  induction l <;> first | grind [SortedBySoft, SortedBySoft_so] | grind (splits := 20) [SortedBySoft, SortedBySoft_so, Option.isSome]
theorem insertHrtimer_mem (r x : Hrtimer) (l : List Hrtimer) (h : x ∈ insertHrtimer r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertHrtimer] | grind (splits := 20) [insertHrtimer, Option.isSome]
theorem insertHrtimer_SortedBySoft_si (r : Hrtimer) (l : List Hrtimer) (h : SortedBySoft l) : SortedBySoft (insertHrtimer r l) := by
  induction l <;> first | grind [insertHrtimer, SortedBySoft, SortedBySoft_so, insertHrtimer_mem] | grind (splits := 20) [insertHrtimer, SortedBySoft, SortedBySoft_so, insertHrtimer_mem, Option.isSome]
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
theorem NoDupNat_tid_ap_id (a : Hrtimer) (l : List Hrtimer) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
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
theorem NoDupNat_Hrtimer_tid_uq_hh (l : List Hrtimer) (hn : NoDupNat (l.map (·.tid))) (x y : Hrtimer) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Hrtimer_tid_ax_hh (l : List Hrtimer) (a : Hrtimer) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_FiredRecord_tid_uq_hh (l : List FiredRecord) (hn : NoDupNat (l.map (·.tid))) (x y : FiredRecord) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_FiredRecord_tid_ax_hh (l : List FiredRecord) (a : FiredRecord) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeTimer_xs_hh (tid0 : Nat) (l : List Hrtimer) (x : Hrtimer) (r : List Hrtimer) (h : (removeTimer tid0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.tid == tid0) := by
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
theorem removeTimer_xl (tid0 : Nat) (l : List Hrtimer) (x : Hrtimer) (r : List Hrtimer) (h : (removeTimer tid0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeTimer_xm (tid0 : Nat) (l : List Hrtimer) (x : Hrtimer) (r : List Hrtimer) (h : (removeTimer tid0 l) = some (x, r)) : x ∈ l ∧ (x.tid == tid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeTimer_xu (tid0 : Nat) (l : List Hrtimer) (x : Hrtimer) (r : List Hrtimer) (h : (removeTimer tid0 l) = some (x, r)) (y : Hrtimer) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeTimer_xv (tid0 : Nat) (l : List Hrtimer) (x : Hrtimer) (r : List Hrtimer) (h : (removeTimer tid0 l) = some (x, r)) (y : Hrtimer) (hy : y ∈ l) (hc : ¬ (y.tid == tid0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem removeTimer_tid_xn_hh (tid0 : Nat) (l : List Hrtimer) (x : Hrtimer) (r : List Hrtimer) (h : (removeTimer tid0 l) = some (x, r)) (hn : (l.map (·.tid)).Nodup) : (r.map (·.tid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeTimer_tid_xp (tid0 : Nat) (l : List Hrtimer) (x : Hrtimer) (r : List Hrtimer) (h : (removeTimer tid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.tid))) : NoDupNat (r.map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeTimer_tid_xn_hh (h := h) (hn := hn)
theorem SortedBySoft_dm_hh (a : List Hrtimer) (x : Hrtimer) (b : List Hrtimer) (h : SortedBySoft (a ++ x :: b)) : SortedBySoft (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [SortedBySoft] at h; exact h.2) | (cases b <;> grind [SortedBySoft]) | grind [SortedBySoft]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [SortedBySoft] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, SortedBySoft] at * <;> grind [SortedBySoft]) | grind [SortedBySoft]
theorem SortedBySoft_removeTimer_xq (tid0 : Nat) (l : List Hrtimer) (x : Hrtimer) (r : List Hrtimer) (h : (removeTimer tid0 l) = some (x, r)) (hn : SortedBySoft l) : SortedBySoft r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeTimer_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact SortedBySoft_dm_hh _ _ _ hn
theorem findTimer_pk_hh (tid0 : Nat) (l : List Hrtimer) (e : Hrtimer) (h : findTimer tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [findTimer] at h
  | cons a0 t ih => first | grind [findTimer] | (simp only [findTimer] at h; (repeat' split at h) <;> grind)
grind_pattern findTimer_pk_hh => findTimer tid0 l, some e
theorem findTimer_pk (tid0 : Nat) (l : List Hrtimer) (e : Hrtimer) (h : findTimer tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findTimer] at h
  | cons a0 t ih => first | grind [findTimer] | (simp only [findTimer] at h; (repeat' split at h) <;> grind)
theorem expireUpTo_p2_hh (now0 : Nat) (l : List Hrtimer) (x : Hrtimer) : x ∈ l ↔ x ∈ (expireUpTo now0 l).1 ∨ x ∈ (expireUpTo now0 l).2 := by
  induction l with
  | nil => simp [expireUpTo]
  | cons a0 t ih => simp only [expireUpTo]; first | grind [] | (split <;> grind [])
grind_pattern expireUpTo_p2_hh => x ∈ (expireUpTo now0 l).1
grind_pattern expireUpTo_p2_hh => x ∈ (expireUpTo now0 l).2
theorem expireUpTo_pn_hh (now0 : Nat) (l : List Hrtimer) : (expireUpTo now0 l).1.length + (expireUpTo now0 l).2.length = l.length := by
  induction l with
  | nil => simp [expireUpTo]
  | cons a0 t ih => simp only [expireUpTo]; first | grind [] | (split <;> grind [])
grind_pattern expireUpTo_pn_hh => (expireUpTo now0 l).1
theorem expireUpTo_c10_hh (now0 : Nat) (l : List Hrtimer) : ∀ x ∈ (expireUpTo now0 l).1, (x.softExpires ≤ now0) := by
  induction l with
  | nil => simp [expireUpTo]
  | cons a0 t ih => simp only [expireUpTo]; first | grind | (split <;> grind)
grind_pattern expireUpTo_c10_hh => x ∈ (expireUpTo now0 l).1
theorem insertHrtimer_ip_hh (t0 : Hrtimer) (l : List Hrtimer) : (insertHrtimer t0 l).Perm (t0 :: l) := by
  induction l with
  | nil => simp [insertHrtimer]
  | cons a0 t ih => simp only [insertHrtimer]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertHrtimer_im_hh (t0 : Hrtimer) (l : List Hrtimer) (x : Hrtimer) : x ∈ insertHrtimer t0 l ↔ x = t0 ∨ x ∈ l := by
  rw [(insertHrtimer_ip_hh t0 l).mem_iff, List.mem_cons]
grind_pattern insertHrtimer_im_hh => x ∈ insertHrtimer t0 l
theorem insertHrtimer_il_hh (t0 : Hrtimer) (l : List Hrtimer) : (insertHrtimer t0 l).length = l.length + 1 := by
  rw [(insertHrtimer_ip_hh t0 l).length_eq, List.length_cons]
grind_pattern insertHrtimer_il_hh => (insertHrtimer t0 l).length
theorem NoDupNat_insertHrtimer_tid_in (t0 : Hrtimer) (l : List Hrtimer) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ t0.tid) : NoDupNat ((insertHrtimer t0 l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; refine ((insertHrtimer_ip_hh t0 l).map (·.tid)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem SortedBySoft_pw_hh (l : List Hrtimer) : SortedBySoft l ↔ l.Pairwise (fun uu vv => uu.softExpires ≤ vv.softExpires) := by
  induction l with
  | nil => simp [SortedBySoft]
  | cons a t ih => first | (simp only [SortedBySoft, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedBySoft]
    | cons c u =>
      simp only [SortedBySoft] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedBySoft_sl_hh (l m : List Hrtimer) (h : m.Sublist l) (h2 : SortedBySoft l) : SortedBySoft m := by
  rw [SortedBySoft_pw_hh] at *; exact h2.sublist h
theorem SortedBySoft_tail_sq (l : List Hrtimer) (h : SortedBySoft l) : SortedBySoft l.tail := SortedBySoft_sl_hh _ _ (List.tail_sublist _) h
theorem SortedBySoft_dropLast_sq (l : List Hrtimer) (h : SortedBySoft l) : SortedBySoft l.dropLast := SortedBySoft_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
--nohint nn
theorem ed (n : Nat) (l : List Hrtimer) : (expireUpTo n l).2.Sublist l := by
  induction l with
  | nil => simp [expireUpTo]
  | cons a t ih => simp only [expireUpTo]; split
                   · exact ih.cons _
                   · exact List.Sublist.refl _
theorem eg (n : Nat) (l : List Hrtimer) (h : SortedBySoft l) : ∀ t ∈ (expireUpTo n l).2, n < t.softExpires := by
  rw [SortedBySoft_pw_hh] at h; induction l with
  | nil => simp [expireUpTo]
  | cons a t ih => rw [List.pairwise_cons] at h; simp only [expireUpTo]; split
                   · exact ih h.2
                   · intro x hx; rcases List.mem_cons.1 hx with g | g
                     · rw [g]; omega
                     · have := h.1 x g; omega
theorem fr (k : Nat) (l : List Hrtimer) (t : Hrtimer) (h : findTimer k l = some t) : t.tid = k ∧ ∃ r, removeTimer k l = some (t, r) := by
  induction l with
  | nil => simp [findTimer] at h
  | cons a u ih => simp only [findTimer] at h; simp only [removeTimer]; split at h
                   · cases h; rename_i c; simp [c]; simpa using c
                   · rename_i c; obtain ⟨e1, r, e⟩ := ih h; simp [c, e, e1]
theorem rn (k : Nat) (l r : List Hrtimer) (t : Hrtimer) (h : removeTimer k l = some (t, r)) (hn : (l.map (fun t => t.tid)).Nodup) : (t.tid :: r.map (fun t => t.tid)).Nodup := by
  obtain ⟨a, b, h1, h2, _⟩ := removeTimer_xs_hh (h := h); subst h1; subst h2
  rw [show t.tid :: (a ++ b).map (fun t => t.tid) = (t :: (a ++ b)).map (fun t => t.tid) from rfl]
  exact ((List.perm_middle.map _).nodup_iff).1 hn
--nohint ed
--nohint eg
--nohint fr
--nohint rn

set_option maxHeartbeats 0 in
theorem step_ok (s : HrtimerState) (op : HrtimerOp) (h : ValidHrtimer s) : ValidHrtimer (stepHrtimer s op) := by
  simp only [ValidHrtimer] at h
  cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHrtimer]); (repeat' apply And.intro)))
  · grind [NoDupNat, findTimer, insertHrtimer, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, insertHrtimer_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, findTimer_pk, NoDupNat_insertHrtimer_tid_in]
  · grind [SortedBySoft, findTimer, insertHrtimer, findTimer_mem, findTimer_none, findTimer_isNone, insertHrtimer_ins_len, insertHrtimer_ins, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, findTimer_pk, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]
  · grind [findTimer, insertHrtimer, findTimer_mem, findTimer_none, findTimer_isNone, insertHrtimer_ins_len, insertHrtimer_ins, findTimer_gs, findTimer_gn, insertHrtimer_mem, findTimer_pk]
  · grind [findTimer, findTimer_mem, findTimer_none, findTimer_isNone, findTimer_gs, findTimer_gn, findTimer_pk]
  · grind [findTimer, insertHrtimer, findTimer_mem, findTimer_none, findTimer_isNone, insertHrtimer_ins_len, insertHrtimer_ins, findTimer_gs, findTimer_gn, insertHrtimer_mem, findTimer_pk]
  · omega
  · grind [NoDupNat, removeTimer, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp]
  · grind [SortedBySoft, removeTimer, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, SortedBySoft_removeTimer_xq, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · omega
  · rw [nn]; exact ((nn _).1 h.1).sublist ((ed _ _).map _)
  · exact SortedBySoft_sl_hh _ _ (ed _ _) h.2.1
  · grind [expireUpTo]
  · grind [expireUpTo]
  · grind [expireUpTo]
  · grind [expireUpTo]
  · rw [nn, ((insertHrtimer_ip_hh _ _).map _).nodup_iff]; have q := rn _ _ _ _ ‹removeTimer _ s.queue = _› ((nn _).1 h.1); exact q
  · grind [SortedBySoft, insertHrtimer, removeTimer, insertHrtimer_ins_len, insertHrtimer_ins, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, SortedBySoft_removeTimer_xq, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]
  · grind [insertHrtimer, removeTimer, insertHrtimer_ins_len, insertHrtimer_ins, insertHrtimer_mem, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · grind [removeTimer, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · grind [insertHrtimer, removeTimer, insertHrtimer_ins_len, insertHrtimer_ins, insertHrtimer_mem, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv]
  · omega
theorem run_ok (ops : List HrtimerOp) : ∀ s, ValidHrtimer s → ValidHrtimer (runHrtimer s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHrtimer (initHrtimer ) := by
  first | (simp [ValidHrtimer, initHrtimer, NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]; done) | grind [ValidHrtimer, initHrtimer, NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq] | (simp [ValidHrtimer, initHrtimer, NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]; omega)
theorem reach_ok  (ops : List HrtimerOp) : ValidHrtimer (runHrtimer (initHrtimer ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHrtimer (initHrtimer ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHrtimer, initHrtimer, NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]; done) | grind [ValidHrtimer, initHrtimer, NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq] | (simp [ValidHrtimer, initHrtimer, NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]; omega))
  · (simp_all [NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, initHrtimer, stepHrtimer, runHrtimer, ValidHrtimer, hrtimerWitnessTrace, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]; done)
  · grind [ValidHrtimer, stepHrtimer, NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]
  · exact eg _ _ (by assumption) _ (by assumption)
  · exact SortedBySoft_sl_hh _ _ (ed _ _) (by assumption)
  · obtain ⟨e1, r, e⟩ := fr _ _ _ (by assumption); simp only [stepHrtimer]; rw [if_neg (by simp; omega), e]
    exact ⟨_, (insertHrtimer_im_hh _ _ _).2 (Or.inl rfl), e1, rfl, by simp only; omega⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHrtimer]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedBySoft, findTimer, insertHrtimer, removeTimer, expireUpTo, findTimer_mem, findTimer_none, findTimer_isNone, NoDupNat_append, insertHrtimer_ins_len, insertHrtimer_ins, NoDupNat_app, NoDupNat_cat, findTimer_gs, findTimer_gn, SortedBySoft_so, SortedBySoft_st, SortedBySoft_sa, insertHrtimer_mem, insertHrtimer_SortedBySoft_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeTimer_xl, removeTimer_xm, removeTimer_xu, removeTimer_xv, NoDupNat_removeTimer_tid_xp, SortedBySoft_removeTimer_xq, findTimer_pk, NoDupNat_insertHrtimer_tid_in, SortedBySoft_tail_sq, SortedBySoft_dropLast_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
