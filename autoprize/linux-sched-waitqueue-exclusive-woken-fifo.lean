/-
  AutoPrize (autoprize.org), problem linux-sched-waitqueue-exclusive-woken-fifo
  Accepted 2026-12-31, proof id 60251, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getWaiter_mem (k : Nat) (l : List WaitEntry) (e : WaitEntry) (h : getWaiter k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [getWaiter] | grind (splits := 20) [getWaiter, Option.isSome]
theorem getWaiter_none (k : Nat) (l : List WaitEntry) (h : getWaiter k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [getWaiter] | grind (splits := 20) [getWaiter, Option.isSome]
theorem getWaiter_isNone (k : Nat) (l : List WaitEntry) (h : (getWaiter k l).isSome = false) : getWaiter k l = none := by
  induction l <;> first | grind [getWaiter, Option.isSome] | grind (splits := 20) [getWaiter, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem insertNonExcl_ins_len (ne : WaitEntry) (l : List WaitEntry) : (insertNonExcl ne l).length = l.length + 1 := by
  induction l <;> first | grind [insertNonExcl] | grind (splits := 20) [insertNonExcl, Option.isSome]
theorem insertNonExcl_ins (ne : WaitEntry) (l : List WaitEntry) (x : WaitEntry) : x ∈ insertNonExcl ne l ↔ x = ne ∨ x ∈ l := by
  induction l <;> first | grind [insertNonExcl] | grind (splits := 20) [insertNonExcl, Option.isSome]
theorem NonExclBeforeExcl_insertNonExcl_p (ne : WaitEntry) (l : List WaitEntry) (h : NonExclBeforeExcl l) : NonExclBeforeExcl (insertNonExcl ne l) := by
  induction l <;> first | grind [insertNonExcl, NonExclBeforeExcl] | grind (splits := 20) [insertNonExcl, NonExclBeforeExcl, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getWaiter_gs (tid : Nat) (l : List WaitEntry) (x : WaitEntry) (h : getWaiter tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [getWaiter] | grind (splits := 20) [getWaiter, Option.isSome]
theorem getWaiter_gn (tid : Nat) (l : List WaitEntry) (h : getWaiter tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [getWaiter] | grind (splits := 20) [getWaiter, Option.isSome]
theorem firstUnwokenExcl_gs  (l : List WaitEntry) (x : WaitEntry) (h : firstUnwokenExcl  l = some x) : x ∈ l ∧ (x.exclusive && !x.woken) := by
  induction l <;> first | grind [firstUnwokenExcl] | grind (splits := 20) [firstUnwokenExcl, Option.isSome]
theorem firstUnwokenExcl_gn  (l : List WaitEntry) (h : firstUnwokenExcl  l = none) : ∀ x ∈ l, ¬(x.exclusive && !x.woken) := by
  induction l <;> first | grind [firstUnwokenExcl] | grind (splits := 20) [firstUnwokenExcl, Option.isSome]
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
theorem getWaiter_pk_hh (tid0 : Nat) (l : List WaitEntry) (e : WaitEntry) (h : getWaiter tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [getWaiter] at h
  | cons a0 t ih => first | grind [getWaiter] | (simp only [getWaiter] at h; (repeat' split at h) <;> grind)
grind_pattern getWaiter_pk_hh => getWaiter tid0 l, some e
theorem getWaiter_pk (tid0 : Nat) (l : List WaitEntry) (e : WaitEntry) (h : getWaiter tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getWaiter] at h
  | cons a0 t ih => first | grind [getWaiter] | (simp only [getWaiter] at h; (repeat' split at h) <;> grind)
theorem firstUnwokenExcl_pk_hh  (l : List WaitEntry) (e : WaitEntry) (h : firstUnwokenExcl  l = some e) : e ∈ l ∧ (e.exclusive && !e.woken) := by
  induction l generalizing e with
  | nil => simp [firstUnwokenExcl] at h
  | cons a0 t ih => first | grind [firstUnwokenExcl] | (simp only [firstUnwokenExcl] at h; (repeat' split at h) <;> grind)
grind_pattern firstUnwokenExcl_pk_hh => firstUnwokenExcl  l, some e
theorem firstUnwokenExcl_pk  (l : List WaitEntry) (e : WaitEntry) (h : firstUnwokenExcl  l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [firstUnwokenExcl] at h
  | cons a0 t ih => first | grind [firstUnwokenExcl] | (simp only [firstUnwokenExcl] at h; (repeat' split at h) <;> grind)
theorem insertNonExcl_ip_hh (ne0 : WaitEntry) (l : List WaitEntry) : (insertNonExcl ne0 l).Perm (ne0 :: l) := by
  induction l with
  | nil => simp [insertNonExcl]
  | cons a0 t ih => simp only [insertNonExcl]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertNonExcl_im_hh (ne0 : WaitEntry) (l : List WaitEntry) (x : WaitEntry) : x ∈ insertNonExcl ne0 l ↔ x = ne0 ∨ x ∈ l := by
  rw [(insertNonExcl_ip_hh ne0 l).mem_iff, List.mem_cons]
grind_pattern insertNonExcl_im_hh => x ∈ insertNonExcl ne0 l
theorem insertNonExcl_il_hh (ne0 : WaitEntry) (l : List WaitEntry) : (insertNonExcl ne0 l).length = l.length + 1 := by
  rw [(insertNonExcl_ip_hh ne0 l).length_eq, List.length_cons]
grind_pattern insertNonExcl_il_hh => (insertNonExcl ne0 l).length
theorem NoDupNat_insertNonExcl_tid_in (ne0 : WaitEntry) (l : List WaitEntry) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ ne0.tid) : NoDupNat ((insertNonExcl ne0 l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; refine ((insertNonExcl_ip_hh ne0 l).map (·.tid)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem StrictIncSeq_pw_hh (l : List WaitEntry) : StrictIncSeq l ↔ l.Pairwise (fun uu vv => uu.seq < vv.seq) := by
  induction l with
  | nil => simp [StrictIncSeq]
  | cons a t ih => first | (simp only [StrictIncSeq, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [StrictIncSeq]
    | cons c u =>
      simp only [StrictIncSeq] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem StrictIncSeq_sl_hh (l m : List WaitEntry) (h : m.Sublist l) (h2 : StrictIncSeq l) : StrictIncSeq m := by
  rw [StrictIncSeq_pw_hh] at *; exact h2.sublist h
theorem StrictIncSeq_tail_sq (l : List WaitEntry) (h : StrictIncSeq l) : StrictIncSeq l.tail := StrictIncSeq_sl_hh _ _ (List.tail_sublist _) h
theorem StrictIncSeq_dropLast_sq (l : List WaitEntry) (h : StrictIncSeq l) : StrictIncSeq l.dropLast := StrictIncSeq_sl_hh _ _ (List.dropLast_sublist _) h
--auto
abbrev W (r : Nat) (l : List WaitEntry) : List WaitEntry := (wakePass r l).1
theorem wc (r : Nat) (e : WaitEntry) (l : List WaitEntry) : ∃ r' e', W r (e :: l) = e' :: W r' l ∧ e'.tid = e.tid ∧ e'.exclusive = e.exclusive ∧ e'.seq = e.seq ∧ (e.exclusive = false → e'.woken = true) ∧
    ((e'.woken = e.woken ∧ (wakePass r (e :: l)).2 = (wakePass r' l).2) ∨ (e.woken = false ∧ e'.woken = true ∧ (wakePass r (e :: l)).2 = (wakePass r' l).2 + 1)) := by
  simp only [W, wakePass]; split
  · split
    · rename_i a b; exact ⟨r, e, rfl, rfl, rfl, rfl, fun _ => b, Or.inl ⟨rfl, rfl⟩⟩
    · rename_i a b; exact ⟨r, { e with woken := true }, rfl, rfl, rfl, rfl, fun _ => rfl, Or.inr ⟨by simpa using b, rfl, rfl⟩⟩
  · rename_i a; split
    · rename_i b; simp only [Bool.and_eq_true, Bool.not_eq_true'] at b; exact ⟨r - 1, { e with woken := true }, rfl, rfl, rfl, rfl, fun _ => rfl, Or.inr ⟨b.1, rfl, rfl⟩⟩
    · exact ⟨r, e, rfl, rfl, rfl, rfl, fun z => (a (by rw [z]; rfl)).elim, Or.inl ⟨rfl, rfl⟩⟩
theorem wm (r : Nat) (l : List WaitEntry) : ∀ x ∈ W r l, ∃ y ∈ l, x.tid = y.tid ∧ x.exclusive = y.exclusive ∧ x.seq = y.seq := by
  induction l generalizing r with
  | nil => intro x m; cases m
  | cons a t ih => obtain ⟨r', e', q, a1, a2, a3, _⟩ := wc r a t; intro x m; rw [q] at m; rcases List.mem_cons.1 m with m | m
                   · rw [m]; exact ⟨a, by simp, a1, a2, a3⟩
                   · obtain ⟨y, p, z⟩ := ih r' x m; exact ⟨y, List.mem_cons_of_mem _ p, z⟩
theorem wt (r : Nat) (l : List WaitEntry) : (W r l).map (·.tid) = l.map (·.tid) := by
  induction l generalizing r with
  | nil => rfl
  | cons a t ih => obtain ⟨r', e', q, a1, _⟩ := wc r a t; rw [q]; simp only [List.map_cons, a1]; rw [ih r']
theorem wn (r : Nat) (l : List WaitEntry) (h : NonExclBeforeExcl l) : NonExclBeforeExcl (W r l) := by
  induction l generalizing r with
  | nil => trivial
  | cons a t ih => obtain ⟨r', e', q, a1, a2, a3, _⟩ := wc r a t; rw [q]
                   refine ⟨fun e x m => ?_, ih r' h.2⟩; obtain ⟨y, p, z⟩ := wm r' t x m; rw [z.2.1]; exact h.1 (a2 ▸ e) y p
theorem wst (r : Nat) (l : List WaitEntry) (b : Bool) (h : StrictIncSeq (l.filter (fun e => e.exclusive == b))) : StrictIncSeq ((W r l).filter (fun e => e.exclusive == b)) := by
  induction l generalizing r with
  | nil => trivial
  | cons a t ih => obtain ⟨r', e', q, a1, a2, a3, _⟩ := wc r a t; rw [q]
                   by_cases z : (a.exclusive == b) = true
                   · rw [List.filter_cons_of_pos (p := fun e : WaitEntry => e.exclusive == b) z] at h
                     rw [List.filter_cons_of_pos (p := fun e : WaitEntry => e.exclusive == b) (by rw [a2]; exact z)]
                     refine ⟨fun x m => ?_, ih r' h.2⟩
                     obtain ⟨m, k⟩ := List.mem_filter.1 m; obtain ⟨y, p, w⟩ := wm r' t x m
                     rw [a3, w.2.2]; exact h.1 y (List.mem_filter.2 ⟨p, by rw [← w.2.1]; exact k⟩)
                   · rw [List.filter_cons_of_neg (p := fun e : WaitEntry => e.exclusive == b) z] at h
                     rw [List.filter_cons_of_neg (p := fun e : WaitEntry => e.exclusive == b) (by rw [a2]; exact z)]; exact ih r' h
theorem f1 (l : List WaitEntry) : l.filter (fun e => e.exclusive) = l.filter (fun e => e.exclusive == true) := List.filter_congr (fun x _ => by cases x.exclusive <;> rfl)
theorem f2 (l : List WaitEntry) : l.filter (fun e => !e.exclusive) = l.filter (fun e => e.exclusive == false) := List.filter_congr (fun x _ => by cases x.exclusive <;> rfl)
def b2 (b : Bool) : Nat := if b then 1 else 0
theorem cc (a : WaitEntry) (l : List WaitEntry) : countWoken (a :: l) = countWoken l + b2 a.woken := by simp only [countWoken, List.filter_cons, b2]; split <;> simp
theorem ce (a : WaitEntry) (l : List WaitEntry) : countWokenExcl (a :: l) = countWokenExcl l + b2 (a.exclusive && a.woken) := by simp only [countWokenExcl, List.filter_cons, b2]; split <;> simp
theorem cu (a : WaitEntry) (l : List WaitEntry) : countUnwokenExcl (a :: l) = countUnwokenExcl l + b2 (a.exclusive && !a.woken) := by simp only [countUnwokenExcl, List.filter_cons, b2]; split <;> simp
theorem ww (r : Nat) (l : List WaitEntry) : countWoken (W r l) = countWoken l + (wakePass r l).2 := by
  induction l generalizing r with
  | nil => rfl
  | cons a t ih => obtain ⟨r', e', q, _, _, _, _, z⟩ := wc r a t; rw [q, cc, cc, ih r']; rcases z with ⟨z, y⟩ | ⟨z, y, x⟩
                   · rw [z, y]; omega
                   · rw [z, y, x]; simp only [b2]; simp; omega
theorem wa (r : Nat) (l : List WaitEntry) : ∀ e ∈ W r l, e.exclusive = false → e.woken = true := by
  induction l generalizing r with
  | nil => intro x m; cases m
  | cons a t ih => obtain ⟨r', e', q, a1, a2, a3, a4, _⟩ := wc r a t; intro x m z; rw [q] at m; rcases List.mem_cons.1 m with m | m
                   · subst m; exact a4 (a2 ▸ z)
                   · exact ih r' x m z
theorem c0 (l : List WaitEntry) : countWokenExcl (W 0 l) = countWokenExcl l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [W, wakePass] at ih ⊢; cases h : a.exclusive <;> cases k : a.woken <;> simp [ce, h, k, ih]
theorem c1 (l : List WaitEntry) : countWokenExcl (W 1 l) = countWokenExcl l + (if 0 < countUnwokenExcl l then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a t ih => have i0 := c0 t; simp only [W, wakePass] at ih i0 ⊢; cases h : a.exclusive <;> cases k : a.woken <;> simp [ce, cu, h, k, ih, i0, b2] <;> omega
theorem gc (t : Nat) (a : WaitEntry) (l : List WaitEntry) : getWaiter t (a :: l) = if a.tid = t then some a else getWaiter t l := by simp only [getWaiter, beq_iff_eq]
theorem g0 (l : List WaitEntry) (t : Nat) (e : WaitEntry) (h : getWaiter t l = some e) (x : e.exclusive = true) (u : e.woken = false) : ∃ e', getWaiter t (W 0 l) = some e' ∧ e'.woken = false := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [W, wakePass] at ih ⊢; rw [gc] at h; by_cases z : a.tid = t
                   · rw [if_pos z] at h; cases h; exact ⟨e, by simp [x, u, gc, z], u⟩
                   · rw [if_neg z] at h; obtain ⟨e', p, q⟩ := ih h; refine ⟨e', ?_, q⟩; cases y : a.exclusive <;> cases k : a.woken <;> simp [gc, z, p]
theorem g1 (l : List WaitEntry) (n : NoDupNat (l.map (·.tid))) (e0 : WaitEntry) (h : firstUnwokenExcl l = some e0) : (∃ e', getWaiter e0.tid (W 1 l) = some e' ∧ e'.woken = true) ∧ ∀ t e, t ≠ e0.tid → getWaiter t l = some e → e.exclusive = true → e.woken = false → ∃ e', getWaiter t (W 1 l) = some e' ∧ e'.woken = false := by
  induction l with
  | nil => cases h
  | cons a r ih =>
    simp only [firstUnwokenExcl] at h; split at h
    · rename_i z; cases h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at z
      have w : W 1 (e0 :: r) = { e0 with woken := true } :: W 0 r := by simp [W, wakePass, z.1, z.2]
      rw [w]; refine ⟨⟨{ e0 with woken := true }, by simp [gc], rfl⟩, fun t e m g x u => ?_⟩
      rw [gc, if_neg (fun k => m k.symm)] at g ⊢; exact g0 _ _ _ g x u
    · rename_i z
      have m0 : e0 ∈ r := by
        clear ih n; induction r with
        | nil => cases h
        | cons b r ih => simp only [firstUnwokenExcl] at h; split at h
                         · cases h; simp
                         · exact List.mem_cons_of_mem _ (ih h)
      have w : ∃ a', W 1 (a :: r) = a' :: W 1 r ∧ a'.tid = a.tid := by
        simp only [W, wakePass]; cases y : a.exclusive <;> cases k : a.woken <;> simp [y, k] at z ⊢
      obtain ⟨a', w, w1⟩ := w; obtain ⟨p, q⟩ := ih n.2 h; rw [w]
      have k : a.tid ≠ e0.tid := fun k => n.1 (by show a.tid ∈ _; rw [k]; exact List.mem_map_of_mem (f := (·.tid)) m0)
      refine ⟨by rw [gc, w1, if_neg k]; exact p, fun t e m g x u => ?_⟩
      rw [gc] at g ⊢; rw [w1]; by_cases y : a.tid = t
      · rw [if_pos y] at g; cases g; exact (z (by simp [x, u])).elim
      · rw [if_neg y] at g ⊢; exact q t e m g x u
theorem ge (l : List WaitEntry) (n : NoDupNat (l.map (·.tid))) (e : WaitEntry) (m : e ∈ l) : getWaiter e.tid l = some e := by
  induction l with
  | nil => cases m
  | cons a r ih => rw [gc]; rcases List.mem_cons.1 m with m | m
                   · subst m; rw [if_pos rfl]
                   · rw [if_neg (fun k => n.1 (by show a.tid ∈ _; rw [k]; exact List.mem_map_of_mem (f := (·.tid)) m))]; exact ih n.2 m
theorem fq (l : List WaitEntry) (h : StrictIncSeq (l.filter (fun e => e.exclusive))) (e0 : WaitEntry) (f : firstUnwokenExcl l = some e0) : ∀ e ∈ l, e.exclusive = true → e.woken = false → e.tid ≠ e0.tid → e0.seq < e.seq := by
  induction l with
  | nil => cases f
  | cons a r ih =>
    simp only [firstUnwokenExcl] at f; intro e m x u d; split at f
    · rename_i z; cases f; simp only [Bool.and_eq_true] at z; rw [List.filter_cons_of_pos (p := fun e : WaitEntry => e.exclusive) z.1] at h
      rcases List.mem_cons.1 m with m | m
      · rw [m] at d; exact (d rfl).elim
      · exact h.1 e (List.mem_filter.2 ⟨m, x⟩)
    · rename_i z; rcases List.mem_cons.1 m with m | m
      · subst m; exact (z (by simp [x, u])).elim
      · refine ih ?_ f e m x u d; rw [List.filter_cons] at h; split at h
        · exact h.2
        · exact h
theorem sf (p : WaitEntry → Bool) (l : List WaitEntry) (h : StrictIncSeq l) : StrictIncSeq (l.filter p) := by
  induction l with
  | nil => trivial
  | cons a r ih => rw [List.filter_cons]; split
                   · exact ⟨fun x m => h.1 x (List.mem_filter.1 m).1, ih h.2⟩
                   · exact ih h.2
theorem fc (p q : WaitEntry → Bool) (l : List WaitEntry) : (l.filter q).filter p = (l.filter p).filter q := by rw [List.filter_filter, List.filter_filter]; congr; funext x; exact Bool.and_comm _ _
theorem fd (p : WaitEntry → Bool) (l : List WaitEntry) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((l.filter p).map (·.tid)) := by
  induction l with
  | nil => trivial
  | cons a r ih => rw [List.filter_cons]; split
                   · refine ⟨fun m => h.1 ?_, ih h.2⟩; obtain ⟨x, m, e⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨x, (List.mem_filter.1 m).1, e⟩
                   · exact ih h.2
theorem fn (p : WaitEntry → Bool) (l : List WaitEntry) (h : NonExclBeforeExcl l) : NonExclBeforeExcl (l.filter p) := by
  induction l with
  | nil => trivial
  | cons a r ih => rw [List.filter_cons]; split
                   · exact ⟨fun e x m => h.1 e x (List.mem_filter.1 m).1, ih h.2⟩
                   · exact ih h.2
theorem fk (t : Nat) (e : WaitEntry) (l : List WaitEntry) (n : NoDupNat (l.map (·.tid))) (g : getWaiter t l = some e) : countWoken (l.filter (fun x => x.tid != t)) + b2 e.woken = countWoken l := by
  induction l with
  | nil => cases g
  | cons a r ih => rw [gc] at g; split at g
                   · rename_i z; cases g; rw [List.filter_cons_of_neg (by simp [z]), cc]
                     rw [List.filter_eq_self.2 (fun x m => by simp only [bne_iff_ne, ne_eq]; exact fun k => n.1 (by show e.tid ∈ _; rw [z, ← k]; exact List.mem_map_of_mem (f := (·.tid)) m))]
                   · rename_i z; rw [List.filter_cons_of_pos (by simpa using z), cc, cc]; have := ih n.2 g; omega
theorem gn (t : Nat) (l : List WaitEntry) : getWaiter t (l.filter (fun x => x.tid != t)) = none := by
  induction l with
  | nil => rfl
  | cons a r ih => rw [List.filter_cons]; split
                   · rename_i z; rw [gc, if_neg (by simpa using z)]; exact ih
                   · exact ih
theorem gm (t : Nat) (l : List WaitEntry) (h : ¬ (getWaiter t l).isSome = true) : t ∉ l.map (·.tid) := by
  induction l with
  | nil => simp
  | cons a r ih => rw [gc] at h; split at h
                   · exact (h rfl).elim
                   · rename_i z; intro m; rcases List.mem_cons.1 m with m | m
                     · exact z m.symm
                     · exact ih h m
theorem im (n : WaitEntry) (l : List WaitEntry) (x : WaitEntry) (m : x ∈ insertNonExcl n l) : x = n ∨ x ∈ l := by
  induction l with
  | nil => exact Or.inl (List.mem_singleton.1 m)
  | cons a r ih => simp only [insertNonExcl] at m; split at m
                   · exact List.mem_cons.1 m
                   · rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact Or.inr (by simp)
                     · exact (ih m).imp id (List.mem_cons_of_mem _)
theorem ins (n : WaitEntry) (l : List WaitEntry) (x : n.exclusive = false) (u : n.woken = false) (h1 : NoDupNat (l.map (·.tid))) (t : n.tid ∉ l.map (·.tid)) (h2 : NonExclBeforeExcl l) :
    NoDupNat ((insertNonExcl n l).map (·.tid)) ∧ NonExclBeforeExcl (insertNonExcl n l) ∧ (insertNonExcl n l).filter (fun e => !e.exclusive) = l.filter (fun e => !e.exclusive) ++ [n] ∧
    (insertNonExcl n l).filter (fun e => e.exclusive) = l.filter (fun e => e.exclusive) ∧ countWoken (insertNonExcl n l) = countWoken l := by
  have nx : ∀ r : List WaitEntry, (n :: r).filter (fun e => e.exclusive) = r.filter (fun e => e.exclusive) := fun r => List.filter_cons_of_neg (by simp [x])
  have ny : ∀ r : List WaitEntry, (n :: r).filter (fun e => !e.exclusive) = n :: r.filter (fun e => !e.exclusive) := fun r => List.filter_cons_of_pos (by simp [x])
  induction l with
  | nil => refine ⟨⟨by simp, trivial⟩, ⟨fun e => (by rw [x] at e; cases e), trivial⟩, ny [], nx [], ?_⟩; simp only [insertNonExcl]; rw [cc, u]; rfl
  | cons a r ih =>
    simp only [insertNonExcl]; split
    · rename_i z; refine ⟨⟨t, h1⟩, ⟨fun e => (by rw [x] at e; cases e), h2⟩, ?_, nx _, by rw [cc, u]; rfl⟩
      have q : (a :: r).filter (fun e => !e.exclusive) = [] := List.filter_eq_nil_iff.2 (fun y m => by
        rcases List.mem_cons.1 m with m | m
        · rw [m, z]; decide
        · rw [h2.1 z y m]; decide)
      rw [ny, q]; rfl
    · rename_i z; have z : a.exclusive = false := by simpa using z
      obtain ⟨p1, p2, p3, p4, p5⟩ := ih h1.2 (fun m => t (List.mem_cons_of_mem _ m)) h2.2
      refine ⟨⟨fun m => ?_, p1⟩, ⟨fun e => (by rw [z] at e; cases e), p2⟩, ?_, ?_, by rw [cc, cc, p5]⟩
      · obtain ⟨y, m, e⟩ := List.mem_map.1 m; rcases im n r y m with m | m
        · subst m; exact t (by rw [show y.tid = a.tid from e]; simp)
        · exact h1.1 (List.mem_map.2 ⟨y, m, e⟩)
      · rw [List.filter_cons_of_pos (by simp [z]), List.filter_cons_of_pos (by simp [z]), p3]; rfl
      · rw [List.filter_cons_of_neg (by simp [z]), List.filter_cons_of_neg (by simp [z]), p4]
theorem ap (l : List WaitEntry) (n : WaitEntry) (h : StrictIncSeq l) (g : ∀ e ∈ l, e.seq < n.seq) : StrictIncSeq (l ++ [n]) := by
  induction l with
  | nil => exact ⟨fun _ m => (by cases m), trivial⟩
  | cons a r ih => refine ⟨fun x m => ?_, ih h.2 (fun e m => g e (List.mem_cons_of_mem _ m))⟩
                   rcases List.mem_append.1 m with m | m
                   · exact h.1 x m
                   · rw [List.mem_singleton.1 m]; exact g a (by simp)
theorem an (l : List WaitEntry) (n : WaitEntry) (x : n.exclusive = true) (h : NonExclBeforeExcl l) : NonExclBeforeExcl (l ++ [n]) := by
  induction l with
  | nil => exact ⟨fun _ _ m => (by cases m), trivial⟩
  | cons a r ih => refine ⟨fun e y m => ?_, ih h.2⟩; rcases List.mem_append.1 m with m | m
                   · exact h.1 e y m
                   · rw [List.mem_singleton.1 m]; exact x
theorem ad (l : List WaitEntry) (n : WaitEntry) (h : NoDupNat (l.map (·.tid))) (t : n.tid ∉ l.map (·.tid)) : NoDupNat ((l ++ [n]).map (·.tid)) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a r ih => refine ⟨fun m => ?_, ih h.2 (fun m => t (List.mem_cons_of_mem _ m))⟩
                   obtain ⟨y, m, e⟩ := List.mem_map.1 m; rcases List.mem_append.1 m with m | m
                   · exact h.1 (List.mem_map.2 ⟨y, m, e⟩)
                   · rw [List.mem_singleton.1 m] at e; exact t (by rw [show n.tid = a.tid from e]; simp)
theorem aw (l : List WaitEntry) (n : WaitEntry) (u : n.woken = false) : countWoken (l ++ [n]) = countWoken l := by
  simp [countWoken, List.filter_append, u]
theorem step_ok (s : WqState) (o : WqOp) (h : ValidWaitQueue s) : ValidWaitQueue (stepWq s o) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases o with
  | addWait t =>
    simp only [stepWq]; split
    · exact h0
    · rename_i z; obtain ⟨p1, p2, p3, p4, p5⟩ := ins { tid := t, exclusive := false, woken := false, seq := s.nextSeq } s.queue rfl rfl h1 (gm _ _ z) h3
      refine ⟨p1, fun x m => ?_, p2, ?_, ?_, ?_⟩
      · rcases im _ _ x m with m | m
        · rw [m]; exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (h2 x m)
      · show StrictIncSeq ((insertNonExcl _ s.queue).filter _); rw [p3]; exact ap _ _ h4 (fun e m => h2 e (List.mem_filter.1 m).1)
      · show StrictIncSeq ((insertNonExcl _ s.queue).filter _); rw [p4]; exact h5
      · show s.totalWoken = countWoken (insertNonExcl _ s.queue) + _ + _; rw [p5]; exact h6
  | addWaitExclusive t =>
    simp only [stepWq]; split
    · exact h0
    · rename_i z; refine ⟨ad _ _ h1 (gm _ _ z), fun x m => ?_, an _ _ rfl h3, ?_, ?_, ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact Nat.lt_succ_of_lt (h2 x m)
        · rw [List.mem_singleton.1 m]; exact Nat.lt_succ_self _
      · show StrictIncSeq ((s.queue ++ [_]).filter _); rw [List.filter_append, List.filter_cons_of_neg (by simp), List.filter_nil, List.append_nil]; exact h4
      · show StrictIncSeq ((s.queue ++ [_]).filter _); rw [List.filter_append, List.filter_cons_of_pos (by simp), List.filter_nil]; exact ap _ _ h5 (fun e m => h2 e (List.mem_filter.1 m).1)
      · show s.totalWoken = countWoken (s.queue ++ [_]) + _ + _; rw [aw _ _ rfl]; exact h6
  | wakeUp r =>
    refine ⟨?_, fun x m => ?_, wn r _ h3, ?_, ?_, ?_⟩
    · show NoDupNat ((W r s.queue).map (·.tid)); rw [wt]; exact h1
    · obtain ⟨y, p, z⟩ := wm r _ x m; rw [z.2.2]; exact h2 y p
    · show StrictIncSeq ((W r s.queue).filter _); rw [f2] at h4 ⊢; exact wst r _ _ h4
    · show StrictIncSeq ((W r s.queue).filter _); rw [f1] at h5 ⊢; exact wst r _ _ h5
    · show s.totalWoken + (wakePass r s.queue).2 = countWoken (W r s.queue) + s.consumedWakeCount + s.droppedWakeCount; rw [ww]; omega
  | waitWoken t =>
    simp only [stepWq]; split
    · exact h0
    · rename_i e g; split
      · rename_i u; refine ⟨fd _ _ h1, fun x m => h2 x (List.mem_filter.1 m).1, fn _ _ h3, by rw [fc]; exact sf _ _ h4, by rw [fc]; exact sf _ _ h5, ?_⟩
        have := fk t e _ h1 g; rw [u] at this; have this : _ + 1 = _ := this
        show s.totalWoken = countWoken (s.queue.filter (fun x => x.tid != t)) + (s.consumedWakeCount + 1) + s.droppedWakeCount; omega
      · exact h0
  | removeWait t =>
    simp only [stepWq]; split
    · exact h0
    · rename_i e g; refine ⟨fd _ _ h1, fun x m => h2 x (List.mem_filter.1 m).1, fn _ _ h3, by rw [fc]; exact sf _ _ h4, by rw [fc]; exact sf _ _ h5, ?_⟩
      have := fk t e _ h1 g
      show s.totalWoken = countWoken (s.queue.filter (fun x => x.tid != t)) + s.consumedWakeCount + (s.droppedWakeCount + b2 e.woken); omega
--nohint wc
--nohint wm
--nohint wt
--nohint wn
--nohint wst
--nohint f1
--nohint f2
--nohint b2
--nohint cc
--nohint ce
--nohint cu
--nohint ww
--nohint wa
--nohint c0
--nohint c1
--nohint gc
--nohint g0
--nohint g1
--nohint ge
--nohint fq
--nohint sf
--nohint fc
--nohint fd
--nohint fn
--nohint fk
--nohint gn
--nohint gm
--nohint im
--nohint ins
--nohint ap
--nohint an
--nohint ad
--nohint aw



theorem run_ok (ops : List WqOp) : ∀ s, ValidWaitQueue s → ValidWaitQueue (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidWaitQueue (initWq ) := by
  first | (simp [ValidWaitQueue, initWq, NoDupNat, getWaiter, insertNonExcl, wakePass, countWoken, countWokenExcl, countUnwokenExcl, firstUnwokenExcl, NonExclBeforeExcl, StrictIncSeq, getWaiter_mem, getWaiter_none, getWaiter_isNone, NoDupNat_append, insertNonExcl_ins_len, insertNonExcl_ins, NonExclBeforeExcl_insertNonExcl_p, NoDupNat_app, NoDupNat_cat, getWaiter_gs, getWaiter_gn, firstUnwokenExcl_gs, firstUnwokenExcl_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getWaiter_pk, firstUnwokenExcl_pk, NoDupNat_insertNonExcl_tid_in, StrictIncSeq_tail_sq, StrictIncSeq_dropLast_sq]; done) | grind [ValidWaitQueue, initWq, NoDupNat, getWaiter, insertNonExcl, wakePass, countWoken, countWokenExcl, countUnwokenExcl, firstUnwokenExcl, NonExclBeforeExcl, StrictIncSeq, getWaiter_mem, getWaiter_none, getWaiter_isNone, NoDupNat_append, insertNonExcl_ins_len, insertNonExcl_ins, NonExclBeforeExcl_insertNonExcl_p, NoDupNat_app, NoDupNat_cat, getWaiter_gs, getWaiter_gn, firstUnwokenExcl_gs, firstUnwokenExcl_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getWaiter_pk, firstUnwokenExcl_pk, NoDupNat_insertNonExcl_tid_in, StrictIncSeq_tail_sq, StrictIncSeq_dropLast_sq] | (simp [ValidWaitQueue, initWq, NoDupNat, getWaiter, insertNonExcl, wakePass, countWoken, countWokenExcl, countUnwokenExcl, firstUnwokenExcl, NonExclBeforeExcl, StrictIncSeq, getWaiter_mem, getWaiter_none, getWaiter_isNone, NoDupNat_append, insertNonExcl_ins_len, insertNonExcl_ins, NonExclBeforeExcl_insertNonExcl_p, NoDupNat_app, NoDupNat_cat, getWaiter_gs, getWaiter_gn, firstUnwokenExcl_gs, firstUnwokenExcl_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getWaiter_pk, firstUnwokenExcl_pk, NoDupNat_insertNonExcl_tid_in, StrictIncSeq_tail_sq, StrictIncSeq_dropLast_sq]; omega)
theorem reach_ok  (ops : List WqOp) : ValidWaitQueue (runWq (initWq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runWq (initWq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWaitQueue, initWq, NoDupNat, getWaiter, insertNonExcl, wakePass, countWoken, countWokenExcl, countUnwokenExcl, firstUnwokenExcl, NonExclBeforeExcl, StrictIncSeq, getWaiter_mem, getWaiter_none, getWaiter_isNone, NoDupNat_append, insertNonExcl_ins_len, insertNonExcl_ins, NonExclBeforeExcl_insertNonExcl_p, NoDupNat_app, NoDupNat_cat, getWaiter_gs, getWaiter_gn, firstUnwokenExcl_gs, firstUnwokenExcl_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getWaiter_pk, firstUnwokenExcl_pk, NoDupNat_insertNonExcl_tid_in, StrictIncSeq_tail_sq, StrictIncSeq_dropLast_sq]; done) | grind [ValidWaitQueue, initWq, NoDupNat, getWaiter, insertNonExcl, wakePass, countWoken, countWokenExcl, countUnwokenExcl, firstUnwokenExcl, NonExclBeforeExcl, StrictIncSeq, getWaiter_mem, getWaiter_none, getWaiter_isNone, NoDupNat_append, insertNonExcl_ins_len, insertNonExcl_ins, NonExclBeforeExcl_insertNonExcl_p, NoDupNat_app, NoDupNat_cat, getWaiter_gs, getWaiter_gn, firstUnwokenExcl_gs, firstUnwokenExcl_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getWaiter_pk, firstUnwokenExcl_pk, NoDupNat_insertNonExcl_tid_in, StrictIncSeq_tail_sq, StrictIncSeq_dropLast_sq] | (simp [ValidWaitQueue, initWq, NoDupNat, getWaiter, insertNonExcl, wakePass, countWoken, countWokenExcl, countUnwokenExcl, firstUnwokenExcl, NonExclBeforeExcl, StrictIncSeq, getWaiter_mem, getWaiter_none, getWaiter_isNone, NoDupNat_append, insertNonExcl_ins_len, insertNonExcl_ins, NonExclBeforeExcl_insertNonExcl_p, NoDupNat_app, NoDupNat_cat, getWaiter_gs, getWaiter_gn, firstUnwokenExcl_gs, firstUnwokenExcl_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getWaiter_pk, firstUnwokenExcl_pk, NoDupNat_insertNonExcl_tid_in, StrictIncSeq_tail_sq, StrictIncSeq_dropLast_sq]; omega))
  · rename_i m x; exact wa _ _ _ m x
  · exact c1 _
  · rename_i s h e0 f; exact (g1 _ h.1 e0 f).1
  · rename_i s h e0 f e m x u d; exact fq _ h.2.2.2.2.1 e0 f e m x u d
  · rename_i s h e0 f e m x u d; exact (g1 _ h.1 e0 f).2 e.tid e d (ge _ h.1 e m) x u
  · (simp_all [NoDupNat, getWaiter, insertNonExcl, wakePass, countWoken, countWokenExcl, countUnwokenExcl, firstUnwokenExcl, NonExclBeforeExcl, StrictIncSeq, initWq, stepWq, runWq, ValidWaitQueue, wqWitnessTrace, getWaiter_mem, getWaiter_none, getWaiter_isNone, NoDupNat_append, insertNonExcl_ins_len, insertNonExcl_ins, NonExclBeforeExcl_insertNonExcl_p, NoDupNat_app, NoDupNat_cat, getWaiter_gs, getWaiter_gn, firstUnwokenExcl_gs, firstUnwokenExcl_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getWaiter_pk, firstUnwokenExcl_pk, NoDupNat_insertNonExcl_tid_in, StrictIncSeq_tail_sq, StrictIncSeq_dropLast_sq]; done)
  · (simp_all [NoDupNat, getWaiter, insertNonExcl, wakePass, countWoken, countWokenExcl, countUnwokenExcl, firstUnwokenExcl, NonExclBeforeExcl, StrictIncSeq, initWq, stepWq, runWq, ValidWaitQueue, wqWitnessTrace, getWaiter_mem, getWaiter_none, getWaiter_isNone, NoDupNat_append, insertNonExcl_ins_len, insertNonExcl_ins, NonExclBeforeExcl_insertNonExcl_p, NoDupNat_app, NoDupNat_cat, getWaiter_gs, getWaiter_gn, firstUnwokenExcl_gs, firstUnwokenExcl_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getWaiter_pk, firstUnwokenExcl_pk, NoDupNat_insertNonExcl_tid_in, StrictIncSeq_tail_sq, StrictIncSeq_dropLast_sq]; done)
  · rename_i s t e h g u; simp only [stepWq, g, if_pos u]; exact gn _ _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
