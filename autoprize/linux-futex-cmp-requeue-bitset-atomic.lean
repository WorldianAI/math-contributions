/-
  AutoPrize (autoprize.org), problem linux-futex-cmp-requeue-bitset-atomic
  Accepted 2026-12-31, proof id 60150, first solver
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
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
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
theorem countOn_app_add (uaddr : Nat) (l m : List FutexWaiter) : countOn uaddr (l ++ m) = countOn uaddr l + countOn uaddr m := by
  induction l <;> first | grind [countOn] | grind (splits := 20) [countOn, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : FutexWaiter) (l : List FutexWaiter) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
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
theorem NoDupNat_FutexWaiter_tid_uq_hh (l : List FutexWaiter) (hn : NoDupNat (l.map (·.tid))) (x y : FutexWaiter) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_FutexWaiter_tid_ax_hh (l : List FutexWaiter) (a : FutexWaiter) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem countOn_ml_hh (uaddr0 : Nat) (l : List FutexWaiter) (e : FutexWaiter) (h : e ∈ l) : countOn uaddr0 [e] ≤ countOn uaddr0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countOn]; omega
                    · have := ih g; simp only [countOn] at *; omega
grind_pattern countOn_ml_hh => countOn uaddr0 l, e ∈ l
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem wm (u v : Nat) (l : List (Nat × Nat)) : ∀ x, x ∈ (writeMem u v l).map Prod.fst → x = u ∨ x ∈ l.map Prod.fst := by
  induction l with
  | nil => intro x h; simp [writeMem] at h; exact Or.inl h
  | cons a t ih =>
    obtain ⟨p, q⟩ := a; intro x h; simp only [writeMem] at h; split at h
    · rcases List.mem_cons.1 h with g | g
      · exact Or.inl g
      · exact Or.inr (List.mem_cons_of_mem _ g)
    · rcases List.mem_cons.1 h with g | g
      · exact Or.inr (by rw [g]; simp)
      · exact (ih x g).imp id (List.mem_cons_of_mem _)
theorem wn (u v : Nat) (l : List (Nat × Nat)) (h : (l.map Prod.fst).Nodup) : ((writeMem u v l).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [writeMem]
  | cons a t ih =>
    obtain ⟨p, q⟩ := a; rw [List.map_cons, List.nodup_cons] at h; simp only [writeMem]; split
    · rename_i c; simp at c; rw [List.map_cons, List.nodup_cons, ← c]; exact h
    · rename_i c; simp at c; rw [List.map_cons, List.nodup_cons]; refine ⟨fun g => ?_, ih h.2⟩
      rcases wm _ _ _ _ g with z | z
      · exact c z
      · exact h.1 z
theorem wl (u b : Nat) (l : List FutexWaiter) : ∀ n, (wakeBitsetLoop u n b l).2.Sublist l ∧ (wakeBitsetLoop u n b l).1 + (wakeBitsetLoop u n b l).2.length = l.length ∧ ∀ w ∈ l, (w.uaddr ≠ u ∨ w.bitset &&& b = 0) → w ∈ (wakeBitsetLoop u n b l).2 := by
  induction l with
  | nil => intro n; exact ⟨List.Sublist.refl _, rfl, fun w hw => by simp at hw⟩
  | cons a t ih =>
    intro n; simp only [wakeBitsetLoop]; split
    · rename_i c; simp at c; obtain ⟨i1, i2, i3⟩ := ih (n - 1); refine ⟨i1.cons _, by simp only [List.length_cons]; omega, fun w hw e => ?_⟩
      rcases List.mem_cons.1 hw with g | g
      · subst g; rcases e with e | e
        · exact absurd c.1.2 e
        · exact absurd e c.2
      · exact i3 w g e
    · obtain ⟨i1, i2, i3⟩ := ih n; refine ⟨i1.cons_cons _, by simp only [List.length_cons]; omega, fun w hw e => ?_⟩
      rcases List.mem_cons.1 hw with g | g
      · simp [g]
      · exact List.mem_cons_of_mem _ (i3 w g e)
theorem rq (u1 u2 : Nat) (n : ¬ u1 = u2) (l : List FutexWaiter) : ∀ p q x y z, requeueLoop u1 u2 p q l = (x, y, z) → x = min p (countOn u1 l) ∧ y = min q (countOn u1 l - x) ∧ countOn u1 z = countOn u1 l - x - y ∧ countOn u2 z = countOn u2 l + y ∧ x + z.length = l.length ∧ (z.map (fun w => w.tid)).Sublist (l.map (fun w => w.tid)) ∧ ∀ w ∈ z, ∃ w' ∈ l, w'.bitset = w.bitset := by
  induction l with
  | nil => intro p q x y z h; simp [requeueLoop] at h; obtain ⟨h1, h2, h3⟩ := h; subst h1 h2 h3; simp [countOn]
  | cons a t ih =>
    intro p q x y z h; simp only [requeueLoop] at h
    have up : ∀ z' : List FutexWaiter, (∀ w ∈ z', ∃ w' ∈ t, w'.bitset = w.bitset) → ∀ w ∈ z', ∃ w' ∈ a :: t, w'.bitset = w.bitset := fun z' k w hw => by obtain ⟨w', k1, k2⟩ := k w hw; exact ⟨w', List.mem_cons_of_mem _ k1, k2⟩
    have n1 : (u1 == u2) = false := by simpa using n
    have n2 : (u2 == u1) = false := by simpa using fun e : u2 = u1 => n e.symm
    split at h
    · rename_i c; have c' : a.uaddr = u1 := by simpa using c
      split at h
      · rcases e : requeueLoop u1 u2 (p - 1) q t with ⟨x', y', z'⟩; rw [e] at h; cases h; obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih _ _ _ _ _ e
        simp only [countOn, c', n1, beq_self_eq_true, if_true, Bool.false_eq_true, if_false, List.length_cons, List.map_cons]
        exact ⟨by omega, by omega, by omega, by omega, by omega, i6.cons _, up _ i7⟩
      · split at h
        · rcases e : requeueLoop u1 u2 0 (q - 1) t with ⟨x', y', z'⟩; rw [e] at h; cases h; obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih _ _ _ _ _ e
          simp only [countOn, c', n1, n2, beq_self_eq_true, if_true, Bool.false_eq_true, if_false, List.length_cons, List.map_cons]
          exact ⟨by omega, by omega, by omega, by omega, by omega, i6.cons_cons _, List.forall_mem_cons.2 ⟨⟨a, by simp, rfl⟩, up _ i7⟩⟩
        · rcases e : requeueLoop u1 u2 0 0 t with ⟨x', y', z'⟩; rw [e] at h; cases h; obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih _ _ _ _ _ e
          simp only [countOn, c', n1, n2, beq_self_eq_true, if_true, Bool.false_eq_true, if_false, List.length_cons, List.map_cons]
          exact ⟨by omega, by omega, by omega, by omega, by omega, i6.cons_cons _, List.forall_mem_cons.2 ⟨⟨a, by simp, rfl⟩, up _ i7⟩⟩
    · rename_i c; have c' : (a.uaddr == u1) = false := by simpa using c
      rcases e : requeueLoop u1 u2 p q t with ⟨x', y', z'⟩; rw [e] at h; cases h; obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih _ _ _ _ _ e
      simp only [countOn, c', Bool.false_eq_true, if_false, List.length_cons, List.map_cons]
      exact ⟨by omega, by omega, by omega, by omega, by omega, i6.cons_cons _, List.forall_mem_cons.2 ⟨⟨a, by simp, rfl⟩, up _ i7⟩⟩
theorem cq (s : FutexState) (u1 u2 nw nr c : Nat) (n : u1 ≠ u2) (e : readMem u1 s.mem = c) : (stepFutex s (.futexCmpRequeue u1 u2 nw nr c)) = { s with waiters := (requeueLoop u1 u2 nw nr s.waiters).2.2, wokenTotal := s.wokenTotal + (requeueLoop u1 u2 nw nr s.waiters).1, requeuedTotal := s.requeuedTotal + (requeueLoop u1 u2 nw nr s.waiters).2.1 } := by
  simp only [stepFutex]; rw [if_neg (by simpa using n), if_neg (by simp [e])]
--nohint nn
--nohint wm
--nohint wn
--nohint wl
--nohint rq
--nohint cq

set_option maxHeartbeats 0 in
theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  simp only [ValidFutex] at h
  cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutex]); (repeat' apply And.intro)))
  · have q := h.1; rw [nn] at q ⊢; exact wn _ _ _ q
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind []
  · omega
  · grind [NoDupNat, memNat, readMem, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id]
  · grind [NoDupNat, memNat, readMem, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id]
  · grind [memNat, readMem, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [memNat, readMem, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · have q := h.2.1; rw [nn] at q ⊢; exact q.sublist ((wl _ _ _ _).1.map _)
  · exact fun w hw => h.2.2.1 w ((wl _ _ _ _).1.subset hw)
  · rename_i u m b _; have q : (wakeBitsetLoop u m b s.waiters).1 + (wakeBitsetLoop u m b s.waiters).2.length = s.waiters.length := (wl u b s.waiters m).2.1; have r := h.2.2.2
    have t : (wakeBitsetLoop u m b s.waiters).2.length + (s.wokenTotal + (wakeBitsetLoop u m b s.waiters).1) = s.waitedTotal := by omega
    exact t
  · grind [NoDupNat, readMem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · rename_i u1 u2 a b _ n _; have q := rq u1 u2 (by simpa using n) s.waiters a b _ _ _ rfl; have w := h.2.1; rw [nn] at w ⊢; exact w.sublist q.2.2.2.2.2.1
  · rename_i u1 u2 a b _ n _; have q := rq u1 u2 (by simpa using n) s.waiters a b _ _ _ rfl; intro w hw; obtain ⟨w', k1, k2⟩ := q.2.2.2.2.2.2 w hw; rw [← k2]; exact h.2.2.1 w' k1
  · rename_i u1 u2 a b _ n _; have q : (requeueLoop u1 u2 a b s.waiters).1 + (requeueLoop u1 u2 a b s.waiters).2.2.length = s.waiters.length := (rq u1 u2 (by simpa using n) s.waiters a b _ _ _ rfl).2.2.2.2.1; have r := h.2.2.2
    have t : (requeueLoop u1 u2 a b s.waiters).2.2.length + (s.wokenTotal + (requeueLoop u1 u2 a b s.waiters).1) = s.waitedTotal := by omega
    exact t
theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutex (initFutex ) := by
  first | (simp [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]; done) | grind [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id] | (simp [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]; omega)
theorem reach_ok  (ops : List FutexOp) : ValidFutex (runFutex (initFutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutex (initFutex ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]; done) | grind [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id] | (simp [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]; omega))
  · (simp_all [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]; done)
  · (simp_all [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]; done)
  · (simp_all [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]; done)
  · (simp_all [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]; done)
  · (simp_all [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]; done)
  · (simp_all [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]; done)
  · rename_i s u1 u2 nw nr c n e; have q := rq u1 u2 n s.waiters nw nr _ _ _ rfl; rw [cq _ _ _ _ _ _ n e, q.1]; try rfl
  · rename_i s u1 u2 nw nr c n e; have q := rq u1 u2 n s.waiters nw nr _ _ _ rfl; rw [cq _ _ _ _ _ _ n e, q.2.1, q.1]; try rfl
  · rename_i s u1 u2 nw nr c n e; have q := rq u1 u2 n s.waiters nw nr _ _ _ rfl; rw [cq _ _ _ _ _ _ n e, q.2.2.1, q.2.1, q.1]; try rfl
  · rename_i s u1 u2 nw nr c n e; have q := rq u1 u2 n s.waiters nw nr _ _ _ rfl; rw [cq _ _ _ _ _ _ n e, q.2.2.2.1, q.2.1, q.1]; try rfl
  · rename_i s u mw bs w hw e; simp only [stepFutex]; split
    · exact hw
    · exact (wl _ _ _ _).2.2 w hw e
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, readMem, writeMem, countOn, wakeBitsetLoop, requeueLoop, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countOn_app_add, NoDupNat_tid_ap_id]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
