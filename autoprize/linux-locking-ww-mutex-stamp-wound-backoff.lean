/-
  AutoPrize (autoprize.org), problem linux-locking-ww-mutex-stamp-wound-backoff
  Accepted 2026-12-31, proof id 60198, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
theorem pickOldest_pk_hh  (l : List WwTask) (e : WwTask) (h : pickOldest  l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [pickOldest] at h
  | cons a0 t ih => first | grind [pickOldest] | (simp only [pickOldest] at h; (repeat' split at h) <;> grind)
grind_pattern pickOldest_pk_hh => pickOldest  l, some e
theorem pickOldest_pk  (l : List WwTask) (e : WwTask) (h : pickOldest  l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [pickOldest] at h
  | cons a0 t ih => first | grind [pickOldest] | (simp only [pickOldest] at h; (repeat' split at h) <;> grind)
--auto
theorem nn (l : List WwTask) : NoDupTask l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupTask]
  | cons a t ih => simp only [NoDupTask, List.nodup_cons, ih]
def LV (W : WwTask → Bool) (k : WwLock) : Prop := NoDupTask (optTask k.owner ++ k.waiters) ∧ ∀ w, w ∈ k.waiters → ∃ o, k.owner = some o ∧ stamp w < stamp o ∧ W o = true
theorem vv (s : WwState) : ValidWw s ↔ LV (getWounded s) s.l0 ∧ LV (getWounded s) s.l1 ∧ (if s.l0.owner.isSome then 1 else 0) + (if s.l1.owner.isSome then 1 else 0) + s.unlockTotal = s.acqTotal ∧ s.l0.waiters.length + s.l1.waiters.length + s.wakeTotal + s.waitBounceTotal = s.waitEnqTotal := by
  constructor
  · intro h; exact ⟨⟨h.1 .l0, h.2.1 .l0⟩, ⟨h.1 .l1, h.2.1 .l1⟩, h.2.2⟩
  · intro h; exact ⟨fun l => (by cases l; exact h.1.1; exact h.2.1.1), fun l => (by cases l; exact h.1.2; exact h.2.1.2), h.2.2⟩
theorem mo (W V : WwTask → Bool) (k : WwLock) (g : ∀ t, W t = true → V t = true) (h : LV W k) : LV V k := ⟨h.1, fun w m => by obtain ⟨o, a, b, c⟩ := h.2 w m; exact ⟨o, a, b, g o c⟩⟩
theorem nw (W : WwTask → Bool) (k : WwLock) (h : LV W k) (e : k.owner = none) : k.waiters = [] := List.eq_nil_iff_forall_not_mem.2 (fun w m => by obtain ⟨o, a, _⟩ := h.2 w m; rw [e] at a; cases a)
theorem aq (W V : WwTask → Bool) (k : WwLock) (h : LV W k) (e : k.owner = none) (o : Option WwTask) : LV V ⟨o, k.waiters⟩ := by
  rw [nw W k h e]; exact ⟨by cases o; exact trivial; exact ⟨by simp, trivial⟩, fun w m => (by cases m)⟩
theorem en (W V : WwTask → Bool) (k : WwLock) (h : LV W k) (g : ∀ t, W t = true → V t = true) (o t : WwTask) (e : k.owner = some o) (c : ¬ k.waiters.contains t = true) (l : stamp t < stamp o) (v : V o = true) : LV V ⟨k.owner, k.waiters ++ [t]⟩ := by
  have h1 := h.1; have h2 := h.2; rw [e] at h1 h2 ⊢; have c : t ∉ k.waiters := by simpa using c
  have n : t ≠ o := fun z => by rw [z] at l; exact Nat.lt_irrefl _ l
  refine ⟨?_, fun w m => ?_⟩
  · rw [nn] at h1 ⊢; show ((o :: k.waiters) ++ [t]).Nodup; exact List.nodup_append.2 ⟨h1, by simp, fun a ha b hb z => by rw [List.mem_singleton] at hb; rw [hb] at z; rw [z] at ha; exact (List.mem_cons.1 ha).elim n c⟩
  · rcases List.mem_append.1 m with q | q
    · obtain ⟨p, a, b, d⟩ := h2 w q; exact ⟨p, a, b, g p d⟩
    · rw [List.mem_singleton.1 q]; exact ⟨o, rfl, l, v⟩
theorem ho (V : WwTask → Bool) (o : Option WwTask) : LV V ⟨o, []⟩ := ⟨by cases o; exact trivial; exact ⟨by simp, trivial⟩, fun w m => (by cases m)⟩
theorem pn (l : List WwTask) (h : pickOldest l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t => simp only [pickOldest] at h; split at h
                · cases h
                · split at h <;> cases h
theorem pm (l : List WwTask) : ∀ b, pickOldest l = some b → b ∈ l ∧ ∀ w ∈ l, stamp b ≤ stamp w := by
  induction l with
  | nil => intro b h; cases h
  | cons a t ih =>
    intro b h; simp only [pickOldest] at h; split at h
    · rename_i e; cases h; rw [pn t e]; exact ⟨by simp, fun w m => by rw [List.mem_singleton.1 m]; exact Nat.le_refl _⟩
    · rename_i c e; have q := ih c e; split at h
      · rename_i d; have d : stamp a ≤ stamp c := by simpa using d
        cases h; exact ⟨by simp, List.forall_mem_cons.2 ⟨Nat.le_refl _, fun w m => Nat.le_trans d (q.2 w m)⟩⟩
      · rename_i d; have d : ¬ stamp a ≤ stamp c := by simpa using d
        cases h; exact ⟨List.mem_cons_of_mem _ q.1, List.forall_mem_cons.2 ⟨by omega, q.2⟩⟩
theorem step_ok (s : WwState) (op : WwOp) (h : ValidWw s) : ValidWw (stepWw s op) := by
  have h0 := h; rw [vv] at h; obtain ⟨h1, h2, h3, h4⟩ := h
  cases op with
  | lockWw l t =>
    simp only [stepWw]; split
    · exact h0
    · split
      · exact h0
      · rename_i c; split
        · rename_i e; rw [vv]; cases l with
          | l0 => have e : s.l0.owner = none := e
                  rw [e] at h3; refine ⟨aq _ _ _ h1 e _, mo _ _ _ (fun t z => by cases t <;> exact z) h2, ?_, h4⟩; have h3 : 0 + (if s.l1.owner.isSome then 1 else 0) + s.unlockTotal = s.acqTotal := h3; show 1 + (if s.l1.owner.isSome then 1 else 0) + s.unlockTotal = s.acqTotal + 1; omega
          | l1 => have e : s.l1.owner = none := e
                  rw [e] at h3; refine ⟨mo _ _ _ (fun t z => by cases t <;> exact z) h1, aq _ _ _ h2 e _, ?_, h4⟩; have h3 : (if s.l0.owner.isSome then 1 else 0) + 0 + s.unlockTotal = s.acqTotal := h3; show (if s.l0.owner.isSome then 1 else 0) + 1 + s.unlockTotal = s.acqTotal + 1; omega
        · rename_i o e; split
          · rename_i d; have d : stamp t < stamp o := by simpa using d
            rw [vv]; cases l with
            | l0 => cases o <;> exact ⟨en _ _ _ h1 (fun t z => by cases t <;> first | exact z | rfl) _ _ e c d rfl, mo _ _ _ (fun t z => by cases t <;> first | exact z | rfl) h2, h3, by show (s.l0.waiters ++ [t]).length + s.l1.waiters.length + s.wakeTotal + s.waitBounceTotal = s.waitEnqTotal + 1; rw [List.length_append, List.length_singleton]; omega⟩
            | l1 => cases o <;> exact ⟨mo _ _ _ (fun t z => by cases t <;> first | exact z | rfl) h1, en _ _ _ h2 (fun t z => by cases t <;> first | exact z | rfl) _ _ e c d rfl, h3, by show s.l0.waiters.length + (s.l1.waiters ++ [t]).length + s.wakeTotal + s.waitBounceTotal = s.waitEnqTotal + 1; rw [List.length_append, List.length_singleton]; omega⟩
          · exact h0
  | unlockWw l t =>
    simp only [stepWw]; split
    · exact h0
    · rename_i c; have c : (getLock s l).owner = some t := by simpa using c
      split
      · rename_i e; have e := pn _ e; rw [vv]; cases l with
        | l0 => have e : s.l0.waiters = [] := e
                have c : s.l0.owner = some t := c
                rw [c] at h3; refine ⟨by show LV _ ⟨none, s.l0.waiters⟩; rw [e]; exact ho _ _, mo _ _ _ (fun t z => by cases t <;> exact z) h2, ?_, h4⟩; have h3 : 1 + (if s.l1.owner.isSome then 1 else 0) + s.unlockTotal = s.acqTotal := h3; show 0 + (if s.l1.owner.isSome then 1 else 0) + (s.unlockTotal + 1) = s.acqTotal; omega
        | l1 => have e : s.l1.waiters = [] := e
                have c : s.l1.owner = some t := c
                rw [c] at h3; refine ⟨mo _ _ _ (fun t z => by cases t <;> exact z) h1, by show LV _ ⟨none, s.l1.waiters⟩; rw [e]; exact ho _ _, ?_, h4⟩; have h3 : (if s.l0.owner.isSome then 1 else 0) + 1 + s.unlockTotal = s.acqTotal := h3; show (if s.l0.owner.isSome then 1 else 0) + 0 + (s.unlockTotal + 1) = s.acqTotal; omega
      · rename_i b e; have e := List.length_pos_of_mem (pm _ _ e).1; rw [vv]; cases l with
        | l0 => have e : 0 < s.l0.waiters.length := e
                have c : s.l0.owner = some t := c
                rw [c] at h3; refine ⟨ho _ _, mo _ _ _ (fun t z => by cases t <;> exact z) h2, ?_, ?_⟩
                · have h3 : 1 + (if s.l1.owner.isSome then 1 else 0) + s.unlockTotal = s.acqTotal := h3; show 1 + (if s.l1.owner.isSome then 1 else 0) + (s.unlockTotal + 1) = s.acqTotal + 1; omega
                · show 0 + s.l1.waiters.length + (s.wakeTotal + 1) + (s.waitBounceTotal + (s.l0.waiters.length - 1)) = s.waitEnqTotal; omega
        | l1 => have e : 0 < s.l1.waiters.length := e
                have c : s.l1.owner = some t := c
                rw [c] at h3; refine ⟨mo _ _ _ (fun t z => by cases t <;> exact z) h1, ho _ _, ?_, ?_⟩
                · have h3 : (if s.l0.owner.isSome then 1 else 0) + 1 + s.unlockTotal = s.acqTotal := h3; show (if s.l0.owner.isSome then 1 else 0) + 1 + (s.unlockTotal + 1) = s.acqTotal + 1; omega
                · show s.l0.waiters.length + 0 + (s.wakeTotal + 1) + (s.waitBounceTotal + (s.l1.waiters.length - 1)) = s.waitEnqTotal; omega
theorem wf (s : WwState) (h : ValidWw s) (a b : WwTask) (g : waitFor s a b) : stamp a < stamp b := by
  obtain ⟨l, m, o⟩ := g; obtain ⟨p, p1, p2, _⟩ := h.2.1 l a m; rw [o] at p1; cases p1; exact p2
theorem ii : ValidWw initWw := (vv _).2 ⟨ho _ _, ho _ _, rfl, rfl⟩
--nohint nn
--nohint LV
--nohint vv
--nohint mo
--nohint nw
--nohint aq
--nohint en
--nohint ho
--nohint pn
--nohint pm
--nohint wf
--nohint ii



theorem run_ok (ops : List WwOp) : ∀ s, ValidWw s → ValidWw (runWw s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ii
  · rename_i ops _ _ _ g; have v := run_ok ops _ ii; have a := wf _ v _ _ g.1; have b := wf _ v _ _ g.2; omega
  · rename_i ops _ _ _ g; have v := run_ok ops _ ii; have a := wf _ v _ _ g.1; have b := wf _ v _ _ g.2.1; have c := wf _ v _ _ g.2.2; omega
  · ((try simp only [ValidWw, stepWw] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, stamp, NoDupTask, optTask, pickOldest, getLock, setLock, getWounded, setWounded, initLock, waitFor, pickOldest_pk, cases WwTask, cases WwLockId])
  · grind [ValidWw, stepWw, stamp, NoDupTask, optTask, pickOldest, getLock, setLock, getWounded, setWounded, initLock, waitFor, pickOldest_pk]
  · (simp_all [stamp, NoDupTask, optTask, pickOldest, getLock, setLock, getWounded, setWounded, initLock, initWw, stepWw, runWw, waitFor, ValidWw, wwWitnessTrace, pickOldest_pk]; done)
  · (simp_all [stamp, NoDupTask, optTask, pickOldest, getLock, setLock, getWounded, setWounded, initLock, initWw, stepWw, runWw, waitFor, ValidWw, wwWitnessTrace, pickOldest_pk]; done)
  · (simp_all [stamp, NoDupTask, optTask, pickOldest, getLock, setLock, getWounded, setWounded, initLock, initWw, stepWw, runWw, waitFor, ValidWw, wwWitnessTrace, pickOldest_pk]; done)
  · exact (pm _ _ (by assumption)).2 _ (by assumption)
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
  · decide +kernel
