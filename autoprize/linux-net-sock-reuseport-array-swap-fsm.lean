/-
  AutoPrize (autoprize.org), problem linux-net-sock-reuseport-array-swap-fsm
  Accepted 2026-12-31, proof id 60208, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem removeNat_hasNat_len (k : Nat) (l : List Nat) (h : hasNat k l = true) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [hasNat, removeNat] | grind (splits := 20) [hasNat, removeNat, Option.isSome]
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem noDupNat_removeNat (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, noDupNat, removeNat_mem, hasNat_iff] | grind (splits := 20) [removeNat, noDupNat, removeNat_mem, hasNat_iff, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : noDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, noDupNat, removeNat_mem, hasNat_iff] | grind (splits := 20) [removeNat, noDupNat, removeNat_mem, hasNat_iff, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem hasNat_mt (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem removeNat_sub (k x : Nat) (l : List Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_noDupNat_hr (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, noDupNat, hasNat_mt, removeNat_sub] | grind (splits := 20) [removeNat, noDupNat, hasNat_mt, removeNat_sub, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem removeNat_hasNat_z (k : Nat) (l : List Nat) (h : hasNat k l = false) : removeNat k l = l := by
  induction l <;> first | grind [removeNat, hasNat] | grind (splits := 20) [removeNat, hasNat, Option.isSome]
theorem removeNat_hasNat_r (k x : Nat) (l : List Nat) (h : hasNat x l = false) : hasNat x (removeNat k l) = false := by
  induction l <;> first | grind [removeNat, hasNat] | grind (splits := 20) [removeNat, hasNat, Option.isSome]
theorem noDupNat_removeNat_u (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeNat k l) := by
  induction l <;> first | grind [noDupNat, removeNat, removeNat_hasNat_r] | grind (splits := 20) [noDupNat, removeNat, removeNat_hasNat_r, Option.isSome]
theorem removeNat_hasNat_l (k : Nat) (l : List Nat) (h : noDupNat l) (h2 : hasNat k l = true) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [noDupNat, removeNat, hasNat, removeNat_hasNat_z] | grind (splits := 20) [noDupNat, removeNat, hasNat, removeNat_hasNat_z, Option.isSome]
theorem hasNat_m_hh (k : Nat) (l : List Nat) : hasNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a0 t ih => simp only [hasNat]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasNat_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasNat_m_hh]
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
theorem lastNat_pk_hh  (l : List Nat) (e : Nat) (h : lastNat  l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [lastNat] at h
  | cons a0 t ih => first | grind [lastNat] | (simp only [lastNat] at h; (repeat' split at h) <;> grind)
grind_pattern lastNat_pk_hh => lastNat  l, some e
theorem lastNat_pk  (l : List Nat) (e : Nat) (h : lastNat  l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [lastNat] at h
  | cons a0 t ih => first | grind [lastNat] | (simp only [lastNat] at h; (repeat' split at h) <;> grind)
--auto
theorem hm (x : Nat) (l : List Nat) : hasNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a t ih => simp only [hasNat, List.mem_cons]; split
                   · rename_i c; have c : a = x := by simpa using c
                     simp [c]
                   · rename_i c; have c : ¬ a = x := by simpa using c
                     rw [ih]; exact ⟨Or.inr, fun z => z.resolve_left (fun e => c e.symm)⟩
theorem hf (x : Nat) (l : List Nat) : hasNat x l = false ↔ x ∉ l := by rw [← hm, Bool.not_eq_true]
theorem nn (l : List Nat) : noDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => simp only [noDupNat, List.nodup_cons, ih, hf]
theorem dj (l m : List Nat) : disjointNat l m ↔ ∀ x ∈ l, x ∉ m := by
  induction l with
  | nil => simp [disjointNat]
  | cons a t ih => simp only [disjointNat, ih, List.forall_mem_cons, hf]
theorem il (l : List Nat) (h : l ≠ []) : ∃ v, lastNat l = some v ∧ l = initList l ++ [v] := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih => cases t with
    | nil => exact ⟨a, rfl, rfl⟩
    | cons b u => obtain ⟨v, e, q⟩ := ih (by simp); exact ⟨v, e, congrArg (a :: ·) q⟩
theorem ix (x : Nat) (l : List Nat) : ∀ i, indexOfNat x l = some i → ∃ p q, l = p ++ x :: q ∧ p.length = i := by
  induction l with
  | nil => intro i h; cases h
  | cons a t ih =>
    intro i h; simp only [indexOfNat] at h; split at h
    · rename_i c; have c : a = x := by simpa using c
      cases h; exact ⟨[], t, by rw [c]; rfl, rfl⟩
    · cases e : indexOfNat x t with
      | none => rw [e] at h; cases h
      | some j => rw [e] at h; cases h; obtain ⟨p, q, r, z⟩ := ih j e; exact ⟨a :: p, q, by rw [r]; rfl, by rw [List.length_cons, z]⟩
theorem is (x : Nat) (l : List Nat) (h : x ∈ l) : ∃ i, indexOfNat x l = some i := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [indexOfNat]; split
    · exact ⟨0, rfl⟩
    · rename_i c; have c : ¬ a = x := by simpa using c
      obtain ⟨i, e⟩ := ih ((List.mem_cons.1 h).resolve_left (fun e => c e.symm)); exact ⟨i + 1, by rw [e]; rfl⟩
theorem sa (x v : Nat) (r p : List Nat) : setAtNat p.length v (p ++ x :: r) = p ++ v :: r := by
  induction p with
  | nil => rfl
  | cons a t ih => exact congrArg (a :: ·) ih
theorem sw (x i : Nat) (l : List Nat) (h : indexOfNat x l = some i) : (x :: swapRemoveIdx i l).Perm l := by
  obtain ⟨p, q, e, z⟩ := ix x l i h; obtain ⟨v, a, b⟩ := il l (by rw [e]; simp)
  have L := congrArg List.length e; rw [List.length_append, List.length_cons] at L
  simp only [swapRemoveIdx, a]; split
  · rename_i c; have c : i + 1 = l.length := by simpa using c
    have : q = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; rw [e] at b; obtain ⟨b1, b2⟩ := List.append_inj' b rfl
    rw [e, ← b1]; exact (List.perm_append_singleton x p).symm
  · rename_i c; have c : ¬ i + 1 = l.length := by simpa using c
    obtain ⟨w, a2, b2⟩ := il q (fun e => by rw [e, List.length_nil] at L; omega)
    have k : l = (p ++ x :: initList q) ++ [w] := by rw [e, List.append_assoc, List.cons_append, ← b2]
    rw [k] at b; obtain ⟨b3, b4⟩ := List.append_inj' b rfl; cases b4
    rw [← k] at b3; rw [← b3, ← z, sa]; refine (List.perm_iff_count.2 (fun y => ?_)).trans (List.Perm.of_eq k.symm)
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
theorem rm (y x : Nat) (l : List Nat) (h : x ∈ removeNat y l) : x ∈ l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [removeNat] at h; split at h
                   · exact List.mem_cons_of_mem _ h
                   · exact List.mem_cons.2 ((List.mem_cons.1 h).imp id ih)
theorem gt (l : List Nat) : ∀ i, i < l.length → ∃ v, getAtNat i l = some v ∧ v ∈ l := by
  induction l with
  | nil => intro i h; cases h
  | cons a t ih => intro i h; cases i with
    | zero => exact ⟨a, rfl, by simp⟩
    | succ i => obtain ⟨v, e, m⟩ := ih i (Nat.lt_of_succ_lt_succ h); exact ⟨v, e, List.mem_cons_of_mem _ m⟩
theorem sn (s : ReuseState) (h : ValidReuseport s) (x i : Nat) (f : indexOfNat x s.active = some i) : x ∉ swapRemoveIdx i s.active ∧ (swapRemoveIdx i s.active).Nodup := List.nodup_cons.1 ((sw _ _ _ f).nodup_iff.2 ((nn _).1 h.2.2.1))
theorem da (s : ReuseState) (x : Nat) (m : Bool) (h : hasNat x s.active = true) : ∃ i, indexOfNat x s.active = some i ∧ (stepReuseport s (.detachSock x m)).active = swapRemoveIdx i s.active := by
  obtain ⟨i, e⟩ := is _ _ ((hm _ _).1 h); refine ⟨i, e, ?_⟩; cases m <;> simp only [stepReuseport, e] <;> rfl
--nohint hm
--nohint hf
--nohint nn
--nohint dj
--nohint il
--nohint ix
--nohint is
--nohint sa
--nohint sw
--nohint rm
--nohint gt
--nohint sn
--nohint da
theorem dc (s : ReuseState) (x : Nat) (h : hasNat x s.active = true) : ((stepReuseport s (.detachSock x true)).closed = x :: s.closed ∧ (stepReuseport s (.detachSock x true)).migrated = s.migrated + 1 ∧ (stepReuseport s (.detachSock x true)).reaped = s.reaped) ∧ (stepReuseport s (.detachSock x false)).closed = s.closed ∧ (stepReuseport s (.detachSock x false)).reaped = s.reaped + 1 := by
  obtain ⟨i, e⟩ := is _ _ ((hm _ _).1 h); simp only [stepReuseport, e]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

set_option maxHeartbeats 0 in
theorem step_ok (s : ReuseState) (op : ReuseOp) (h : ValidReuseport s) : ValidReuseport (stepReuseport s op) := by
  have hv0 := h
  simp only [ValidReuseport] at h
  cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidReuseport]); (repeat' apply And.intro)))
  · omega
  · grind [hasNat, hasNat_iff, hasNat_f, hasNat_app, hasNat_mt, hasNat_app_or]
  · grind [hasNat, noDupNat, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, hasNat_mt, hasNat_app_or]
  · grind [hasNat, noDupNat, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, hasNat_mt, hasNat_app_or]
  · rename_i c _; simp only [Bool.or_eq_true, hm, not_or] at c; rw [dj]; intro x m; rcases List.mem_append.1 m with m | m
    · exact (dj _ _).1 h.2.2.2.2.1 x m
    · rw [List.mem_singleton.1 m]; exact c.2
  · grind [hasNat, hasNat_iff, hasNat_f, hasNat_app, hasNat_mt, hasNat_app_or]
  · omega
  · omega
  · grind [hasNat, hasNat_iff, hasNat_f, hasNat_app, hasNat_mt, hasNat_app_or]
  · grind [hasNat, noDupNat, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, hasNat_mt, hasNat_app_or]
  · grind [hasNat, noDupNat, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, hasNat_mt, hasNat_app_or]
  · rename_i c _; simp only [Bool.or_eq_true, hm, not_or] at c; rw [dj]; intro x m; rcases List.mem_append.1 m with m | m
    · exact (dj _ _).1 h.2.2.2.2.1 x m
    · rw [List.mem_singleton.1 m]; exact c.2
  · grind [hasNat, hasNat_iff, hasNat_f, hasNat_app, hasNat_mt, hasNat_app_or]
  · omega
  · omega
  · rename_i f _; have := (sw _ _ _ f).length_eq; rw [List.length_cons] at this; have := h.2.1; have := h.2.2.2.2.2.1; rw [List.length_cons]; omega
  · rename_i f _; exact (nn _).2 (sn s h _ _ f).2
  · rename_i f _; exact (hf _ _).2 ((dj _ _).1 h.2.2.2.2.1 _ ((sw _ _ _ f).subset (by simp)))
  · grind [noDupNat, indexOfNat, noDupNat_cat]
  · rename_i f _; rw [dj]; intro x m g; rcases List.mem_cons.1 g with g | g
    · exact (sn s h _ _ f).1 (g ▸ m)
    · exact (dj _ _).1 h.2.2.2.2.1 x ((sw _ _ _ f).subset (List.mem_cons_of_mem _ m)) g
  · rename_i f _; have := (sw _ _ _ f).length_eq; rw [List.length_cons] at this; have := h.2.1; have := h.2.2.2.2.2.1; omega
  · grind [indexOfNat]
  · omega
  · rename_i f _; have := (sw _ _ _ f).length_eq; rw [List.length_cons] at this; have := h.2.1; have := h.2.2.2.2.2.1; omega
  · rename_i f _; exact (nn _).2 (sn s h _ _ f).2
  · grind [noDupNat, indexOfNat, noDupNat_cat]
  · rename_i f _; rw [dj]; exact fun x m => (dj _ _).1 h.2.2.2.2.1 x ((sw _ _ _ f).subset (List.mem_cons_of_mem _ m))
  · rename_i f _; have := (sw _ _ _ f).length_eq; rw [List.length_cons] at this; have := h.2.1; have := h.2.2.2.2.2.1; omega
  · omega
  · omega
  · grind [hasNat, removeNat, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, hasNat_mt, removeNat_sub, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r]
  · grind [hasNat, noDupNat, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, hasNat_mt, hasNat_app_or]
  · grind [hasNat, noDupNat, removeNat, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l]
  · rw [dj]; exact fun x m g => (dj _ _).1 h.2.2.2.2.1 x m (rm _ _ _ g)
  · omega
  · grind [hasNat, removeNat, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, hasNat_mt, removeNat_sub, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r]
theorem run_ok (ops : List ReuseOp) : ∀ s, ValidReuseport s → ValidReuseport (runReuseport s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidReuseport (initReuseport cap) := by
  first | (simp [ValidReuseport, initReuseport, hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; done) | grind [ValidReuseport, initReuseport, hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc] | (simp [ValidReuseport, initReuseport, hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; omega)
theorem reach_ok (cap : Nat) (ops : List ReuseOp) : ValidReuseport (runReuseport (initReuseport cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runReuseport (initReuseport cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidReuseport, initReuseport, hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; done) | grind [ValidReuseport, initReuseport, hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc] | (simp [ValidReuseport, initReuseport, hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; omega))
  · rename_i s a b m h g n; obtain ⟨i, f, e⟩ := da s a m g; rw [e]; exact (hf _ _).2 (sn s h _ _ f).1
  · rename_i s a b m h g n; obtain ⟨i, f, e⟩ := da s a m g; rw [e]; rw [Bool.eq_iff_iff, hm, hm, ← (sw _ _ _ f).mem_iff, List.mem_cons]; exact ⟨Or.inr, fun z => z.resolve_left n⟩
  · rename_i s a b m h g n; obtain ⟨i, f, e⟩ := da s a m g; rw [e]; exact (sw _ _ _ f).length_eq
  · (simp_all [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, initReuseport, selectSockResult, stepReuseport, runReuseport, ValidReuseport, reuseWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; done)
  · (simp_all [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, initReuseport, selectSockResult, stepReuseport, runReuseport, ValidReuseport, reuseWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; done)
  · (simp_all [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, initReuseport, selectSockResult, stepReuseport, runReuseport, ValidReuseport, reuseWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; done)
  · (simp_all [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, initReuseport, selectSockResult, stepReuseport, runReuseport, ValidReuseport, reuseWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; done)
  · (simp_all [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, initReuseport, selectSockResult, stepReuseport, runReuseport, ValidReuseport, reuseWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; done)
  · (simp_all [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, initReuseport, selectSockResult, stepReuseport, runReuseport, ValidReuseport, reuseWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; done)
  · rename_i s k h n; have p := List.length_pos_iff.2 n; obtain ⟨v, e, m⟩ := gt s.active (k % s.active.length) (Nat.mod_lt _ p)
    refine ⟨v, ?_, (hm _ _).2 m, (hf _ _).2 ((dj _ _).1 h.2.2.2.2.1 v m)⟩; simp only [selectSockResult]; rw [if_neg (by simp only [beq_iff_eq]; omega)]; exact e
  · rename_i s x h g; rw [(dc s x g).1.1]; exact (hm _ _).2 (by simp)
  · rename_i s x h g; exact (dc s x g).1.2.1
  · grind [ValidReuseport, stepReuseport, hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]
  · rename_i s x h g; rw [(dc s x g).2.1]; exact (hf _ _).2 ((dj _ _).1 h.2.2.2.2.1 _ ((hm _ _).1 g))
  · rename_i s x h g; exact (dc s x g).2.2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepReuseport]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]))
  · (with_reducible apply run_ok; first | (simp [ValidReuseport, initReuseport, hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; done) | grind [ValidReuseport, initReuseport, hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc] | (simp [ValidReuseport, initReuseport, hasNat, noDupNat, disjointNat, indexOfNat, getAtNat, lastNat, initList, setAtNat, swapRemoveIdx, removeNat, selectSockResult, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_mt, removeNat_sub, removeNat_noDupNat_hr, hasNat_app_or, removeNat_hasNat_z, removeNat_hasNat_r, noDupNat_removeNat_u, removeNat_hasNat_l, lastNat_pk, dc]; omega))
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
