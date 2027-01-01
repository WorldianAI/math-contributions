/-
  AutoPrize (autoprize.org), problem linux-bpf-pcpu-freelist-steal-total-law
  Accepted 2026-12-31, proof id 60125, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeFirst_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeFirst k l) : x ∈ l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeFirst k l).length + 1 = l.length := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeFirst k l = l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem removeFirst_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeFirst k l := by
  induction l <;> first | grind [removeFirst] | grind (splits := 20) [removeFirst, Option.isSome]
theorem listNoDup_removeFirst (k : Nat) (l : List Nat) (h : listNoDup l) : listNoDup (removeFirst k l) := by
  induction l <;> first | grind [removeFirst, listNoDup, removeFirst_mem] | grind (splits := 20) [removeFirst, listNoDup, removeFirst_mem, Option.isSome]
theorem removeFirst_not (k : Nat) (l : List Nat) (h : listNoDup l) : k ∉ removeFirst k l := by
  induction l <;> first | grind [removeFirst, listNoDup, removeFirst_mem] | grind (splits := 20) [removeFirst, listNoDup, removeFirst_mem, Option.isSome]
theorem listNoDup_append (l : List Nat) (a : Nat) (h : listNoDup l) (h2 : a ∉ l) : listNoDup (l ++ [a]) := by
  induction l <;> first | grind [listNoDup] | grind (splits := 20) [listNoDup, Option.isSome]
theorem listNoDup_app (l : List Nat) (m : List Nat) (h : listNoDup (l ++ m)) : listNoDup l := by
  induction l <;> first | grind [listNoDup] | grind (splits := 20) [listNoDup, Option.isSome]
theorem listNoDup_cat (l m : List Nat) : listNoDup (l ++ m) ↔ listNoDup l ∧ listNoDup m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [listNoDup] | grind (splits := 20) [listNoDup, Option.isSome]
theorem listNoDup_nap (l m : List Nat) : listNoDup (l ++ m) ↔ listNoDup l ∧ listNoDup m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [listNoDup] | grind (splits := 20) [listNoDup, Option.isSome]
theorem listNoDup_nfi (p : Nat → Bool) (l : List Nat) (h : listNoDup l) : listNoDup (l.filter p) := by
  induction l <;> first | grind [listNoDup, List.mem_filter, List.filter_cons] | grind (splits := 20) [listNoDup, List.mem_filter, List.filter_cons, Option.isSome]
theorem listNoDup_ner (x : Nat) (l : List Nat) (h : listNoDup l) : listNoDup (l.erase x) := by
  induction l <;> first | grind [listNoDup, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [listNoDup, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem listNoDup_nfl (k : Nat) (l : List Nat) (h : listNoDup l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [listNoDup, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [listNoDup, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem listNoDup_n_hh (l : List Nat) : (listNoDup l) ↔ l.Nodup := by
  induction l with
  | nil => simp [listNoDup]
  | cons a0 t ih => first | (simp only [listNoDup, List.nodup_cons, ih]; done) | grind [listNoDup, List.nodup_cons]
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
theorem nd (l : List Nat) : listNoDup l ↔ ∀ a, l.count a ≤ 1 := by
  rw [← List.nodup_iff_count]; induction l <;> simp_all [listNoDup]
theorem tf (l : List (List Nat)) : totalPercpuFree l = l.flatten.length := by
  induction l <;> simp_all [totalPercpuFree]
theorem rm (n : Nat) (l : List Nat) (h : n ∈ l) : (n :: removeFirst n l).Perm l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [removeFirst]; split
    · rename_i c; simp at c; subst c; exact List.Perm.refl _
    · rename_i c; simp at c
      have := ih (by rcases List.mem_cons.1 h with e | h
                     · exact absurd e.symm c
                     · exact h)
      exact (List.Perm.swap _ _ _).trans (this.cons a)
theorem sf (l : List (List Nat)) : ∀ i x y, l[i]? = some x → ((l.set i y).flatten ++ x).Perm (l.flatten ++ y) := by
  induction l with
  | nil => intro i x y h; simp at h
  | cons a t ih =>
    intro i x y h
    cases i with
    | zero =>
      simp at h; subst h
      simp only [List.set_cons_zero, List.flatten_cons]
      refine List.perm_iff_count.2 (fun b => ?_); simp only [List.count_append]; omega
    | succ i =>
      simp at h
      have := List.perm_iff_count.1 (ih i x y h)
      simp only [List.set_cons_succ, List.flatten_cons]
      refine List.perm_iff_count.2 (fun b => ?_); have := this b; simp only [List.count_append] at this ⊢; omega
theorem st (l : List (List Nat)) : ∀ n r, stealFromCpus l = some (n, r) → (n :: r.flatten).Perm l.flatten ∧ r.length = l.length := by
  induction l with
  | nil => intro n r h; simp [stealFromCpus] at h
  | cons a t ih =>
    intro n r h
    cases a with
    | nil =>
      simp only [stealFromCpus] at h; split at h
      · simp at h
      · rename_i n' r' e; simp at h; obtain ⟨rfl, rfl⟩ := h
        have := ih _ _ e; simpa using this
    | cons b a => simp [stealFromCpus] at h; obtain ⟨rfl, rfl⟩ := h; simp
theorem sn (l : List (List Nat)) (h : stealFromCpus l = none) : l.flatten = [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | nil => simp only [stealFromCpus] at h; split at h
             · rename_i e; simpa using ih e
             · simp at h
    | cons b a => simp [stealFromCpus] at h
theorem mk (s t : FreelistState) (h : ValidFl s) (h1 : t.percpuFree.length = s.percpuFree.length) (h2 : t.numCpus = s.numCpus) (h3 : t.maxEntries = s.maxEntries) (h4 : (allPoolNodes t).Perm (allPoolNodes s)) : ValidFl t := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have := h4.length_eq; simp only [allPoolNodes, List.length_append] at this; rw [tf] at *; omega
  · rw [nd] at *; intro x; rw [List.perm_iff_count.1 h4 x]; exact c x
  · intro n hn; rw [h3]; exact d n (h4.mem_iff.1 hn)
theorem step_ok (s : FreelistState) (op : FlOp) (h : ValidFl s) : ValidFl (stepFl s op) := by
  cases op with
  | push c n =>
    simp only [stepFl]; split
    · rename_i m; have p := List.perm_iff_count.1 (rm _ _ m)
      split
      · rename_i x e
        refine mk s _ h (by simp) rfl rfl (List.perm_iff_count.2 fun a => ?_)
        have := p a; have := List.perm_iff_count.1 (sf _ _ _ (n :: x) e) a
        simp only [allPoolNodes, List.count_append, List.count_cons] at *; omega
      · refine mk s _ h rfl rfl rfl (List.perm_iff_count.2 fun a => ?_)
        have := p a
        simp only [allPoolNodes, List.count_append, List.count_cons] at *; omega
    · exact h
  | pushExtra n =>
    simp only [stepFl]; split
    · rename_i m; have p := List.perm_iff_count.1 (rm _ _ m)
      refine mk s _ h rfl rfl rfl (List.perm_iff_count.2 fun a => ?_)
      have := p a
      simp only [allPoolNodes, List.count_append, List.count_cons] at *; omega
    · exact h
  | pop c =>
    simp only [stepFl]; split
    · rename_i n r e
      refine mk s _ h (by simp) rfl rfl (List.perm_iff_count.2 fun a => ?_)
      have := List.perm_iff_count.1 (sf _ _ _ r e) a
      simp only [allPoolNodes, List.count_append, List.count_cons] at *; omega
    · split
      · rename_i n r e
        refine mk s _ h rfl rfl rfl (List.perm_iff_count.2 fun a => ?_)
        simp only [allPoolNodes, e, List.count_append, List.count_cons]; omega
      · split
        · rename_i n r e
          have q := st _ _ _ e
          refine mk s _ h q.2 rfl rfl (List.perm_iff_count.2 fun a => ?_)
          have := List.perm_iff_count.1 q.1 a
          simp only [allPoolNodes, List.count_append, List.count_cons] at *; omega
        · exact h
theorem ini (a b : Nat) : ValidFl (initFreelist a b) := by
  have f : (List.replicate a ([] : List Nat)).flatten = [] := by induction a <;> simp_all [List.replicate_succ]
  refine ⟨by simp [initFreelist], ?_, ?_, ?_⟩
  · simp [initFreelist, tf, f]
  · rw [nd]; simp only [initFreelist, allPoolNodes, f, List.nil_append, List.append_nil]
    exact List.nodup_iff_count.1 List.nodup_range
  · intro n hn; simpa [initFreelist, allPoolNodes, f] using hn
theorem me (s : FreelistState) (op : FlOp) : (stepFl s op).maxEntries = s.maxEntries := by
  cases op <;> simp only [stepFl] <;> (repeat' split) <;> rfl
theorem pl (s : FreelistState) (c : Nat) (h : ValidFl s) (h1 : s.allocated.length < s.maxEntries) : (stepFl s (.pop c)).allocated.length = s.allocated.length + 1 := by
  simp only [stepFl]; split
  · rfl
  · split
    · rfl
    · rename_i e; split
      · rfl
      · rename_i e2
        have := h.2.1; rw [tf, sn _ e2, e] at this; simp at this; omega
theorem pf (s : FreelistState) (c : Nat) (h : ValidFl s) (h1 : s.allocated.length = s.maxEntries) : stepFl s (.pop c) = s := by
  have h2 := h.2.1; rw [tf] at h2
  have h3 : s.percpuFree.flatten = [] := List.length_eq_zero_iff.1 (by omega)
  have h4 : s.extralist = [] := List.length_eq_zero_iff.1 (by omega)
  simp only [stepFl]; split
  · rename_i n r e
    have := List.perm_iff_count.1 (sf _ _ _ [] e) n
    rw [h3] at this; simp at this
  · split
    · rename_i e; rw [h4] at e; simp at e
    · split
      · rename_i n r e; have := (st _ _ _ e).1; rw [h3] at this; simp at this
      · rfl
theorem ps (s : FreelistState) (c : Nat) (h : ValidFl s) (h0 : s.percpuFree[c]? = some []) (h3 : s.extralist = []) (h1 : s.allocated.length < s.maxEntries) : (stepFl s (.pop c)).steals = s.steals + 1 := by
  simp only [stepFl, h0, h3]; split
  · rfl
  · rename_i e2
    have := h.2.1; rw [tf, sn _ e2, h3] at this; simp at this; omega
--nohint nd
--nohint tf
--nohint rm
--nohint sf
--nohint st
--nohint sn
--nohint mk
--nohint ini
--nohint me
--nohint pl
--nohint pf
--nohint ps



theorem run_ok (ops : List FlOp) : ∀ s, ValidFl s → ValidFl (runFl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _ _)
  · rename_i s op h _
    have := (step_ok s op h).2.1; rw [me] at this; exact this
  · exact pl _ _ ‹_› ‹_›
  · exact pf _ _ ‹_› ‹_›
  · exact ps _ _ ‹_› ‹_› ‹_› ‹_›
  · exact pl _ _ ‹_› ‹_›
  · (simp_all [totalPercpuFree, removeFirst, stealFromCpus, initFreelist, stepFl, runFl, listNoDup, allPoolNodes, ValidFl, wFlOps, removeFirst_mem, removeFirst_len, removeFirst_len0, removeFirst_memne, listNoDup_removeFirst, removeFirst_not, listNoDup_append, listNoDup_app, listNoDup_cat, listNoDup_nap, listNoDup_nfi, listNoDup_ner, listNoDup_nfl]; done)
  · exact run_ok _ _ (ini _ _)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact run_ok _ _ (ini _ _)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
