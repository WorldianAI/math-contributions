/-
  AutoPrize (autoprize.org), problem linux-net-sched-netem-rbtree-delay-dup-qlen
  Accepted 2026-12-31, proof id 61164, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem insertByTts_ins_len (p : NetemSkb) (l : List NetemSkb) : (insertByTts p l).length = l.length + 1 := by
  induction l <;> first | grind [insertByTts] | grind (splits := 20) [insertByTts, Option.isSome]
theorem insertByTts_ins (p : NetemSkb) (l : List NetemSkb) (x : NetemSkb) : x ∈ insertByTts p l ↔ x = p ∨ x ∈ l := by
  induction l <;> first | grind [insertByTts] | grind (splits := 20) [insertByTts, Option.isSome]
theorem SortedByTts_so (a : NetemSkb) (l : List NetemSkb) : SortedByTts (a :: l) ↔ (∀ x ∈ l, a.timeToSend ≤ x.timeToSend) ∧ SortedByTts l := by
  induction l generalizing a <;> first | grind [SortedByTts] | grind (splits := 20) [SortedByTts, Option.isSome]
theorem SortedByTts_st (a : NetemSkb) (l : List NetemSkb) (h : SortedByTts (a :: l)) : SortedByTts l := by
  induction l <;> first | grind [SortedByTts] | grind (splits := 20) [SortedByTts, Option.isSome]
theorem SortedByTts_sa (b : NetemSkb) (l : List NetemSkb) (h : SortedByTts l) (h2 : ∀ x ∈ l, x.timeToSend ≤ b.timeToSend) : SortedByTts (l ++ [b]) := by
  induction l <;> first | grind [SortedByTts, SortedByTts_so] | grind (splits := 20) [SortedByTts, SortedByTts_so, Option.isSome]
theorem insertByTts_mem (r x : NetemSkb) (l : List NetemSkb) (h : x ∈ insertByTts r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertByTts] | grind (splits := 20) [insertByTts, Option.isSome]
theorem insertByTts_SortedByTts_si (r : NetemSkb) (l : List NetemSkb) (h : SortedByTts l) : SortedByTts (insertByTts r l) := by
  induction l <;> first | grind [insertByTts, SortedByTts, SortedByTts_so, insertByTts_mem] | grind (splits := 20) [insertByTts, SortedByTts, SortedByTts_so, insertByTts_mem, Option.isSome]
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
theorem insertByTts_ip_hh (p0 : NetemSkb) (l : List NetemSkb) : (insertByTts p0 l).Perm (p0 :: l) := by
  induction l with
  | nil => simp [insertByTts]
  | cons a0 t ih => simp only [insertByTts]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertByTts_im_hh (p0 : NetemSkb) (l : List NetemSkb) (x : NetemSkb) : x ∈ insertByTts p0 l ↔ x = p0 ∨ x ∈ l := by
  rw [(insertByTts_ip_hh p0 l).mem_iff, List.mem_cons]
grind_pattern insertByTts_im_hh => x ∈ insertByTts p0 l
theorem insertByTts_il_hh (p0 : NetemSkb) (l : List NetemSkb) : (insertByTts p0 l).length = l.length + 1 := by
  rw [(insertByTts_ip_hh p0 l).length_eq, List.length_cons]
grind_pattern insertByTts_il_hh => (insertByTts p0 l).length
theorem SortedByTts_pw_hh (l : List NetemSkb) : SortedByTts l ↔ l.Pairwise (fun uu vv => uu.timeToSend ≤ vv.timeToSend) := by
  induction l with
  | nil => simp [SortedByTts]
  | cons a t ih => first | (simp only [SortedByTts, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedByTts]
    | cons c u =>
      simp only [SortedByTts] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedByTts_sl_hh (l m : List NetemSkb) (h : m.Sublist l) (h2 : SortedByTts l) : SortedByTts m := by
  rw [SortedByTts_pw_hh] at *; exact h2.sublist h
theorem SortedByTts_tail_sq (l : List NetemSkb) (h : SortedByTts l) : SortedByTts l.tail := SortedByTts_sl_hh _ _ (List.tail_sublist _) h
theorem SortedByTts_dropLast_sq (l : List NetemSkb) (h : SortedByTts l) : SortedByTts l.dropLast := SortedByTts_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem it (p : NetemSkb) (l : List NetemSkb) (h : ∀ q ∈ l, p.timeToSend < q.timeToSend) : ∃ r, insertByTts p l = p :: r := by
  cases l with
  | nil => exact ⟨[], rfl⟩
  | cons a r => exact ⟨a :: r, by simp only [insertByTts]; rw [if_pos (h a (by simp))]⟩
--nohint it


set_option maxHeartbeats 0 in
theorem step_ok (s : NetemState) (op : NetemOp) (h : ValidNetem s) : ValidNetem (stepNetem s op) := by
  simp only [ValidNetem] at h
  cases op <;> (try simp only [stepNetem]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNetem]); (repeat' apply And.intro)))
  · omega
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · grind [insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · omega
  · grind []
  · omega
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · grind [insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · omega
  · grind []
  · omega
  · omega
  · grind [SortedByTts, SortedByTts_so, SortedByTts_st, SortedByTts_sa, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · omega
  · omega
  · grind []
  · omega
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · grind [insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · omega
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · omega
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · grind [insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · omega
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · omega
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · grind [insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · omega
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · omega
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · grind [insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · omega
  · grind [insertByTts, insertByTts_ins_len, insertByTts_ins, insertByTts_mem]
  · omega
  · omega
  · grind [SortedByTts, SortedByTts_so, SortedByTts_st, SortedByTts_sa, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · omega
  · omega
  · grind []
  · omega
  · grind []
  · grind [SortedByTts, SortedByTts_so, SortedByTts_st, SortedByTts_sa, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind []
  · omega
  · grind []
  · omega
  · grind []
  · grind [SortedByTts, SortedByTts_so, SortedByTts_st, SortedByTts_sa, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind []
  · omega
  · grind []
theorem run_ok (ops : List NetemOp) : ∀ s, ValidNetem s → ValidNetem (runNetem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (qLimit : Nat) : ValidNetem (initNetem qLimit) := by
  first | (simp [ValidNetem, initNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]; done) | grind [ValidNetem, initNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq] | (simp [ValidNetem, initNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]; omega)
theorem reach_ok (qLimit : Nat) (ops : List NetemOp) : ValidNetem (runNetem (initNetem qLimit) ops) := run_ok ops _ (init_ok qLimit)
grind_pattern reach_ok => runNetem (initNetem qLimit) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNetem, initNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]; done) | grind [ValidNetem, initNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq] | (simp [ValidNetem, initNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]; omega))
  · grind [ValidNetem, stepNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · (simp_all [insertByTts, SortedByTts, initNetem, stepNetem, runNetem, ValidNetem, netemWitness, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]; done)
  · (simp_all [insertByTts, SortedByTts, initNetem, stepNetem, runNetem, ValidNetem, netemWitness, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]; done)
  · grind [ValidNetem, stepNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [ValidNetem, stepNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [ValidNetem, stepNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [ValidNetem, stepNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [ValidNetem, stepNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [ValidNetem, stepNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [ValidNetem, stepNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [ValidNetem, stepNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · grind [ValidNetem, stepNetem, insertByTts, SortedByTts, insertByTts_ins_len, insertByTts_ins, SortedByTts_so, SortedByTts_st, SortedByTts_sa, insertByTts_mem, insertByTts_SortedByTts_si, SortedByTts_tail_sq, SortedByTts_dropLast_sq]
  · rename_i s i d h a b; have := it { pktId := i, timeToSend := s.nowNs, isDup := false } s.tfifo b; simp only [stepNetem, if_true, if_pos a, Bool.not_false]; exact this
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
