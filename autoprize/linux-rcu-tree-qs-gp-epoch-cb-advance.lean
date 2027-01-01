/-
  AutoPrize (autoprize.org), problem linux-rcu-tree-qs-gp-epoch-cb-advance
  Accepted 2026-12-31, proof id 59795, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findCpuRcu_mem (k : Nat) (l : List CpuRcu) (e : CpuRcu) (h : findCpuRcu k l = some e) : e ∈ l ∧ e.cpu = k := by
  induction l <;> first | grind [findCpuRcu] | grind (splits := 20) [findCpuRcu, Option.isSome]
theorem findCpuRcu_none (k : Nat) (l : List CpuRcu) (h : findCpuRcu k l = none) : ∀ e ∈ l, e.cpu ≠ k := by
  induction l <;> first | grind [findCpuRcu] | grind (splits := 20) [findCpuRcu, Option.isSome]
theorem findCpuRcu_isNone (k : Nat) (l : List CpuRcu) (h : (findCpuRcu k l).isSome = false) : findCpuRcu k l = none := by
  induction l <;> first | grind [findCpuRcu, Option.isSome] | grind (splits := 20) [findCpuRcu, Option.isSome, Option.isSome]
theorem updateCpuRcu_len_le (cpu : Nat) (fn : CpuRcu → CpuRcu) (l : List CpuRcu) : (updateCpuRcu cpu fn l).length ≤ l.length := by
  induction l <;> first | grind [updateCpuRcu] | grind (splits := 20) [updateCpuRcu, Option.isSome]
theorem updateCpuRcu_len_eq (cpu : Nat) (fn : CpuRcu → CpuRcu) (l : List CpuRcu) : (updateCpuRcu cpu fn l).length = l.length := by
  induction l <;> first | grind [updateCpuRcu] | grind (splits := 20) [updateCpuRcu, Option.isSome]
theorem findCpuRcu_gs (cpu : Nat) (l : List CpuRcu) (x : CpuRcu) (h : findCpuRcu cpu l = some x) : x ∈ l ∧ (x.cpu == cpu) := by
  induction l <;> first | grind [findCpuRcu] | grind (splits := 20) [findCpuRcu, Option.isSome]
theorem findCpuRcu_gn (cpu : Nat) (l : List CpuRcu) (h : findCpuRcu cpu l = none) : ∀ x ∈ l, ¬(x.cpu == cpu) := by
  induction l <;> first | grind [findCpuRcu] | grind (splits := 20) [findCpuRcu, Option.isSome]
--w119
theorem um (k : Nat) (f : CpuRcu → CpuRcu) (l : List CpuRcu) : updateCpuRcu k f l = l.map (fun c => if c.cpu == k then f c else c) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateCpuRcu, List.map_cons, ih]
theorem mi (f : CpuRcu → CpuRcu) (l : List CpuRcu) (hf : ∀ c, (f c).cpu = c.cpu) (h : ∀ i (c : CpuRcu), l[i]? = some c → c.cpu = i) : ∀ i (c : CpuRcu), (l.map f)[i]? = some c → c.cpu = i := by
  intro i c e; rw [List.getElem?_map, Option.map_eq_some_iff] at e; obtain ⟨x, h1, h2⟩ := e; rw [← h2, hf]; exact h i x h1
theorem ui (k : Nat) (f : CpuRcu → CpuRcu) (l : List CpuRcu) (hf : ∀ c, (f c).cpu = c.cpu) (h : ∀ i (c : CpuRcu), l[i]? = some c → c.cpu = i) : ∀ i (c : CpuRcu), (updateCpuRcu k f l)[i]? = some c → c.cpu = i := by
  rw [um]; exact mi _ _ (fun c => by (try dsimp only); split; exact hf c; rfl) h
theorem uq (k : Nat) (f : CpuRcu → CpuRcu) (l : List CpuRcu) (hf : ∀ c, (f c).qsReported = c.qsReported) (h : ∀ c ∈ l, c.qsReported = false) : ∀ c ∈ updateCpuRcu k f l, c.qsReported = false := by
  rw [um]; intro c hc; obtain ⟨x, h1, h2⟩ := List.mem_map.1 hc; rw [← h2]; (try dsimp only); split
  · rw [hf]; exact h x h1
  · exact h x h1
theorem ri (l : List CpuRcu) (h : ∀ i (c : CpuRcu), l[i]? = some c → c.cpu = i) : ∀ i (c : CpuRcu), (resetQs l)[i]? = some c → c.cpu = i := mi _ _ (fun _ => rfl) h
theorem rq (l : List CpuRcu) : ∀ c ∈ resetQs l, c.qsReported = false := by intro c hc; obtain ⟨x, _, h2⟩ := List.mem_map.1 hc; rw [← h2]
theorem fc (n : Nat) (l : List RcuCb) : (l.filter (fun c => decide (n < c.targetGp))).length + (l.filter (fun c => decide (c.targetGp ≤ n))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons]; by_cases c : a.targetGp ≤ n
                   · have d : ¬ n < a.targetGp := by omega
                     simp [c, d]; (try simp at ih); omega
                   · have d : n < a.targetGp := by omega
                     simp [c, d]; (try simp at ih); omega
--nohint um
--nohint mi
--nohint ui
--nohint uq
--stepalt (refine ui _ _ _ ?_ h.1; intro x; rfl)
--stepalt (intro g; refine uq _ _ _ ?_ (h.2.1 g); intro x; rfl)
--stepalt exact ri _ h.1
--stepalt (intro _; exact rq _)
--stepalt have q := fc s.gpSeq s.callbacks; omega
theorem ic (n : Nat) : (initCpusAux n).length = n ∧ (∀ i (c : CpuRcu), (initCpusAux n)[i]? = some c → c.cpu = i) ∧ ∀ c ∈ initCpusAux n, c.qsReported = false := by
  induction n with
  | zero => simp [initCpusAux]
  | succ n ih => obtain ⟨p, q, r⟩ := ih; refine ⟨by simp [initCpusAux, p], fun i c e => ?_, fun c hc => ?_⟩
                 · simp only [initCpusAux, List.getElem?_append, p] at e; split at e
                   · exact q i c e
                   · rename_i g; have z := (List.getElem?_eq_some_iff.1 e); obtain ⟨z1, z2⟩ := z; simp at z1; simp at z2; rw [← z2]; dsimp only; omega
                 · simp only [initCpusAux] at hc; rcases List.mem_append.1 hc with g | g
                   · exact r c g
                   · simp at g; rw [g]
theorem inv0 (n : Nat) : ValidRcu (initRcu n) := by
  refine ⟨(ic n).2.1, fun _ => (ic n).2.2, ?_, rfl, rfl, rfl, rfl⟩; intro c hc; simp [initRcu] at hc
--nohint ic

theorem step_ok (s : RcuState) (op : RcuOp) (h : ValidRcu s) : ValidRcu (stepRcu s op) := by
  simp only [ValidRcu] at h
  cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRcu]); (repeat' apply And.intro) <;> first | omega | ((refine ui _ _ _ ?_ h.1; intro x; rfl)) | ((intro g; refine uq _ _ _ ?_ (h.2.1 g); intro x; rfl)) | (exact ri _ h.1) | ((intro _; exact rq _)) | (have q := fc s.gpSeq s.callbacks; omega) | grind [ValidRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0] | grind (splits := 20) [ValidRcu, Option.isSome, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]) | ((skip) <;> grind [ValidRcu, Option.isSome, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]) | (simp_all [Option.isSome]; grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]) | grind (splits := 25) (ematch := 10) [ValidRcu, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]))
theorem run_ok (ops : List RcuOp) : ∀ s, ValidRcu s → ValidRcu (runRcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (numCpus : Nat) : ValidRcu (initRcu numCpus) := by
  first | (simp [ValidRcu, initRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]; done) | grind [ValidRcu, initRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0] | (simp [ValidRcu, initRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]; omega)
theorem reach_ok (numCpus : Nat) (ops : List RcuOp) : ValidRcu (runRcu (initRcu numCpus) ops) := run_ok ops _ (init_ok numCpus)
grind_pattern reach_ok => runRcu (initRcu numCpus) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRcu, initRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]; done) | grind [ValidRcu, initRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0] | (simp [ValidRcu, initRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]; omega))
  · grind [ValidRcu, stepRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]
  · grind [ValidRcu, stepRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]
  · grind [ValidRcu, stepRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]
  · grind [ValidRcu, stepRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]
  · grind [ValidRcu, stepRcu, initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]
  · rename_i s h s1
    exact ⟨{ cid := s.nextCid, targetGp := s.gpSeq + 2 }, by simp [s1, stepRcu, h], rfl, rfl⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [initCpusAux, findCpuRcu, updateCpuRcu, resetQs, findCpuRcu_mem, findCpuRcu_none, findCpuRcu_isNone, updateCpuRcu_len_le, updateCpuRcu_len_eq, findCpuRcu_gs, findCpuRcu_gn, ri, rq, inv0]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
