/-
  AutoPrize (autoprize.org), problem linux-futex-bitset-cmp-requeue-wake-conserve
  Accepted 2026-12-31, proof id 59840, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasTid_ex_tid (k : Nat) (l : List FutexWaiter) : hasTid k l = true ↔ ∃ e ∈ l, e.tid = k := by
  induction l <;> first | grind [hasTid] | grind (splits := 20) [hasTid, Option.isSome]
theorem hasTid_gx (tid : Nat) (l : List FutexWaiter) : hasTid tid l = true ↔ ∃ x ∈ l, ((x.tid == tid)) := by
  induction l <;> first | grind [hasTid] | grind (splits := 20) [hasTid, Option.isSome]
theorem hasTid_app_or (tid : Nat) (l m : List FutexWaiter) : hasTid tid (l ++ m) = (hasTid tid l || hasTid tid m) := by
  induction l <;> first | grind [hasTid] | grind (splits := 20) [hasTid, Option.isSome]
theorem hasTid_m_hh (k : Nat) (l : List FutexWaiter) : hasTid k l = false ↔ ∀ e ∈ l, e.tid ≠ k := by
  induction l with
  | nil => simp [hasTid]
  | cons a0 t ih => simp only [hasTid]; first | grind | (split <;> grind)
theorem NoDupWaiterTids_n_hh (l : List FutexWaiter) : (NoDupWaiterTids l) ↔ (l.map (·.tid)).Nodup := by
  induction l with
  | nil => simp [NoDupWaiterTids]
  | cons a0 t ih => simp only [NoDupWaiterTids, List.map_cons, List.nodup_cons, List.mem_map, ih, hasTid_m_hh]; first | done | grind
theorem NoDupWaiterTids_ap_id (a : FutexWaiter) (l : List FutexWaiter) (h : NoDupWaiterTids l) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupWaiterTids (l ++ [a]) := by
  rw [NoDupWaiterTids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
--w140
theorem ht (k : Nat) (l : List FutexWaiter) : hasTid k l = false ↔ ∀ x ∈ l, x.tid ≠ k := by
  induction l with
  | nil => simp [hasTid]
  | cons a t ih => simp [hasTid, ih]
theorem nd (l : List FutexWaiter) : NoDupWaiterTids l ↔ (l.map (fun w => w.tid)).Nodup := by
  induction l with
  | nil => simp [NoDupWaiterTids]
  | cons a t ih => simp only [NoDupWaiterTids, ih, ht, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
theorem wa (m : Nat) (l : List FutexWaiter) : ∀ n, (wakeBitsetAux n m l).1.Sublist l ∧ (wakeBitsetAux n m l).1.length + (wakeBitsetAux n m l).2 = l.length := by
  induction l with
  | nil => intro n; simp [wakeBitsetAux]
  | cons a t ih => intro n; simp only [wakeBitsetAux]; split
                   · have q := ih (n - 1); exact ⟨q.1.cons _, by simp only [List.length_cons]; omega⟩
                   · have q := ih n; exact ⟨q.1.cons_cons _, by simp only [List.length_cons]; omega⟩
theorem stk (l : List FutexWaiter) : ∀ n, (splitTake n l).1 ++ (splitTake n l).2 = l := by
  induction l with
  | nil => intro n; simp [splitTake]
  | cons a t ih => intro n; simp only [splitTake]; split
                   · rfl
                   · simp [ih]
theorem mk (s t : FutexState) (h : ValidFutex s) (l : List FutexWaiter) (h1 : (t.q0 ++ t.q1).Perm l) (h2 : l.Sublist (s.q0 ++ s.q1)) (h3 : t.q0.length + t.q1.length + t.wakeTotal = t.enqTotal) : ValidFutex t :=
  ⟨(nd _).2 ((h1.map _).nodup_iff.2 (((nd _).1 h.1).sublist (h2.map _))), fun w hw => h.2.1 w (h2.subset (h1.subset hw)), h3⟩
theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  have hc := h.2.2
  cases op with
  | writeUval f v => cases f <;> exact h
  | waitBitset f k e b => simp only [stepFutex]; split
                          · exact h
                          · rename_i c; split
                            · exact h
                            · split
                              · exact h
                              · rename_i d; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ht] at d; simp at c
                                have base : ValidFutex { s with q0 := { tid := k, bitset := b } :: s.q0, enqTotal := s.enqTotal + 1 } := by
                                  refine ⟨⟨(ht _ _).2 fun x hx => ?_, h.1⟩, fun x hx => ?_, by simp only [List.length_cons]; omega⟩
                                  · rcases List.mem_append.1 hx with g | g
                                    · exact d.1 x g
                                    · exact d.2 x g
                                  · simp only [List.cons_append, List.mem_cons] at hx; rcases hx with g | g
                                    · rw [g]; exact c
                                    · exact h.2.1 x g
                                cases f
                                · exact mk _ _ base _ ((List.perm_append_comm (l₁ := s.q0) (l₂ := [{ tid := k, bitset := b }])).append_right _) (List.Sublist.refl _) (by simp [setQ, getQ]; omega)
                                · refine mk _ _ base _ (?_ : List.Perm (s.q0 ++ (s.q1 ++ [{ tid := k, bitset := b }])) _) (List.Sublist.refl _) (by simp [setQ, getQ]; omega)
                                  rw [← List.append_assoc]; exact List.perm_append_comm
  | wakeBitset f n m => simp only [stepFutex]; split
                        · exact h
                        · cases f
                          · have q := wa m s.q0 n; exact mk s _ h _ (List.Perm.refl _) (q.1.append (List.Sublist.refl _)) (by simp only [setQ, getQ]; omega)
                          · have q := wa m s.q1 n; exact mk s _ h _ (List.Perm.refl _) ((List.Sublist.refl _).append q.1) (by simp only [setQ, getQ]; omega)
  | cmpRequeue a b e n r => simp only [stepFutex]; split
                            · exact h
                            · rename_i c; split
                              · exact h
                              · have q1 := stk (getQ s a) n; have q2 := stk (splitTake n (getQ s a)).2 r
                                generalize splitTake r (splitTake n (getQ s a)).2 = z at q2 ⊢; generalize splitTake n (getQ s a) = y at q1 q2 ⊢
                                obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z; dsimp only at q1 q2 ⊢; subst q2
                                cases a <;> cases b
                                · simp at c
                                · simp only [getQ] at q1; have L := congrArg List.length q1; simp at L
                                  refine mk s _ h (z1 ++ (z2 ++ s.q1)) (?_ : List.Perm (z2 ++ (s.q1 ++ z1)) _) ?_ (by simp [setQ, getQ]; omega)
                                  · rw [← List.append_assoc]; exact List.perm_append_comm
                                  · rw [← q1]; simp
                                · simp only [getQ] at q1; have L := congrArg List.length q1; simp at L
                                  refine mk s _ h ((s.q0 ++ z1) ++ z2) (List.Perm.refl _) ?_ (by simp [setQ, getQ]; omega)
                                  rw [← q1]; simp
                                · simp at c

--nohint ht
--nohint nd
--nohint wa
--nohint stk
--nohint mk
--nohint step_ok
theorem wn (m : Nat) (l : List FutexWaiter) : ∀ n, (∀ w ∈ l, w.bitset &&& m = 0) → wakeBitsetAux n m l = (l, 0) := by
  induction l with
  | nil => intro n _; rfl
  | cons a t ih => intro n h; simp [wakeBitsetAux, h a (by simp), ih n (fun w hw => h w (by simp [hw]))]
theorem wc (m : Nat) (l : List FutexWaiter) : ∀ n, (wakeBitsetAux n m l).2 ≤ n := by
  induction l with
  | nil => intro n; simp [wakeBitsetAux]
  | cons a t ih => intro n; simp only [wakeBitsetAux]; split
                   · rename_i c; simp at c; have := ih (n - 1); dsimp only; omega
                   · exact ih n


theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutex (initFutex ) := by
  first | (simp [ValidFutex, initFutex, hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; done) | grind [ValidFutex, initFutex, hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc] | (simp [ValidFutex, initFutex, hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; omega)
theorem reach_ok  (ops : List FutexOp) : ValidFutex (runFutex (initFutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutex (initFutex ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutex, initFutex, hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; done) | grind [ValidFutex, initFutex, hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc] | (simp [ValidFutex, initFutex, hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; omega))
  · (simp_all [hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; done)
  · (simp_all [hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; done)
  · (simp_all [hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; done)
  · (simp_all [hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; done)
  · (simp_all [hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; done)
  · (simp_all [hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; done)
  · rfl
  · (simp_all [hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; done)
  · rename_i q n m
    exact (wa m q n).2
  · (simp_all [hasTid, NoDupWaiterTids, wakeBitsetAux, splitTake, getUval, setUval, getQ, setQ, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, hasTid_ex_tid, hasTid_gx, hasTid_app_or, NoDupWaiterTids_ap_id, wn, wc]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
