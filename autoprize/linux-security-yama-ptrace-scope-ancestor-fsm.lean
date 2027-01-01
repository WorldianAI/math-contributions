/-
  AutoPrize (autoprize.org), problem linux-security-yama-ptrace-scope-ancestor-fsm
  Accepted 2026-12-31, proof id 60178, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findYamaTask_mem (k : Nat) (l : List YamaTask) (e : YamaTask) (h : findYamaTask k l = some e) : e ∈ l ∧ e.pid = k := by
  induction l <;> first | grind [findYamaTask] | grind (splits := 20) [findYamaTask, Option.isSome]
theorem findYamaTask_none (k : Nat) (l : List YamaTask) (h : findYamaTask k l = none) : ∀ e ∈ l, e.pid ≠ k := by
  induction l <;> first | grind [findYamaTask] | grind (splits := 20) [findYamaTask, Option.isSome]
theorem findYamaTask_isNone (k : Nat) (l : List YamaTask) (h : (findYamaTask k l).isSome = false) : findYamaTask k l = none := by
  induction l <;> first | grind [findYamaTask, Option.isSome] | grind (splits := 20) [findYamaTask, Option.isSome, Option.isSome]
theorem updateYamaTask_mem (k : Nat) (fn : YamaTask → YamaTask) (l : List YamaTask) (x : YamaTask) (h : x ∈ updateYamaTask k fn l) : x ∈ l ∨ ∃ e, findYamaTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findYamaTask, updateYamaTask] | grind (splits := 20) [findYamaTask, updateYamaTask, Option.isSome]
theorem updateYamaTask_same (k : Nat) (fn : YamaTask → YamaTask) (l : List YamaTask) (hf : ∀ e, (fn e).pid = e.pid) : findYamaTask k (updateYamaTask k fn l) = (findYamaTask k l).map fn := by
  induction l <;> first | grind [findYamaTask, updateYamaTask] | grind (splits := 20) [findYamaTask, updateYamaTask, Option.isSome]
theorem updateYamaTask_other (k j : Nat) (fn : YamaTask → YamaTask) (l : List YamaTask) (hf : ∀ e, (fn e).pid = e.pid) (h : j ≠ k) : findYamaTask j (updateYamaTask k fn l) = findYamaTask j l := by
  induction l <;> first | grind [findYamaTask, updateYamaTask] | grind (splits := 20) [findYamaTask, updateYamaTask, Option.isSome]
theorem updateYamaTask_length (k : Nat) (fn : YamaTask → YamaTask) (l : List YamaTask) : (updateYamaTask k fn l).length = l.length := by
  induction l <;> first | grind [updateYamaTask] | grind (splits := 20) [updateYamaTask, Option.isSome]
theorem findYamaTask_gs (pid : Nat) (l : List YamaTask) (x : YamaTask) (h : findYamaTask pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [findYamaTask] | grind (splits := 20) [findYamaTask, Option.isSome]
theorem findYamaTask_gn (pid : Nat) (l : List YamaTask) (h : findYamaTask pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [findYamaTask] | grind (splits := 20) [findYamaTask, Option.isSome]
theorem noDupYamaTasks_n_hh (l : List YamaTask) : (noDupYamaTasks l) ↔ (l.map (·.pid)).Nodup := by
  induction l with
  | nil => simp [noDupYamaTasks]
  | cons a0 t ih => simp only [noDupYamaTasks, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupYamaTasks_ap_id (a : YamaTask) (l : List YamaTask) (h : noDupYamaTasks l) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : noDupYamaTasks (l ++ [a]) := by
  rw [noDupYamaTasks_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateYamaTask_pid_s_hh (pid : Nat) (f : YamaTask → YamaTask) (l : List YamaTask) (hf_f : ∀ x, (f x).pid = x.pid) : ((updateYamaTask pid f l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [updateYamaTask]
  | cons a0 t ih =>
    simp only [updateYamaTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupYamaTasks_updateYamaTask_id (pid : Nat) (f : YamaTask → YamaTask) (l : List YamaTask) (hf_f : ∀ x, (f x).pid = x.pid) (h : noDupYamaTasks l) : noDupYamaTasks (updateYamaTask pid f l) := by
  rw [noDupYamaTasks_n_hh] at h ⊢; exact h.sublist (updateYamaTask_pid_s_hh pid f l hf_f)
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
theorem noDupYamaTasks_YamaTask_pid_uq_hh (l : List YamaTask) (hn : noDupYamaTasks l) (x y : YamaTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  rw [noDupYamaTasks_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateYamaTask_yw (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (x : YamaTask) (h : x ∈ updateYamaTask pid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateYamaTask] at h
  | cons a0 t ih => simp only [updateYamaTask] at h; grind
theorem updateYamaTask_yz_hh (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (h : ∀ y ∈ l, y.pid ≠ pid0) : updateYamaTask pid0 f0 l = l := by
  induction l with
  | nil => simp [updateYamaTask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateYamaTask, *]
theorem updateYamaTask_pid_yk_hh (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (hf : ∀ y, (f0 y).pid = y.pid) (hn : (l.map (·.pid)).Nodup) (x : YamaTask) (h : x ∈ updateYamaTask pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateYamaTask] at h
  | cons a0 t ih => have hz := updateYamaTask_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateYamaTask] at h; grind
theorem updateYamaTask_findYamaTask_fs (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (hf : ∀ y, (f0 y).pid = y.pid) : findYamaTask pid0 (updateYamaTask pid0 f0 l) = (findYamaTask pid0 l).map f0 := by
  induction l with
  | nil => simp [updateYamaTask, findYamaTask]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> simp [updateYamaTask, findYamaTask, c, hf, ih]
theorem updateYamaTask_findYamaTask_fo (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (j : Nat) (hf : ∀ y, (f0 y).pid = y.pid) (hj : j ≠ pid0) : findYamaTask j (updateYamaTask pid0 f0 l) = findYamaTask j l := by
  induction l with
  | nil => simp [updateYamaTask, findYamaTask]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> by_cases c2 : a0.pid = j <;> first | (simp [updateYamaTask, findYamaTask, c, c2, hf, ih]; done) | (simp [updateYamaTask, findYamaTask, c, c2, hf, ih] <;> simp_all; done) | grind [updateYamaTask, findYamaTask]
theorem updateYamaTask_noDupYamaTasks_yi_hh (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (y : YamaTask) (hn : noDupYamaTasks l) (h : y ∈ l) : (y ∈ updateYamaTask pid0 f0 l ∧ y.pid ≠ pid0) ∨ (f0 y ∈ updateYamaTask pid0 f0 l ∧ y.pid = pid0) := by
  rw [noDupYamaTasks_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateYamaTask_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pid = pid0
      · exact Or.inr ⟨by simp [updateYamaTask, c], c⟩
      · exact Or.inl ⟨by simp [updateYamaTask, c], c⟩
    · by_cases c : a0.pid = pid0
      · have e : y.pid ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateYamaTask, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateYamaTask, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateYamaTask, c, q.1], q.2⟩
grind_pattern updateYamaTask_noDupYamaTasks_yi_hh => updateYamaTask pid0 f0 l, y ∈ l
theorem updateYamaTask_noDupYamaTasks_ye_hh (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (e x : YamaTask) (hf : ∀ y, (f0 y).pid = y.pid) (hn : noDupYamaTasks l) (hm : e ∈ l) (hk : e.pid = pid0) (h : x ∈ updateYamaTask pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ x = f0 e := by
  have q := hn; rw [noDupYamaTasks_n_hh] at q
  rcases updateYamaTask_pid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupYamaTasks_YamaTask_pid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateYamaTask_noDupYamaTasks_ye_hh => x ∈ updateYamaTask pid0 f0 l, e ∈ l
theorem updateYamaTask_noDupYamaTasks_yk (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (hf : ∀ y, (f0 y).pid = y.pid) (hn : noDupYamaTasks l) (x : YamaTask) (h : x ∈ updateYamaTask pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  rw [noDupYamaTasks_n_hh] at hn; exact updateYamaTask_pid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findYamaTask_pk_hh (pid0 : Nat) (l : List YamaTask) (e : YamaTask) (h : findYamaTask pid0 l = some e) : e ∈ l ∧ (e.pid == pid0) := by
  induction l generalizing e with
  | nil => simp [findYamaTask] at h
  | cons a0 t ih => first | grind [findYamaTask] | (simp only [findYamaTask] at h; (repeat' split at h) <;> grind)
grind_pattern findYamaTask_pk_hh => findYamaTask pid0 l, some e
theorem findYamaTask_pk (pid0 : Nat) (l : List YamaTask) (e : YamaTask) (h : findYamaTask pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findYamaTask] at h
  | cons a0 t ih => first | grind [findYamaTask] | (simp only [findYamaTask] at h; (repeat' split at h) <;> grind)
--auto
theorem fe (k q : Nat) (f : YamaTask → YamaTask) (hf : ∀ x, (f x).pid = x.pid) (l : List YamaTask) (h : ∃ p, findYamaTask q l = some p) : ∃ p, findYamaTask q (updateYamaTask k f l) = some p := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    obtain ⟨p, hp⟩ := h; simp only [findYamaTask] at hp; simp only [updateYamaTask]; split
    · simp only [findYamaTask, hf]; split
      · exact ⟨_, rfl⟩
      · rename_i c; rw [if_neg c] at hp; exact ⟨p, hp⟩
    · simp only [findYamaTask]; split
      · exact ⟨_, rfl⟩
      · rename_i c; rw [if_neg c] at hp; exact ih ⟨p, hp⟩
theorem pu (k : Nat) (f : YamaTask → YamaTask) (hf : ∀ x, (f x).pid = x.pid ∧ (f x).parentPid = x.parentPid) (l : List YamaTask) (h : parentInTail l) : parentInTail (updateYamaTask k f l) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    obtain ⟨h1, h2, h3⟩ := h; simp only [updateYamaTask]; split
    · exact ⟨by rw [(hf a).1]; exact h1, by rw [(hf a).2]; exact h2, h3⟩
    · exact ⟨h1, h2.imp id (fe k _ f (fun x => (hf x).1) t), ih h3⟩
theorem pp (l : List YamaTask) (h : parentInTail l) (k : Nat) : ∀ t, findYamaTask k l = some t → 0 < t.pid ∧ 0 < l.length := by
  induction l with
  | nil => intro t e; simp [findYamaTask] at e
  | cons a r ih => intro t e; simp only [findYamaTask] at e; split at e
                   · cases e; exact ⟨h.1, Nat.succ_pos _⟩
                   · exact ⟨(ih h.2.2 t e).1, Nat.succ_pos _⟩
theorem anc (l : List YamaTask) (h : parentInTail l) (a b : YamaTask) (ha : findYamaTask a.pid l = some a) (hb : findYamaTask b.pid l = some b) (e : b.parentPid = a.pid ∨ isAncestor l a.pid b.pid = true) : isAncestor l a.pid b.pid = true := by
  rcases e with e | e
  · have p := pp l h _ _ ha
    unfold isAncestor; cases n : l.length with
    | zero => omega
    | succ m => simp only [isAncestorFuel, hb]; rw [if_pos (by simp [e]; omega)]
  · exact e
theorem ns (ops : List YamaOp) : ∀ s : YamaState, s.scope = .noAttach → (runYama s ops).scope = .noAttach := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; refine ih _ ?_; cases a <;> simp only [stepYama] <;> (repeat' split) <;> first | exact h | simp_all
--nohint fe
--nohint pu
--nohint pp
--nohint anc
--nohint ns

set_option maxHeartbeats 0 in
theorem step_ok (s : YamaState) (op : YamaOp) (h : ValidYama s) : ValidYama (stepYama s op) := by
  simp only [ValidYama] at h
  cases op <;> (try simp only [stepYama]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidYama]); (repeat' apply And.intro)))
  · grind [findYamaTask, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, findYamaTask_gs, findYamaTask_gn, findYamaTask_pk]
  · grind [findYamaTask, noDupYamaTasks, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, findYamaTask_pk]
  · grind [findYamaTask, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, findYamaTask_gs, findYamaTask_gn, findYamaTask_pk]
  · (simp_all [Option.isSome] <;> grind [findYamaTask, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, findYamaTask_gs, findYamaTask_gn, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, findYamaTask_pk])
  · grind [findYamaTask, parentInTail, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, findYamaTask_gs, findYamaTask_gn, findYamaTask_pk]
  · grind [findYamaTask, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, findYamaTask_gs, findYamaTask_gn, findYamaTask_pk]
  · grind [findYamaTask, updateYamaTask, noDupYamaTasks, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]
  · refine pu _ _ ?_ _ h.2.1; exact fun _ => ⟨rfl, rfl⟩
  · (simp_all [Option.isSome] <;> grind [findYamaTask, updateYamaTask, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk])
  · grind [findYamaTask, updateYamaTask, noDupYamaTasks, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]
  · refine pu _ _ ?_ _ h.2.1; exact fun _ => ⟨rfl, rfl⟩
  · grind [findYamaTask, updateYamaTask, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, findYamaTask_pk]
theorem run_ok (ops : List YamaOp) : ∀ s, ValidYama s → ValidYama (runYama s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidYama (initYama ) := by
  first | (simp [ValidYama, initYama, findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]; done) | grind [ValidYama, initYama, findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk] | (simp [ValidYama, initYama, findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]; omega)
theorem reach_ok  (ops : List YamaOp) : ValidYama (runYama (initYama ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runYama (initYama ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidYama, initYama, findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]; done) | grind [ValidYama, initYama, findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk] | (simp [ValidYama, initYama, findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]; omega))
  · rename_i s a b v sc ha hb e; have q := anc _ v.2.1 a b ha hb e
    have z : yamaAllows s.scope s.tasks a b = true := by rw [sc]; simp [yamaAllows, q]
    simp only [stepYama, ha, hb, z]; rfl
  · (simp_all [findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, initYama, stepYama, runYama, ValidYama, yamaWitnessTrace, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]; done)
  · grind [ValidYama, stepYama, findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]
  · grind [ValidYama, stepYama, findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]
  · exact ns _ _ (by assumption)
  · grind [ValidYama, stepYama, findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]
  · (simp_all [findYamaTask, updateYamaTask, noDupYamaTasks, parentInTail, isAncestorFuel, isAncestor, yamaAllows, initYama, stepYama, runYama, ValidYama, yamaWitnessTrace, findYamaTask_mem, findYamaTask_none, findYamaTask_isNone, updateYamaTask_mem, updateYamaTask_same, updateYamaTask_other, updateYamaTask_length, findYamaTask_gs, findYamaTask_gn, noDupYamaTasks_ap_id, noDupYamaTasks_updateYamaTask_id, updateYamaTask_yw, updateYamaTask_findYamaTask_fs, updateYamaTask_findYamaTask_fo, updateYamaTask_noDupYamaTasks_yk, findYamaTask_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
