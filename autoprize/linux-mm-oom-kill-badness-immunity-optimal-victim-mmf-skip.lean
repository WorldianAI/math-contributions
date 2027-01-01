/-
  AutoPrize (autoprize.org), problem linux-mm-oom-kill-badness-immunity-optimal-victim-mmf-skip
  Accepted 2026-12-31, proof id 60871, later solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findTask_mem (k : Nat) (l : List OomTask) (e : OomTask) (h : findTask k l = some e) : e ∈ l ∧ e.pid = k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_none (k : Nat) (l : List OomTask) (h : findTask k l = none) : ∀ e ∈ l, e.pid ≠ k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_isNone (k : Nat) (l : List OomTask) (h : (findTask k l).isSome = false) : findTask k l = none := by
  induction l <;> first | grind [findTask, Option.isSome] | grind (splits := 20) [findTask, Option.isSome, Option.isSome]
theorem findTask_uniq (l : List OomTask) (e : OomTask) (hn : NoDupPids l) (h : e ∈ l) : findTask e.pid l = some e := by
  induction l <;> first | grind [findTask, NoDupPids] | grind (splits := 20) [findTask, NoDupPids, Option.isSome]
theorem updTask_mem (k : Nat) (fn : OomTask → OomTask) (l : List OomTask) (x : OomTask) (h : x ∈ updTask k fn l) : x ∈ l ∨ ∃ e, findTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findTask, updTask] | grind (splits := 20) [findTask, updTask, Option.isSome]
theorem updTask_same (k : Nat) (fn : OomTask → OomTask) (l : List OomTask) (hf : ∀ e, (fn e).pid = e.pid) : findTask k (updTask k fn l) = (findTask k l).map fn := by
  induction l <;> first | grind [findTask, updTask] | grind (splits := 20) [findTask, updTask, Option.isSome]
theorem updTask_other (k j : Nat) (fn : OomTask → OomTask) (l : List OomTask) (hf : ∀ e, (fn e).pid = e.pid) (h : j ≠ k) : findTask j (updTask k fn l) = findTask j l := by
  induction l <;> first | grind [findTask, updTask] | grind (splits := 20) [findTask, updTask, Option.isSome]
theorem updTask_memk (k : Nat) (fn : OomTask → OomTask) (l : List OomTask) (x : OomTask) (hf : ∀ e, (fn e).pid = e.pid) (hn : NoDupPids l) (h : x ∈ updTask k fn l) : (x ∈ l ∧ x.pid ≠ k) ∨ ∃ e, findTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findTask, updTask, NoDupPids, updTask_mem, findTask_mem] | grind (splits := 20) [findTask, updTask, NoDupPids, updTask_mem, findTask_mem, Option.isSome]
theorem countEligible_updTask (k : Nat) (fn : OomTask → OomTask) (l : List OomTask) (e : OomTask) (h : findTask k l = some e) : countEligible (updTask k fn l) + ((if taskEligible e then 1 else 0)) = countEligible l + ((if taskEligible (fn e) then 1 else 0)) := by
  induction l <;> first | grind [findTask, updTask, countEligible] | grind (splits := 20) [findTask, updTask, countEligible, Option.isSome]
theorem countEligible_findTask_le (k : Nat) (l : List OomTask) (e : OomTask) (h : findTask k l = some e) : ((if taskEligible e then 1 else 0)) ≤ countEligible l := by
  induction l <;> first | grind [findTask, countEligible] | grind (splits := 20) [findTask, countEligible, Option.isSome]
theorem updTask_length (k : Nat) (fn : OomTask → OomTask) (l : List OomTask) : (updTask k fn l).length = l.length := by
  induction l <;> first | grind [updTask] | grind (splits := 20) [updTask, Option.isSome]
theorem NoDupPids_updTask (k : Nat) (fn : OomTask → OomTask) (l : List OomTask) (hf : ∀ e, (fn e).pid = e.pid) (h : NoDupPids l) : NoDupPids (updTask k fn l) := by
  induction l <;> first | grind [updTask, NoDupPids, findTask_mem, updTask_mem] | grind (splits := 20) [updTask, NoDupPids, findTask_mem, updTask_mem, Option.isSome]
theorem countEligible_append (l m : List OomTask) : countEligible (l ++ m) = countEligible l + countEligible m := by
  induction l <;> first | grind [countEligible] | grind (splits := 20) [countEligible, Option.isSome]
theorem NoDupPids_append (l : List OomTask) (a : OomTask) (h : NoDupPids l) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupPids (l ++ [a]) := by
  induction l <;> first | grind [NoDupPids] | grind (splits := 20) [NoDupPids, Option.isSome]
theorem NoDupPids_cat_pid (l m : List OomTask) : NoDupPids (l ++ m) ↔ NoDupPids l ∧ NoDupPids m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pid ≠ y.pid := by
  induction l <;> first | grind [NoDupPids] | grind (splits := 20) [NoDupPids, Option.isSome]
theorem findTask_gs (pid : Nat) (l : List OomTask) (x : OomTask) (h : findTask pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_gn (pid : Nat) (l : List OomTask) (h : findTask pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem hasReapableMm_gx (mmId : Nat) (l : List OomTask) : hasReapableMm mmId l = true ↔ ∃ x ∈ l, ((x.mmId == mmId && x.killed && !x.mmfOomSkip)) := by
  induction l <;> first | grind [hasReapableMm] | grind (splits := 20) [hasReapableMm, Option.isSome]
theorem hasReapableMm_app_or (mmId : Nat) (l m : List OomTask) : hasReapableMm mmId (l ++ m) = (hasReapableMm mmId l || hasReapableMm mmId m) := by
  induction l <;> first | grind [hasReapableMm] | grind (splits := 20) [hasReapableMm, Option.isSome]
theorem countEligible_app_add  (l m : List OomTask) : countEligible  (l ++ m) = countEligible  l + countEligible  m := by
  induction l <;> first | grind [countEligible] | grind (splits := 20) [countEligible, Option.isSome]
theorem NoDupPids_n_hh (l : List OomTask) : (NoDupPids l) ↔ (l.map (·.pid)).Nodup := by
  induction l with
  | nil => simp [NoDupPids]
  | cons a0 t ih => simp only [NoDupPids, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupPids_ap_id (a : OomTask) (l : List OomTask) (h : NoDupPids l) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupPids (l ++ [a]) := by
  rw [NoDupPids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updTask_pid_s_hh (pid : Nat) (fn : OomTask → OomTask) (l : List OomTask) (hf_fn : ∀ x, (fn x).pid = x.pid) : ((updTask pid fn l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [updTask]
  | cons a0 t ih =>
    simp only [updTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupPids_updTask_id (pid : Nat) (fn : OomTask → OomTask) (l : List OomTask) (hf_fn : ∀ x, (fn x).pid = x.pid) (h : NoDupPids l) : NoDupPids (updTask pid fn l) := by
  rw [NoDupPids_n_hh] at h ⊢; exact h.sublist (updTask_pid_s_hh pid fn l hf_fn)
theorem countEligible_findTask_fle  (k0 : Nat) (l0 : List OomTask) (e0 : OomTask) (h : findTask k0 l0 = some e0) : (if taskEligible e0 then 1 else 0) ≤ countEligible l0 := by
  induction l0 with
  | nil => simp [findTask] at h
  | cons a0 t0 ih =>
    simp only [findTask] at h; split at h
    · cases h; simp only [countEligible]; omega
    · have := ih h; simp only [countEligible]; omega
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
theorem NoDupPids_OomTask_pid_uq_hh (l : List OomTask) (hn : NoDupPids l) (x y : OomTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  rw [NoDupPids_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updTask_yw (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (x : OomTask) (h : x ∈ updTask pid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updTask] at h
  | cons a0 t ih => simp only [updTask] at h; grind
theorem updTask_yz_hh (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (h : ∀ y ∈ l, y.pid ≠ pid0) : updTask pid0 fn0 l = l := by
  induction l with
  | nil => simp [updTask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updTask, *]
theorem updTask_pid_yk_hh (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (hf : ∀ y, (fn0 y).pid = y.pid) (hn : (l.map (·.pid)).Nodup) (x : OomTask) (h : x ∈ updTask pid0 fn0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updTask] at h
  | cons a0 t ih => have hz := updTask_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updTask] at h; grind
theorem countEligible_updTask_ym_hh  (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (e : OomTask) (hn : (l.map (·.pid)).Nodup) (hm : e ∈ l) (hk : e.pid = pid0) : countEligible  (updTask pid0 fn0 l) + countEligible  [e] = countEligible  l + countEligible  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updTask_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updTask, countEligible, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pid = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updTask, countEligible, c] at *; omega
theorem countEligible_updTask_NoDupPids_yp_hh  (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (e : OomTask) (hn : NoDupPids l) (hm : e ∈ l) (hk : e.pid = pid0) : countEligible  (updTask pid0 fn0 l) + countEligible  [e] = countEligible  l + countEligible  [fn0 e] := by
  rw [NoDupPids_n_hh] at hn; exact countEligible_updTask_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countEligible_updTask_NoDupPids_yp_hh => countEligible  (updTask pid0 fn0 l), e ∈ l
theorem updTask_findTask_fs (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (hf : ∀ y, (fn0 y).pid = y.pid) : findTask pid0 (updTask pid0 fn0 l) = (findTask pid0 l).map fn0 := by
  induction l with
  | nil => simp [updTask, findTask]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> simp [updTask, findTask, c, hf, ih]
theorem updTask_findTask_fo (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (j : Nat) (hf : ∀ y, (fn0 y).pid = y.pid) (hj : j ≠ pid0) : findTask j (updTask pid0 fn0 l) = findTask j l := by
  induction l with
  | nil => simp [updTask, findTask]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> by_cases c2 : a0.pid = j <;> first | (simp [updTask, findTask, c, c2, hf, ih]; done) | (simp [updTask, findTask, c, c2, hf, ih] <;> simp_all; done) | grind [updTask, findTask]
theorem updTask_NoDupPids_yi_hh (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (y : OomTask) (hn : NoDupPids l) (h : y ∈ l) : (y ∈ updTask pid0 fn0 l ∧ y.pid ≠ pid0) ∨ (fn0 y ∈ updTask pid0 fn0 l ∧ y.pid = pid0) := by
  rw [NoDupPids_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updTask_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pid = pid0
      · exact Or.inr ⟨by simp [updTask, c], c⟩
      · exact Or.inl ⟨by simp [updTask, c], c⟩
    · by_cases c : a0.pid = pid0
      · have e : y.pid ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updTask, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updTask, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updTask, c, q.1], q.2⟩
grind_pattern updTask_NoDupPids_yi_hh => updTask pid0 fn0 l, y ∈ l
theorem updTask_NoDupPids_ye_hh (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (e x : OomTask) (hf : ∀ y, (fn0 y).pid = y.pid) (hn : NoDupPids l) (hm : e ∈ l) (hk : e.pid = pid0) (h : x ∈ updTask pid0 fn0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupPids_n_hh] at q
  rcases updTask_pid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupPids_OomTask_pid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updTask_NoDupPids_ye_hh => x ∈ updTask pid0 fn0 l, e ∈ l
theorem updTask_NoDupPids_yk (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (hf : ∀ y, (fn0 y).pid = y.pid) (hn : NoDupPids l) (x : OomTask) (h : x ∈ updTask pid0 fn0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  rw [NoDupPids_n_hh] at hn; exact updTask_pid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findTask_pk_hh (pid0 : Nat) (l : List OomTask) (e : OomTask) (h : findTask pid0 l = some e) : e ∈ l ∧ (e.pid == pid0) := by
  induction l generalizing e with
  | nil => simp [findTask] at h
  | cons a0 t ih => first | grind [findTask] | (simp only [findTask] at h; (repeat' split at h) <;> grind)
grind_pattern findTask_pk_hh => findTask pid0 l, some e
theorem findTask_pk (pid0 : Nat) (l : List OomTask) (e : OomTask) (h : findTask pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findTask] at h
  | cons a0 t ih => first | grind [findTask] | (simp only [findTask] at h; (repeat' split at h) <;> grind)
theorem countEligible_ml_hh  (l : List OomTask) (e : OomTask) (h : e ∈ l) : countEligible  [e] ≤ countEligible  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countEligible]; omega
                    · have := ih g; simp only [countEligible] at *; omega
grind_pattern countEligible_ml_hh => countEligible  l, e ∈ l
theorem NoDupPids_pw_hh (l : List OomTask) : NoDupPids l ↔ l.Pairwise (fun uu vv => uu.pid ≠ vv.pid) := by
  induction l with
  | nil => simp [NoDupPids]
  | cons a t ih => first | (simp only [NoDupPids, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupPids]
    | cons c u =>
      simp only [NoDupPids] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupPids_sl_hh (l m : List OomTask) (h : m.Sublist l) (h2 : NoDupPids l) : NoDupPids m := by
  rw [NoDupPids_pw_hh] at *; exact h2.sublist h
theorem NoDupPids_tail_sq (l : List OomTask) (h : NoDupPids l) : NoDupPids l.tail := NoDupPids_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupPids_dropLast_sq (l : List OomTask) (h : NoDupPids l) : NoDupPids l.dropLast := NoDupPids_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem nm (f : OomTask → OomTask) (hf : ∀ t, (f t).pid = t.pid) (l : List OomTask) (h : NoDupPids l) : NoDupPids (l.map f) := by
  induction l with
  | nil => trivial
  | cons a r ih => refine ⟨fun x m => ?_, ih h.2⟩
                   obtain ⟨y, k, e⟩ := List.mem_map.1 m; rw [← e, hf, hf]; exact h.1 y k
theorem el (n : Nat) (t : OomTask) : (taskEligible t = true → 1 ≤ oomBadness n t) ∧ (1 ≤ oomBadness n t → taskEligible t = true) := by
  cases c : taskEligible t with
  | false => refine ⟨fun e => (by cases e), fun e => ?_⟩
             simp [oomBadness, c] at e
  | true => refine ⟨fun _ => ?_, fun _ => rfl⟩
            simp only [oomBadness, c, clampBadness]; rw [if_neg (by decide)]; split <;> omega
theorem s1 (n : Nat) (l : List OomTask) (b : OomTask) : ∃ v, selectBestAux n (some (b, oomBadness n b)) l = some v ∧ (v = b ∨ v ∈ l) ∧ oomBadness n b ≤ oomBadness n v ∧ ∀ t ∈ l, oomBadness n t ≤ oomBadness n v := by
  induction l generalizing b with
  | nil => exact ⟨b, rfl, Or.inl rfl, Nat.le_refl _, fun t m => (by cases m)⟩
  | cons a r ih =>
    simp only [selectBestAux]; split
    · rename_i z; simp only [beq_iff_eq] at z; obtain ⟨v, a1, a2, a3, a4⟩ := ih b
      refine ⟨v, a1, a2.imp id (List.mem_cons_of_mem _), a3, fun t m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m, z]; exact Nat.zero_le _
      · exact a4 t m
    · split
      · rename_i z; obtain ⟨v, a1, a2, a3, a4⟩ := ih a
        refine ⟨v, a1, Or.inr ?_, by omega, fun t m => ?_⟩
        · rcases a2 with a2 | a2
          · rw [a2]; simp
          · exact List.mem_cons_of_mem _ a2
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact a3
          · exact a4 t m
      · rename_i z; obtain ⟨v, a1, a2, a3, a4⟩ := ih b
        refine ⟨v, a1, a2.imp id (List.mem_cons_of_mem _), a3, fun t m => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m]; omega
        · exact a4 t m
theorem sl (n : Nat) (l : List OomTask) (v : OomTask) (h : selectBadProcess n l = some v) : v ∈ l ∧ taskEligible v = true ∧ 1 ≤ oomBadness n v ∧ ∀ t ∈ l, oomBadness n t ≤ oomBadness n v := by
  have k : v ∈ l ∧ 1 ≤ oomBadness n v ∧ ∀ t ∈ l, oomBadness n t ≤ oomBadness n v := by
    simp only [selectBadProcess] at h
    induction l with
    | nil => cases h
    | cons a r ih =>
      simp only [selectBestAux] at h; split at h
      · rename_i z; simp only [beq_iff_eq] at z; obtain ⟨a1, a2, a3⟩ := ih h
        refine ⟨List.mem_cons_of_mem _ a1, a2, fun t m => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m, z]; exact Nat.zero_le _
        · exact a3 t m
      · rename_i z; simp only [beq_iff_eq] at z; obtain ⟨w, a1, a2, a3, a4⟩ := s1 n r a
        rw [a1] at h; cases h
        refine ⟨?_, by omega, fun t m => ?_⟩
        · rcases a2 with a2 | a2
          · rw [a2]; simp
          · exact List.mem_cons_of_mem _ a2
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact a3
          · exact a4 t m
  exact ⟨k.1, (el n v).2 k.2.1, k.2⟩
theorem ce (v : OomTask) (l : List OomTask) : countEligible (l.map (fun t => if t.mmId == v.mmId then { t with killed := true } else t)) ≤ countEligible l ∧ (v ∈ l → taskEligible v = true → countEligible (l.map (fun t => if t.mmId == v.mmId then { t with killed := true } else t)) < countEligible l) := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, fun m => (by cases m)⟩
  | cons a r ih =>
    simp only [List.map_cons, countEligible]
    have q : ∀ t : OomTask, taskEligible { t with killed := true } = false := fun t => (by simp [taskEligible])
    by_cases z : (a.mmId == v.mmId) = true
    · rw [if_pos z, q]; refine ⟨by have := ih.1; simp only [Bool.false_eq_true, if_false]; omega, fun m e => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [← m, e]; have := ih.1; simp only [Bool.false_eq_true, if_false, if_true]; omega
      · have := ih.2 m e; simp only [Bool.false_eq_true, if_false]; omega
    · rw [if_neg z]; refine ⟨by have := ih.1; omega, fun m e => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · exact absurd (by rw [m]; simp) z
      · have := ih.2 m e; omega
--nohint nm
--nohint el
--nohint s1
--nohint sl
--nohint ce

set_option maxHeartbeats 0 in
theorem step_ok (s : OomState) (op : OomOp) (h : ValidOom s) : ValidOom (stepOom s op) := by
  simp only [ValidOom] at h
  cases op <;> (try simp only [stepOom]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidOom]); (repeat' apply And.intro)))
  · omega
  · grind [oomScoreAdjMin, oomScoreAdjMax, findTask, NoDupPids, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, NoDupPids_append, NoDupPids_cat_pid, findTask_gs, findTask_gn, NoDupPids_ap_id, findTask_pk, NoDupPids_tail_sq, NoDupPids_dropLast_sq]
  · grind [oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, findTask, findTask_mem, findTask_none, findTask_isNone, findTask_gs, findTask_gn, findTask_pk]
  · omega
  · grind [oomScoreAdjMin, oomScoreAdjMax, updTask, NoDupPids, updTask_length, NoDupPids_updTask, NoDupPids_append, NoDupPids_cat_pid, NoDupPids_ap_id, NoDupPids_updTask_id, updTask_yw, updTask_NoDupPids_yk, NoDupPids_tail_sq, NoDupPids_dropLast_sq]
  · grind [oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, updTask, updTask_length, updTask_yw]
  · omega
  · exact nm _ (fun t => by split <;> rfl) _ h.2.1
  · grind [oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, selectBestAux, selectBadProcess]
  · omega
  · exact nm _ (fun t => by split <;> rfl) _ h.2.1
  · grind [oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, hasReapableMm, hasReapableMm_gx, hasReapableMm_app_or]
theorem run_ok (ops : List OomOp) : ∀ s, ValidOom s → ValidOom (runOom s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidOom, initOom, oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, selectBestAux, selectBadProcess, findTask, updTask, hasReapableMm, countEligible, NoDupPids, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updTask_mem, updTask_same, updTask_other, updTask_memk, countEligible_updTask, countEligible_findTask_le, updTask_length, NoDupPids_updTask, countEligible_append, NoDupPids_append, NoDupPids_cat_pid, findTask_gs, findTask_gn, hasReapableMm_gx, hasReapableMm_app_or, countEligible_app_add, NoDupPids_ap_id, NoDupPids_updTask_id, countEligible_findTask_fle, updTask_yw, updTask_findTask_fs, updTask_findTask_fo, updTask_NoDupPids_yk, findTask_pk, NoDupPids_tail_sq, NoDupPids_dropLast_sq]; done) | grind [ValidOom, initOom, oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, selectBestAux, selectBadProcess, findTask, updTask, hasReapableMm, countEligible, NoDupPids, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updTask_mem, updTask_same, updTask_other, updTask_memk, countEligible_updTask, countEligible_findTask_le, updTask_length, NoDupPids_updTask, countEligible_append, NoDupPids_append, NoDupPids_cat_pid, findTask_gs, findTask_gn, hasReapableMm_gx, hasReapableMm_app_or, countEligible_app_add, NoDupPids_ap_id, NoDupPids_updTask_id, countEligible_findTask_fle, updTask_yw, updTask_findTask_fs, updTask_findTask_fo, updTask_NoDupPids_yk, findTask_pk, NoDupPids_tail_sq, NoDupPids_dropLast_sq] | (simp [ValidOom, initOom, oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, selectBestAux, selectBadProcess, findTask, updTask, hasReapableMm, countEligible, NoDupPids, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updTask_mem, updTask_same, updTask_other, updTask_memk, countEligible_updTask, countEligible_findTask_le, updTask_length, NoDupPids_updTask, countEligible_append, NoDupPids_append, NoDupPids_cat_pid, findTask_gs, findTask_gn, hasReapableMm_gx, hasReapableMm_app_or, countEligible_app_add, NoDupPids_ap_id, NoDupPids_updTask_id, countEligible_findTask_fle, updTask_yw, updTask_findTask_fs, updTask_findTask_fo, updTask_NoDupPids_yk, findTask_pk, NoDupPids_tail_sq, NoDupPids_dropLast_sq]; omega))
  · (simp_all [oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, selectBestAux, selectBadProcess, findTask, updTask, hasReapableMm, countEligible, initOom, stepOom, runOom, NoDupPids, ValidOom, oomWitnessTrace, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updTask_mem, updTask_same, updTask_other, updTask_memk, countEligible_updTask, countEligible_findTask_le, updTask_length, NoDupPids_updTask, countEligible_append, NoDupPids_append, NoDupPids_cat_pid, findTask_gs, findTask_gn, hasReapableMm_gx, hasReapableMm_app_or, countEligible_app_add, NoDupPids_ap_id, NoDupPids_updTask_id, countEligible_findTask_fle, updTask_yw, updTask_findTask_fs, updTask_findTask_fo, updTask_NoDupPids_yk, findTask_pk, NoDupPids_tail_sq, NoDupPids_dropLast_sq]; done)
  · rename_i n l t m e h; have k := (sl _ _ _ h).2.1; simp [taskEligible, e] at k
  · exact (sl _ _ _ (by assumption)).1
  · exact (sl _ _ _ (by assumption)).2.1
  · exact (sl _ _ _ (by assumption)).2.2.1
  · exact (sl _ _ _ (by assumption)).2.2.2 _ (by assumption)
  · rename_i s v h e; have k := sl _ _ _ e; simp only [stepOom, e]; exact (ce v s.tasks).2 k.1 k.2.1
  · grind [ValidOom, stepOom, oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, selectBestAux, selectBadProcess, findTask, updTask, hasReapableMm, countEligible, NoDupPids, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updTask_mem, updTask_same, updTask_other, updTask_memk, countEligible_updTask, countEligible_findTask_le, updTask_length, NoDupPids_updTask, countEligible_append, NoDupPids_append, NoDupPids_cat_pid, findTask_gs, findTask_gn, hasReapableMm_gx, hasReapableMm_app_or, countEligible_app_add, NoDupPids_ap_id, NoDupPids_updTask_id, countEligible_findTask_fle, updTask_yw, updTask_findTask_fs, updTask_findTask_fo, updTask_NoDupPids_yk, findTask_pk, NoDupPids_tail_sq, NoDupPids_dropLast_sq]
  · grind [ValidOom, stepOom, oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, selectBestAux, selectBadProcess, findTask, updTask, hasReapableMm, countEligible, NoDupPids, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updTask_mem, updTask_same, updTask_other, updTask_memk, countEligible_updTask, countEligible_findTask_le, updTask_length, NoDupPids_updTask, countEligible_append, NoDupPids_append, NoDupPids_cat_pid, findTask_gs, findTask_gn, hasReapableMm_gx, hasReapableMm_app_or, countEligible_app_add, NoDupPids_ap_id, NoDupPids_updTask_id, countEligible_findTask_fle, updTask_yw, updTask_findTask_fs, updTask_findTask_fo, updTask_NoDupPids_yk, findTask_pk, NoDupPids_tail_sq, NoDupPids_dropLast_sq]
  · grind [ValidOom, stepOom, oomScoreAdjMin, oomScoreAdjMax, taskEligible, clampBadness, oomBadness, selectBestAux, selectBadProcess, findTask, updTask, hasReapableMm, countEligible, NoDupPids, findTask_mem, findTask_none, findTask_isNone, findTask_uniq, updTask_mem, updTask_same, updTask_other, updTask_memk, countEligible_updTask, countEligible_findTask_le, updTask_length, NoDupPids_updTask, countEligible_append, NoDupPids_append, NoDupPids_cat_pid, findTask_gs, findTask_gn, hasReapableMm_gx, hasReapableMm_app_or, countEligible_app_add, NoDupPids_ap_id, NoDupPids_updTask_id, countEligible_findTask_fle, updTask_yw, updTask_findTask_fs, updTask_findTask_fo, updTask_NoDupPids_yk, findTask_pk, NoDupPids_tail_sq, NoDupPids_dropLast_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
