/-
  AutoPrize (autoprize.org), problem linux-mm-oom-score-adj-min-immune-tif-memdie
  Accepted 2026-12-31, proof id 61268, first solver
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
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateTask_len_le (pid : Nat) (fn : OomTask → OomTask) (l : List OomTask) : (updateTask pid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateTask] | grind (splits := 20) [updateTask, Option.isSome]
theorem updateTask_len_eq (pid : Nat) (fn : OomTask → OomTask) (l : List OomTask) : (updateTask pid fn l).length = l.length := by
  induction l <;> first | grind [updateTask] | grind (splits := 20) [updateTask, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findTask_gs (pid : Nat) (l : List OomTask) (x : OomTask) (h : findTask pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_gn (pid : Nat) (l : List OomTask) (h : findTask pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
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
theorem NoDupNat_pid_ap_id (a : OomTask) (l : List OomTask) (h : NoDupNat (l.map (·.pid))) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateTask_pid_s_hh (pid : Nat) (fn : OomTask → OomTask) (l : List OomTask) (hf_fn : ∀ x, (fn x).pid = x.pid) : ((updateTask pid fn l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [updateTask]
  | cons a0 t ih =>
    simp only [updateTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_pid_updateTask_id (pid : Nat) (fn : OomTask → OomTask) (l : List OomTask) (hf_fn : ∀ x, (fn x).pid = x.pid) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((updateTask pid fn l).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateTask_pid_s_hh pid fn l hf_fn)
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
theorem NoDupNat_OomTask_pid_uq_hh (l : List OomTask) (hn : NoDupNat (l.map (·.pid))) (x y : OomTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_OomTask_pid_ax_hh (l : List OomTask) (a : OomTask) (hn : NoDupNat (l.map (·.pid))) (h : ∀ y ∈ l, y.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateTask_yw (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (x : OomTask) (h : x ∈ updateTask pid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateTask] at h
  | cons a0 t ih => simp only [updateTask] at h; grind
theorem updateTask_yz_hh (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (h : ∀ y ∈ l, y.pid ≠ pid0) : updateTask pid0 fn0 l = l := by
  induction l with
  | nil => simp [updateTask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateTask, *]
theorem updateTask_pid_yk_hh (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (hf : ∀ y, (fn0 y).pid = y.pid) (hn : (l.map (·.pid)).Nodup) (x : OomTask) (h : x ∈ updateTask pid0 fn0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateTask] at h
  | cons a0 t ih => have hz := updateTask_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateTask] at h; grind
theorem updateTask_findTask_fs (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (hf : ∀ y, (fn0 y).pid = y.pid) : findTask pid0 (updateTask pid0 fn0 l) = (findTask pid0 l).map fn0 := by
  induction l with
  | nil => simp [updateTask, findTask]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> simp [updateTask, findTask, c, hf, ih]
theorem updateTask_findTask_fo (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (j : Nat) (hf : ∀ y, (fn0 y).pid = y.pid) (hj : j ≠ pid0) : findTask j (updateTask pid0 fn0 l) = findTask j l := by
  induction l with
  | nil => simp [updateTask, findTask]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> by_cases c2 : a0.pid = j <;> first | (simp [updateTask, findTask, c, c2, hf, ih]; done) | (simp [updateTask, findTask, c, c2, hf, ih] <;> simp_all; done) | grind [updateTask, findTask]
theorem updateTask_NoDupNat_yi_hh (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (y : OomTask) (hn : NoDupNat (l.map (·.pid))) (h : y ∈ l) : (y ∈ updateTask pid0 fn0 l ∧ y.pid ≠ pid0) ∨ (fn0 y ∈ updateTask pid0 fn0 l ∧ y.pid = pid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateTask_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pid = pid0
      · exact Or.inr ⟨by simp [updateTask, c], c⟩
      · exact Or.inl ⟨by simp [updateTask, c], c⟩
    · by_cases c : a0.pid = pid0
      · have e : y.pid ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateTask, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateTask, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateTask, c, q.1], q.2⟩
grind_pattern updateTask_NoDupNat_yi_hh => updateTask pid0 fn0 l, y ∈ l
theorem updateTask_NoDupNat_ye_hh (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (e x : OomTask) (hf : ∀ y, (fn0 y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (hm : e ∈ l) (hk : e.pid = pid0) (h : x ∈ updateTask pid0 fn0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateTask_pid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_OomTask_pid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateTask_NoDupNat_ye_hh => x ∈ updateTask pid0 fn0 l, e ∈ l
theorem updateTask_NoDupNat_yk (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (hf : ∀ y, (fn0 y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (x : OomTask) (h : x ∈ updateTask pid0 fn0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateTask_pid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findTask_pk_hh (pid0 : Nat) (l : List OomTask) (e : OomTask) (h : findTask pid0 l = some e) : e ∈ l ∧ (e.pid == pid0) := by
  induction l generalizing e with
  | nil => simp [findTask] at h
  | cons a0 t ih => first | grind [findTask] | (simp only [findTask] at h; (repeat' split at h) <;> grind)
grind_pattern findTask_pk_hh => findTask pid0 l, some e
theorem findTask_pk (pid0 : Nat) (l : List OomTask) (e : OomTask) (h : findTask pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findTask] at h
  | cons a0 t ih => first | grind [findTask] | (simp only [findTask] at h; (repeat' split at h) <;> grind)
theorem selectBestAux_pk (totalPages0 : Nat)  (l : List OomTask) : ∀ (best0 : Option OomTask) (e : OomTask) (h : selectBestAux totalPages0 best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [selectBestAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [selectBestAux] | (cases o <;> simp only [selectBestAux] at h <;> grind)
theorem selectBestVictim_pk (totalPages0 : Nat) (tasks0 : List OomTask) (e : OomTask) (h : selectBestVictim totalPages0 tasks0 = some e) : e ∈ tasks0 := by
  grind [selectBestVictim, findTask_pk, selectBestAux_pk, List.mem_filter]
theorem updateTask_mp_hh (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) : updateTask pid0 fn0 l = l.map (fun y => (if y.pid == pid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateTask, List.map_cons, ih]
theorem updateTask_mp_e_hh (pid0 : Nat) (fn0 : OomTask → OomTask) (l : List OomTask) (x : OomTask) (h : x ∈ updateTask pid0 fn0 l) : ∃ y ∈ l, x = (if y.pid == pid0 then fn0 y else y) := by
  rw [updateTask_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateTask_mp_e_hh => x ∈ updateTask pid0 fn0 l
--auto
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
def cn (g : OomTask → Nat) : List OomTask → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : OomTask → Nat) (l : List OomTask) (x : OomTask) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : OomTask → OomTask) (l : List OomTask) (h : i ∉ l.map (·.pid)) : updateTask i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateTask]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : OomTask → OomTask) (l : List OomTask) (p : OomTask) (h : findTask i l = some p) (n : NoDupNat (l.map (·.pid))) (hk : (f p).pid = p.pid) : (p ∈ l ∧ p.pid = i) ∧ (updateTask i f l).map (·.pid) = l.map (·.pid) ∧ (∀ x ∈ updateTask i f l, x = f p ∨ (x ∈ l ∧ x.pid ≠ i)) ∧ (∀ g : OomTask → Nat, cn g (updateTask i f l) + g p = cn g l + g (f p)) ∧ findTask i (updateTask i f l) = some (f p) ∧ f p ∈ updateTask i f l ∧ ∀ y ∈ l, y.pid ≠ i → y ∈ updateTask i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findTask] at h; simp only [updateTask]; split at h
    · rename_i z; cases h; have z' : p.pid = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findTask]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.pid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findTask]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List OomTask) (h : NoDupNat (l.map (·.pid))) (d : OomTask) (m : d ∈ l) : findTask d.pid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findTask]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem sb (n : Nat) (l : List OomTask) : ∀ b v, (∀ x, b = some x → oomBadness n x > 0) → selectBestAux n b l = some v → (b = some v ∨ v ∈ l) ∧ oomBadness n v > 0 ∧ (∀ x, b = some x → oomBadness n x ≤ oomBadness n v) ∧ ∀ u ∈ l, oomBadness n u ≤ oomBadness n v := by
  induction l with
  | nil => intro b v g h; have h : b = some v := h; exact ⟨Or.inl h, g v h, fun x q => (by rw [h] at q; cases q; exact Nat.le_refl _), fun u m => (by cases m)⟩
  | cons a t ih =>
    intro b v g h; simp only [selectBestAux] at h
    have S : oomBadness n a > 0 → selectBestAux n (some a) t = some v → (v ∈ a :: t) ∧ oomBadness n v > 0 ∧ ∀ u ∈ a :: t, oomBadness n u ≤ oomBadness n v := fun z h => by
      obtain ⟨i1, i2, i3, i4⟩ := ih (some a) v (fun x q => by cases q; exact z) h
      refine ⟨i1.elim (fun q => (by cases q; exact List.mem_cons_self)) (List.mem_cons_of_mem _), i2, fun u m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; exact i3 a rfl
      · exact i4 u m
    split at h
    · rename_i z; have z : oomBadness n a = 0 := by simpa using z
      obtain ⟨i1, i2, i3, i4⟩ := ih b v g h; refine ⟨i1.imp id (List.mem_cons_of_mem _), i2, i3, fun u m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m, z]; exact Nat.zero_le _
      · exact i4 u m
    · rename_i z; have z : oomBadness n a > 0 := Nat.pos_of_ne_zero (by simpa using z)
      split at h
      · obtain ⟨j1, j2, j3⟩ := S z h; exact ⟨Or.inr j1, j2, fun x q => (by cases q), j3⟩
      · rename_i y; split at h
        · rename_i k; obtain ⟨j1, j2, j3⟩ := S z h; exact ⟨Or.inr j1, j2, fun x q => (by cases q; exact Nat.le_trans (Nat.le_of_lt k) (j3 a List.mem_cons_self)), j3⟩
        · rename_i k; obtain ⟨i1, i2, i3, i4⟩ := ih (some y) v g h; refine ⟨i1.imp id (List.mem_cons_of_mem _), i2, i3, fun u m => ?_⟩
          rcases List.mem_cons.1 m with m | m
          · rw [m]; exact Nat.le_trans (Nat.le_of_not_lt k) (i3 y rfl)
          · exact i4 u m
theorem op (n : Nat) (v : OomTask) (h : oomBadness n v > 0) : v.exited = false ∧ v.scoreAdj > -1000 := by
  unfold oomBadness at h; split at h
  · exact absurd h (Nat.lt_irrefl _)
  · rename_i z; simp at z; exact ⟨z.1, z.2⟩
theorem sv (n : Nat) (l : List OomTask) (v : OomTask) (h : selectBestVictim n l = some v) : v ∈ l ∧ oomBadness n v > 0 ∧ ∀ u ∈ l, oomBadness n u ≤ oomBadness n v := by
  obtain ⟨i1, i2, -, i4⟩ := sb n l none v (fun x q => (by cases q)) h; exact ⟨i1.elim (fun q => (by cases q)) id, i2, i4⟩
def T (t : OomTask) : Prop := -1000 ≤ t.scoreAdj ∧ t.scoreAdj ≤ 1000 ∧ (t.exited = true → t.tifMemdie = false) ∧ (t.tifMemdie = true → t.killed = true ∧ t.exited = false)
def K (n : Nat) (L : List OomTask) (A : Option Nat) : Prop := n > 0 ∧ NoDupNat (L.map (·.pid)) ∧ (∀ t ∈ L, T t) ∧ (∀ p, A = some p → ∃ t ∈ L, t.pid = p ∧ t.tifMemdie = true ∧ t.exited = false) ∧ ∀ t ∈ L, t.tifMemdie = true → A = some t.pid
theorem up (n : Nat) (L : List OomTask) (A B : Option Nat) (h : K n L A) (i : Nat) (t : OomTask) (e : findTask i L = some t) (f : OomTask → OomTask) (k : (f t).pid = t.pid) (v : T (f t)) (a : ∀ p, B = some p → (p = i ∧ (f t).tifMemdie = true ∧ (f t).exited = false) ∨ (p ≠ i ∧ A = some p)) (b : (f t).tifMemdie = true → B = some i) (c : ∀ x ∈ L, x.pid ≠ i → x.tifMemdie = true → B = some x.pid) : K n (updateTask i f L) B := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ t e h2 k
  refine ⟨h1, by rw [a2]; exact h2, fun x m => ?_, fun p q => ?_, fun x m q => ?_⟩
  · rcases a3 x m with r | r
    · rw [r]; exact v
    · exact h3 x r.1
  · rcases a p q with ⟨r, r1, r2⟩ | ⟨r, r1⟩
    · exact ⟨_, a6, by rw [k, a0, r], r1, r2⟩
    · obtain ⟨y, y1, y2, y3⟩ := h4 p r1; exact ⟨y, a7 y y1 (by rw [y2]; exact r), y2, y3⟩
  · rcases a3 x m with r | r
    · rw [r] at q ⊢; rw [k, a0]; exact b q
    · exact c x r.1 r.2 q
theorem kp (n : Nat) (L : List OomTask) (A : Option Nat) (h : K n L A) (i : Nat) (t : OomTask) (e : findTask i L = some t) (f : OomTask → OomTask) (k : (f t).pid = t.pid) (v : T (f t)) (z1 : (f t).tifMemdie = t.tifMemdie) (z2 : (f t).exited = t.exited) : K n (updateTask i f L) A := by
  have ⟨h1, h2, h3, h4, h5⟩ := h; have a1 := (ku i id _ t e h2 rfl).1
  refine up n L A A h i t e f k v (fun p q => ?_) (fun q => by rw [z1] at q; have := h5 t a1.1 q; rw [a1.2] at this; exact this) fun x m _ q => h5 x m q
  by_cases r : p = i
  · obtain ⟨y, y1, y2, y3⟩ := h4 p q; have := mf _ h2 y y1; rw [y2, r, e] at this; cases this; rw [z1, z2]; exact Or.inl ⟨r, y3⟩
  · exact Or.inr ⟨r, q⟩
theorem c10 (s : OomState) (a : s.activeMemdie = none) (g : ∀ t ∈ s.tasks, t.exited = true ∨ t.scoreAdj = -1000) : stepOom s .outOfMemory = { s with immuneSkips := s.immuneSkips + 1 } := by
  have e : selectBestVictim s.totalPages s.tasks = none := by
    cases e : selectBestVictim s.totalPages s.tasks with
    | none => rfl
    | some v => obtain ⟨m, p, -⟩ := sv _ _ _ e; have o := op _ _ p; rcases g v m with q | q
                · rw [q] at o; exact absurd o.1 (by decide)
                · rw [q] at o; exact absurd o.2 (by decide)
  simp only [stepOom, a, e]; rfl
theorem ini (l : List (Nat × Nat × Nat × Int)) (n : Nat) (h : n > 0) (g : NoDupNat (l.map (·.1))) (k : ∀ x ∈ l, -1000 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1000) : ValidOom (initOom n l) := by
  refine ⟨h, by simp only [initOom, List.map_map]; exact g, fun t m => ?_, fun p q => (by cases q), fun t m q => ?_⟩
  · obtain ⟨x, m, q⟩ := List.mem_map.1 m; rw [← q]; exact ⟨(k x m).1, (k x m).2, fun _ => rfl, fun q => (by cases q)⟩
  · obtain ⟨x, m, r⟩ := List.mem_map.1 m; rw [← r] at q; cases q
theorem step_ok (s : OomState) (o : OomOp) (hv : ValidOom s) : ValidOom (stepOom s o) := by
  have h : K s.totalPages s.tasks s.activeMemdie := hv; have ⟨h1, h2, h3, h4, h5⟩ := h
  cases o with
  | setScoreAdj i a =>
    simp only [stepOom]; split
    · exact hv
    · rename_i z; simp at z; split
      · exact hv
      · rename_i t e; split
        · exact hv
        · obtain ⟨-, -, v3, v4⟩ := h3 t (ku i id _ t e h2 rfl).1.1
          exact kp _ _ _ h i t e (fun x => { x with scoreAdj := a }) rfl ⟨z.1, z.2, v3, v4⟩ rfl rfl
  | updateMem i a b =>
    simp only [stepOom]; split
    · exact hv
    · rename_i t e; split
      · exact hv
      · exact kp _ _ _ h i t e (fun x => { x with rssPages := a, swapPages := b }) rfl (h3 t (ku i id _ t e h2 rfl).1.1) rfl rfl
  | outOfMemory =>
    simp only [stepOom]; split
    · exact hv
    · rename_i z; have z : s.activeMemdie = none := oi _ (Bool.eq_false_iff.2 z)
      split
      · exact hv
      · rename_i v e; obtain ⟨m, p, -⟩ := sv _ _ _ e; obtain ⟨v1, v2, -, -⟩ := h3 v m; have x := (op _ _ p).1
        exact up _ _ _ _ h v.pid v (mf _ h2 v m) (fun x => { x with tifMemdie := true, killed := true }) rfl ⟨v1, v2, fun q => (by have q : v.exited = true := q; rw [x] at q; cases q), fun _ => ⟨rfl, x⟩⟩ (fun p q => (by cases q; exact Or.inl ⟨rfl, rfl, x⟩)) (fun _ => rfl) fun y my _ q => (by have := h5 y my q; rw [z] at this; cases this)
  | exitTask i =>
    simp only [stepOom]; split
    · exact hv
    · rename_i t e; split
      · exact hv
      · obtain ⟨v1, v2, -, -⟩ := h3 t (ku i id _ t e h2 rfl).1.1
        refine up _ _ _ _ h i t e (fun x => { x with exited := true, tifMemdie := false, rssPages := 0, swapPages := 0 }) rfl ⟨v1, v2, fun _ => rfl, fun q => (by cases q)⟩ (fun p q => ?_) (fun q => (by cases q)) fun y my n q => ?_
        · split at q
          · cases q
          · rename_i z; exact Or.inr ⟨fun r => z (by rw [q, r]; simp), q⟩
        · have w := h5 y my q; rw [if_neg (by rw [w]; simpa using n)]; exact w
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint mf
--nohint sb
--nohint op
--nohint sv
--nohint T
--nohint K
--nohint up
--nohint kp
--nohint ini



theorem run_ok (ops : List OomOp) : ∀ s, ValidOom s → ValidOom (runOom s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b c; exact run_ok _ _ (ini _ _ a b c)
  · grind [ValidOom, stepOom, NoDupNat, findTask, updateTask, oomBadness, selectBestAux, selectBestVictim, findTask_mem, findTask_none, findTask_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, findTask_pk, selectBestAux_pk, selectBestVictim_pk, c10]
  · rename_i h; exact (op _ _ (sv _ _ _ h).2.1).1
  · rename_i h; exact (op _ _ (sv _ _ _ h).2.1).2
  · rename_i h; exact (sv _ _ _ h).2.1
  · rename_i h u m; exact (sv _ _ _ h).2.2 u m
  · grind [ValidOom, stepOom, NoDupNat, findTask, updateTask, oomBadness, selectBestAux, selectBestVictim, findTask_mem, findTask_none, findTask_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, findTask_pk, selectBestAux_pk, selectBestVictim_pk, c10]
  · (simp_all [NoDupNat, findTask, updateTask, oomBadness, selectBestAux, selectBestVictim, initOom, stepOom, runOom, ValidOom, oomWitness, findTask_mem, findTask_none, findTask_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, findTask_pk, selectBestAux_pk, selectBestVictim_pk, c10]; done)
  · (simp_all [NoDupNat, findTask, updateTask, oomBadness, selectBestAux, selectBestVictim, initOom, stepOom, runOom, ValidOom, oomWitness, findTask_mem, findTask_none, findTask_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, findTask_pk, selectBestAux_pk, selectBestVictim_pk, c10]; done)
  · (simp_all [NoDupNat, findTask, updateTask, oomBadness, selectBestAux, selectBestVictim, initOom, stepOom, runOom, ValidOom, oomWitness, findTask_mem, findTask_none, findTask_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, findTask_pk, selectBestAux_pk, selectBestVictim_pk, c10]; done)
  · rename_i h a g; rw [c10 _ a g]
  · rename_i h a g; rw [c10 _ a g]
  · rename_i h a g; rw [c10 _ a g]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
