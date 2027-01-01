/-
  AutoPrize (autoprize.org), problem linux-yama-ptrace-scope-mono-auth
  Accepted 2026-12-31, proof id 61228, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getTask_mem (k : Nat) (l : List YamaTask) (e : YamaTask) (h : getTask k l = some e) : e ∈ l ∧ e.pid = k := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_none (k : Nat) (l : List YamaTask) (h : getTask k l = none) : ∀ e ∈ l, e.pid ≠ k := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_isNone (k : Nat) (l : List YamaTask) (h : (getTask k l).isSome = false) : getTask k l = none := by
  induction l <;> first | grind [getTask, Option.isSome] | grind (splits := 20) [getTask, Option.isSome, Option.isSome]
theorem updateTask_mem (k : Nat) (fn : YamaTask → YamaTask) (l : List YamaTask) (x : YamaTask) (h : x ∈ updateTask k fn l) : x ∈ l ∨ ∃ e, getTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getTask, updateTask] | grind (splits := 20) [getTask, updateTask, Option.isSome]
theorem updateTask_same (k : Nat) (fn : YamaTask → YamaTask) (l : List YamaTask) (hf : ∀ e, (fn e).pid = e.pid) : getTask k (updateTask k fn l) = (getTask k l).map fn := by
  induction l <;> first | grind [getTask, updateTask] | grind (splits := 20) [getTask, updateTask, Option.isSome]
theorem updateTask_other (k j : Nat) (fn : YamaTask → YamaTask) (l : List YamaTask) (hf : ∀ e, (fn e).pid = e.pid) (h : j ≠ k) : getTask j (updateTask k fn l) = getTask j l := by
  induction l <;> first | grind [getTask, updateTask] | grind (splits := 20) [getTask, updateTask, Option.isSome]
theorem updateTask_length (k : Nat) (fn : YamaTask → YamaTask) (l : List YamaTask) : (updateTask k fn l).length = l.length := by
  induction l <;> first | grind [updateTask] | grind (splits := 20) [updateTask, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getTask_gs (pid : Nat) (l : List YamaTask) (x : YamaTask) (h : getTask pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_gn (pid : Nat) (l : List YamaTask) (h : getTask pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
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
theorem NoDupNat_pid_ap_id (a : YamaTask) (l : List YamaTask) (h : NoDupNat (l.map (·.pid))) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateTask_pid_s_hh (pid : Nat) (f : YamaTask → YamaTask) (l : List YamaTask) (hf_f : ∀ x, (f x).pid = x.pid) : ((updateTask pid f l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [updateTask]
  | cons a0 t ih =>
    simp only [updateTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_pid_updateTask_id (pid : Nat) (f : YamaTask → YamaTask) (l : List YamaTask) (hf_f : ∀ x, (f x).pid = x.pid) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((updateTask pid f l).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateTask_pid_s_hh pid f l hf_f)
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
theorem NoDupNat_YamaTask_pid_uq_hh (l : List YamaTask) (hn : NoDupNat (l.map (·.pid))) (x y : YamaTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_YamaTask_pid_ax_hh (l : List YamaTask) (a : YamaTask) (hn : NoDupNat (l.map (·.pid))) (h : ∀ y ∈ l, y.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateTask_yw (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (x : YamaTask) (h : x ∈ updateTask pid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateTask] at h
  | cons a0 t ih => simp only [updateTask] at h; grind
theorem updateTask_yz_hh (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (h : ∀ y ∈ l, y.pid ≠ pid0) : updateTask pid0 f0 l = l := by
  induction l with
  | nil => simp [updateTask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateTask, *]
theorem updateTask_pid_yk_hh (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (hf : ∀ y, (f0 y).pid = y.pid) (hn : (l.map (·.pid)).Nodup) (x : YamaTask) (h : x ∈ updateTask pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateTask] at h
  | cons a0 t ih => have hz := updateTask_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateTask] at h; grind
theorem updateTask_getTask_fs (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (hf : ∀ y, (f0 y).pid = y.pid) : getTask pid0 (updateTask pid0 f0 l) = (getTask pid0 l).map f0 := by
  induction l with
  | nil => simp [updateTask, getTask]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> simp [updateTask, getTask, c, hf, ih]
theorem updateTask_getTask_fo (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (j : Nat) (hf : ∀ y, (f0 y).pid = y.pid) (hj : j ≠ pid0) : getTask j (updateTask pid0 f0 l) = getTask j l := by
  induction l with
  | nil => simp [updateTask, getTask]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> by_cases c2 : a0.pid = j <;> first | (simp [updateTask, getTask, c, c2, hf, ih]; done) | (simp [updateTask, getTask, c, c2, hf, ih] <;> simp_all; done) | grind [updateTask, getTask]
theorem updateTask_NoDupNat_yi_hh (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (y : YamaTask) (hn : NoDupNat (l.map (·.pid))) (h : y ∈ l) : (y ∈ updateTask pid0 f0 l ∧ y.pid ≠ pid0) ∨ (f0 y ∈ updateTask pid0 f0 l ∧ y.pid = pid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateTask_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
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
grind_pattern updateTask_NoDupNat_yi_hh => updateTask pid0 f0 l, y ∈ l
theorem updateTask_NoDupNat_ye_hh (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (e x : YamaTask) (hf : ∀ y, (f0 y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (hm : e ∈ l) (hk : e.pid = pid0) (h : x ∈ updateTask pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateTask_pid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_YamaTask_pid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateTask_NoDupNat_ye_hh => x ∈ updateTask pid0 f0 l, e ∈ l
theorem updateTask_NoDupNat_yk (pid0 : Nat) (f0 : YamaTask → YamaTask) (l : List YamaTask) (hf : ∀ y, (f0 y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (x : YamaTask) (h : x ∈ updateTask pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateTask_pid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getTask_pk_hh (pid0 : Nat) (l : List YamaTask) (e : YamaTask) (h : getTask pid0 l = some e) : e ∈ l ∧ (e.pid == pid0) := by
  induction l generalizing e with
  | nil => simp [getTask] at h
  | cons a0 t ih => first | grind [getTask] | (simp only [getTask] at h; (repeat' split at h) <;> grind)
grind_pattern getTask_pk_hh => getTask pid0 l, some e
theorem getTask_pk (pid0 : Nat) (l : List YamaTask) (e : YamaTask) (h : getTask pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getTask] at h
  | cons a0 t ih => first | grind [getTask] | (simp only [getTask] at h; (repeat' split at h) <;> grind)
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
def cn (g : YamaTask → Nat) : List YamaTask → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : YamaTask → Nat) (l : List YamaTask) (x : YamaTask) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : YamaTask → YamaTask) (l : List YamaTask) (p : YamaTask) (h : getTask i l = some p) (n : NoDupNat (l.map (·.pid))) (hk : (f p).pid = p.pid) : (p ∈ l ∧ p.pid = i) ∧ (updateTask i f l).map (·.pid) = l.map (·.pid) ∧ (∀ x ∈ updateTask i f l, x = f p ∨ (x ∈ l ∧ x.pid ≠ i)) ∧ (∀ g : YamaTask → Nat, cn g (updateTask i f l) + g p = cn g l + g (f p)) ∧ getTask i (updateTask i f l) = some (f p) ∧ f p ∈ updateTask i f l ∧ ∀ y ∈ l, y.pid ≠ i → y ∈ updateTask i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getTask] at h; simp only [updateTask]; split at h
    · rename_i z; cases h; have z' : p.pid = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getTask]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.pid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getTask]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List YamaTask) (h : getTask i l = none) : ∀ r ∈ l, r.pid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getTask] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List YamaTask) (h : getTask i l = none) : i ∉ l.map (·.pid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List YamaTask) (h : NoDupNat (l.map (·.pid))) (d : YamaTask) (m : d ∈ l) : getTask d.pid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getTask]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem un (l : List YamaTask) (h : NoDupNat (l.map (·.pid))) (a b : YamaTask) (ha : a ∈ l) (hb : b ∈ l) (e : a.pid = b.pid) : a = b := by
  have p := mf l h a ha; rw [e, mf l h b hb] at p; cases p; rfl
def AL (l : List YamaTask) (k : Nat) : Prop := ∃ t ∈ l, t.pid = k ∧ t.alive = true
theorem up (s : YamaState) (h : ValidYama s) (i : Nat) (p : YamaTask) (e : getTask i s.tasks = some p) (f : YamaTask → YamaTask) (hk : (f p).pid = p.pid) (hp : (f p).parentPid = p.parentPid) (hr : i = 1 → (f p).alive = p.alive) (x : List PtracerExc) (hx : ∀ e ∈ x, AL (updateTask i f s.tasks) e.traceePid ∧ AL (updateTask i f s.tasks) e.tracerPid) (a b c : Nat) : ValidYama ⟨s.scope, updateTask i f s.tasks, x, a, b, c⟩ := by
  obtain ⟨h1, h2, ⟨r, r1, r2, r3, r4⟩, h4, h5⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h2 hk
  refine ⟨h1, by (try dsimp only); rw [a2]; exact h2, ?_, fun y m => ?_, hx⟩
  · by_cases z : i = 1
    · have : p = r := un _ h2 p r a1 r1 (a0.trans (z.trans r2.symm)); exact ⟨_, a6, hk.trans (a0.trans z), by rw [hp, this]; exact r3, by rw [hr z, this]; exact r4⟩
    · exact ⟨r, a7 r r1 (by rw [r2]; exact Ne.symm z), r2, r3, r4⟩
  · have E : ∀ k, (∃ p ∈ s.tasks, p.pid = k) → ∃ p ∈ updateTask i f s.tasks, p.pid = k := fun k q => by
      have := List.mem_map.2 q; rw [← a2] at this; exact List.mem_map.1 this
    have G : ∀ y ∈ s.tasks, (y.pid = 1 → y.parentPid = none) ∧ (y.pid ≠ 1 → ∃ k p, y.parentPid = some k ∧ k < y.pid ∧ p ∈ updateTask i f s.tasks ∧ p.pid = k) := fun y m => ⟨(h4 y m).1, fun n => by
      obtain ⟨k, q, q1, q2, q3, q4⟩ := (h4 y m).2 n; obtain ⟨u, u1, u2⟩ := E k ⟨q, q3, q4⟩; exact ⟨k, u, q1, q2, u1, u2⟩⟩
    rcases a3 y m with q | q
    · rw [q, hk, hp]; exact G p a1
    · exact G y q.1
theorem kp (s : YamaState) (h2 : NoDupNat (s.tasks.map (·.pid))) (i : Nat) (p : YamaTask) (e : getTask i s.tasks = some p) (f : YamaTask → YamaTask) (hk : (f p).pid = p.pid) (k : Nat) (g : k = i → (f p).alive = p.alive) (q : AL s.tasks k) : AL (updateTask i f s.tasks) k := by
  obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h2 hk; obtain ⟨t, t1, t2, t3⟩ := q; by_cases z : t.pid = i
  · rw [un _ h2 t p t1 a1 (z.trans a0.symm)] at t2 t3; exact ⟨_, a6, hk.trans t2, by rw [g (t2.symm.trans a0)]; exact t3⟩
  · exact ⟨t, a7 t t1 z, t2, t3⟩
theorem step_ok (s : YamaState) (o : YamaOp) (h : ValidYama s) : ValidYama (stepYama s o) := by
  have ⟨h1, h2, ⟨r, r1, r2⟩, h4, h5⟩ := h
  have M : ∀ a m, getTask a s.tasks = some m → m ∈ s.tasks ∧ m.pid = a := fun a m e => (ku a id _ m e h2 rfl).1
  cases o with
  | forkTask i j u c =>
    simp only [stepYama]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z; split
      · rename_i p e; split
        · exact h
        · refine ⟨h1, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 (gk _ _ (oi _ (Bool.eq_false_iff.2 z.2))), ⟨r, List.mem_append_left _ r1, r2⟩, fun x m => ?_, fun x m => ?_⟩
          · rcases List.mem_append.1 m with m | m
            · refine ⟨(h4 x m).1, fun n => ?_⟩; obtain ⟨k, q, q1, q2, q3, q4⟩ := (h4 x m).2 n; exact ⟨k, q, q1, q2, List.mem_append_left _ q3, q4⟩
            · rw [List.mem_singleton.1 m]; exact ⟨fun k => by have k : i = 1 := k; omega, fun _ => ⟨j, p, rfl, by (try dsimp only); omega, List.mem_append_left _ (M _ _ e).1, (M _ _ e).2⟩⟩
          · obtain ⟨⟨t, t1, t2⟩, ⟨u, u1, u2⟩⟩ := h5 x m; exact ⟨⟨t, List.mem_append_left _ t1, t2⟩, ⟨u, List.mem_append_left _ u1, u2⟩⟩
      · exact h
  | setPtracer i j a =>
    simp only [stepYama]; split
    · rename_i p e; split
      · exact h
      · rename_i z; have z : p.alive = true := by simpa using z
        have K := fun k q => kp s h2 i p e (fun x => { x with ptracerAny := a }) rfl k (fun _ => rfl) q
        have O : ∀ e ∈ s.exceptions.filter (fun e => e.traceePid != i), AL (updateTask i (fun x => { x with ptracerAny := a }) s.tasks) e.traceePid ∧ AL (updateTask i (fun x => { x with ptracerAny := a }) s.tasks) e.tracerPid := fun x m => ⟨K _ (h5 x (List.mem_filter.1 m).1).1, K _ (h5 x (List.mem_filter.1 m).1).2⟩
        split
        · exact up s h i p e _ (by rfl) (by rfl) (fun _ => by rfl) _ O _ _ _
        · rename_i t; split
          · rename_i q g; split
            · exact h
            · rename_i y; have y : q.alive = true := by simpa using y
              refine up s h i p e _ (by rfl) (by rfl) (fun _ => by rfl) _ (fun x m => ?_) _ _ _; rcases List.mem_append.1 m with m | m
              · exact O x m
              · rw [List.mem_singleton.1 m]; exact ⟨K _ ⟨p, (M _ _ e).1, (M _ _ e).2, z⟩, K _ ⟨q, (M _ _ g).1, (M _ _ g).2, y⟩⟩
          · exact h
    · exact h
  | exitTask i =>
    simp only [stepYama]; split
    · exact h
    · rename_i n; have n : i ≠ 1 := by simpa using n
      split
      · rename_i p e; split
        · exact h
        · refine up s h i p e _ (by rfl) (by rfl) (fun q => absurd q n) _ (fun x m => ?_) _ _ _
          obtain ⟨m, q⟩ := List.mem_filter.1 m; simp only [Bool.and_eq_true, bne_iff_ne] at q
          exact ⟨kp s h2 i p e _ (by rfl) _ (fun k => absurd k q.1) (h5 x m).1, kp s h2 i p e _ (by rfl) _ (fun k => absurd k q.2) (h5 x m).2⟩
      · exact h
  | setScope c =>
    simp only [stepYama]; split
    · exact h
    · rename_i z; exact ⟨Nat.le_of_not_lt z, h2, ⟨r, r1, r2⟩, h4, h5⟩
  | checkPtrace i j =>
    simp only [stepYama]; split
    · split
      · exact h
      · split <;> exact h
    · exact h
theorem ini : ValidYama initYama := by
  refine ⟨by decide, ⟨by simp, trivial⟩, ⟨_, List.mem_singleton.2 rfl, rfl, rfl, rfl⟩, fun x m => ?_, fun x m => (by cases m)⟩
  rw [List.mem_singleton.1 m]; exact ⟨fun _ => rfl, fun n => absurd rfl n⟩
theorem cA (s : YamaState) (a b : Nat) (t u : YamaTask) (h : a ≤ b) (g : b ≤ 3) (k : yamaAllows s b t u = true) : yamaAllows s a t u = true := by
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with q | q | q | q <;> rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with r | r | r | r <;> subst q <;> subst r <;> first
    | omega
    | exact k
    | (cases k; done)
    | (simp only [yamaAllows, Bool.and_eq_true, Bool.or_eq_true] at k ⊢; first | exact k.1 | exact Or.inr k | exact ⟨Or.inr k, Or.inl (Or.inl (Or.inl k))⟩)
theorem cB (s : YamaState) (t u : YamaTask) (h : ValidYama s) (a : s.scope = 1) (b : t ∈ s.tasks) (c : u ∈ s.tasks) (d : t.alive = true) (e : u.alive = true) (f : t.capSysPtrace = false) (g : u.ptracerAny = false) (i : isAncestor s.tasks t.pid u.pid = false) (j : hasException s.exceptions u.pid t.pid = false) : (stepYama s (.checkPtrace t.pid u.pid)).allowCount = s.allowCount ∧ (stepYama s (.checkPtrace t.pid u.pid)).denyCount = s.denyCount + 1 := by
  have k : yamaAllows s s.scope t u = false := by rw [a]; simp only [yamaAllows, f, g, i, j, Bool.or_false, Bool.and_false]
  simp only [stepYama, mf _ h.2.1 t b, mf _ h.2.1 u c, d, e, k]; exact ⟨rfl, rfl⟩
theorem cC (s : YamaState) (i : Nat) (h : ValidYama s) (n : i ≠ 1) (x : PtracerExc) (m : x ∈ (stepYama s (.exitTask i)).exceptions) : x.traceePid ≠ i ∧ x.tracerPid ≠ i := by
  have ⟨h1, h2, h3, h4, h5⟩ := h
  have D : (∀ t ∈ s.tasks, t.pid = i → t.alive = false) → x ∈ s.exceptions → x.traceePid ≠ i ∧ x.tracerPid ≠ i := fun g m => by
    obtain ⟨⟨t, t1, t2, t3⟩, ⟨u, u1, u2, u3⟩⟩ := h5 x m; exact ⟨fun q => (by have := g t t1 (t2.trans q); rw [t3] at this; cases this), fun q => (by have := g u u1 (u2.trans q); rw [u3] at this; cases this)⟩
  simp only [stepYama] at m; rw [if_neg (by simpa using n)] at m; split at m
  · rename_i p e; have w := (ku i id _ p e h2 rfl).1; split at m
    · rename_i z; exact D (fun t a b => by rw [un _ h2 t p a w.1 (b.trans w.2.symm)]; simpa using z) m
    · have q := (List.mem_filter.1 m).2; simp only [Bool.and_eq_true, bne_iff_ne] at q; exact q
  · rename_i e; exact D (fun t a b => absurd b (gn _ _ e t a)) m
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint ku
--nohint gn
--nohint gk
--nohint mf
--nohint un
--nohint AL
--nohint up
--nohint kp
--nohint ini
--nohint cA
--nohint cB
--nohint cC



theorem run_ok (ops : List YamaOp) : ∀ s, ValidYama s → ValidYama (runYama s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidYama (initYama ) := by
  first | (simp [ValidYama, initYama, NoDupNat, getTask, updateTask, isAncestorAux, isAncestor, hasException, yamaAllows, getTask_mem, getTask_none, getTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, updateTask_yw, updateTask_getTask_fs, updateTask_getTask_fo, updateTask_NoDupNat_yk, getTask_pk]; done) | grind [ValidYama, initYama, NoDupNat, getTask, updateTask, isAncestorAux, isAncestor, hasException, yamaAllows, getTask_mem, getTask_none, getTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, updateTask_yw, updateTask_getTask_fs, updateTask_getTask_fo, updateTask_NoDupNat_yk, getTask_pk] | (simp [ValidYama, initYama, NoDupNat, getTask, updateTask, isAncestorAux, isAncestor, hasException, yamaAllows, getTask_mem, getTask_none, getTask_isNone, updateTask_mem, updateTask_same, updateTask_other, updateTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, updateTask_yw, updateTask_getTask_fs, updateTask_getTask_fo, updateTask_NoDupNat_yk, getTask_pk]; omega)
theorem reach_ok  (ops : List YamaOp) : ValidYama (runYama (initYama ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runYama (initYama ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · rename_i h g k; exact cA _ _ _ _ _ h g k
  · rfl
  · rename_i a b c d e f g h i j; exact (cB _ _ _ a b c d e f g h i j).1
  · rename_i a b c d e f g h i j; exact (cB _ _ _ a b c d e f g h i j).2
  · rename_i h n _ x m q; exact (cC _ _ h n _ m).1 q
  · rename_i h n _ x m q; exact (cC _ _ h n _ m).2 q
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
