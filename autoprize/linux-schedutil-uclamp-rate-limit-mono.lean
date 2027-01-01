/-
  AutoPrize (autoprize.org), problem linux-schedutil-uclamp-rate-limit-mono
  Accepted 2026-12-31, proof id 61221, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getTask_mem (k : Nat) (l : List UclampTask) (e : UclampTask) (h : getTask k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_none (k : Nat) (l : List UclampTask) (h : getTask k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_isNone (k : Nat) (l : List UclampTask) (h : (getTask k l).isSome = false) : getTask k l = none := by
  induction l <;> first | grind [getTask, Option.isSome] | grind (splits := 20) [getTask, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setTask_len_le (tid : Nat) (f : UclampTask → UclampTask) (l : List UclampTask) : (setTask tid f l).length ≤ l.length := by
  induction l <;> first | grind [setTask] | grind (splits := 20) [setTask, Option.isSome]
theorem setTask_len_eq (tid : Nat) (f : UclampTask → UclampTask) (l : List UclampTask) : (setTask tid f l).length = l.length := by
  induction l <;> first | grind [setTask] | grind (splits := 20) [setTask, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getTask_gs (tid : Nat) (l : List UclampTask) (x : UclampTask) (h : getTask tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_gn (tid : Nat) (l : List UclampTask) (h : getTask tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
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
theorem NoDupNat_tid_ap_id (a : UclampTask) (l : List UclampTask) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setTask_tid_s_hh (tid : Nat) (f : UclampTask → UclampTask) (l : List UclampTask) (hf_f : ∀ x, (f x).tid = x.tid) : ((setTask tid f l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [setTask]
  | cons a0 t ih =>
    simp only [setTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_setTask_id (tid : Nat) (f : UclampTask → UclampTask) (l : List UclampTask) (hf_f : ∀ x, (f x).tid = x.tid) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((setTask tid f l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setTask_tid_s_hh tid f l hf_f)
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
theorem NoDupNat_UclampTask_tid_uq_hh (l : List UclampTask) (hn : NoDupNat (l.map (·.tid))) (x y : UclampTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_UclampTask_tid_ax_hh (l : List UclampTask) (a : UclampTask) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setTask_yw (tid0 : Nat) (f0 : UclampTask → UclampTask) (l : List UclampTask) (x : UclampTask) (h : x ∈ setTask tid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setTask] at h
  | cons a0 t ih => simp only [setTask] at h; grind
theorem setTask_yz_hh (tid0 : Nat) (f0 : UclampTask → UclampTask) (l : List UclampTask) (h : ∀ y ∈ l, y.tid ≠ tid0) : setTask tid0 f0 l = l := by
  induction l with
  | nil => simp [setTask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setTask, *]
theorem setTask_tid_yk_hh (tid0 : Nat) (f0 : UclampTask → UclampTask) (l : List UclampTask) (hf : ∀ y, (f0 y).tid = y.tid) (hn : (l.map (·.tid)).Nodup) (x : UclampTask) (h : x ∈ setTask tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setTask] at h
  | cons a0 t ih => have hz := setTask_yz_hh tid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setTask] at h; grind
theorem setTask_getTask_fs (tid0 : Nat) (f0 : UclampTask → UclampTask) (l : List UclampTask) (hf : ∀ y, (f0 y).tid = y.tid) : getTask tid0 (setTask tid0 f0 l) = (getTask tid0 l).map f0 := by
  induction l with
  | nil => simp [setTask, getTask]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> simp [setTask, getTask, c, hf, ih]
theorem setTask_getTask_fo (tid0 : Nat) (f0 : UclampTask → UclampTask) (l : List UclampTask) (j : Nat) (hf : ∀ y, (f0 y).tid = y.tid) (hj : j ≠ tid0) : getTask j (setTask tid0 f0 l) = getTask j l := by
  induction l with
  | nil => simp [setTask, getTask]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> by_cases c2 : a0.tid = j <;> first | (simp [setTask, getTask, c, c2, hf, ih]; done) | (simp [setTask, getTask, c, c2, hf, ih] <;> simp_all; done) | grind [setTask, getTask]
theorem setTask_NoDupNat_yi_hh (tid0 : Nat) (f0 : UclampTask → UclampTask) (l : List UclampTask) (y : UclampTask) (hn : NoDupNat (l.map (·.tid))) (h : y ∈ l) : (y ∈ setTask tid0 f0 l ∧ y.tid ≠ tid0) ∨ (f0 y ∈ setTask tid0 f0 l ∧ y.tid = tid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setTask_yz_hh tid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.tid = tid0
      · exact Or.inr ⟨by simp [setTask, c], c⟩
      · exact Or.inl ⟨by simp [setTask, c], c⟩
    · by_cases c : a0.tid = tid0
      · have e : y.tid ≠ tid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setTask, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setTask, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setTask, c, q.1], q.2⟩
grind_pattern setTask_NoDupNat_yi_hh => setTask tid0 f0 l, y ∈ l
theorem setTask_NoDupNat_ye_hh (tid0 : Nat) (f0 : UclampTask → UclampTask) (l : List UclampTask) (e x : UclampTask) (hf : ∀ y, (f0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) (h : x ∈ setTask tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setTask_tid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_UclampTask_tid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setTask_NoDupNat_ye_hh => x ∈ setTask tid0 f0 l, e ∈ l
theorem setTask_NoDupNat_yk (tid0 : Nat) (f0 : UclampTask → UclampTask) (l : List UclampTask) (hf : ∀ y, (f0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (x : UclampTask) (h : x ∈ setTask tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setTask_tid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getTask_pk_hh (tid0 : Nat) (l : List UclampTask) (e : UclampTask) (h : getTask tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [getTask] at h
  | cons a0 t ih => first | grind [getTask] | (simp only [getTask] at h; (repeat' split at h) <;> grind)
grind_pattern getTask_pk_hh => getTask tid0 l, some e
theorem getTask_pk (tid0 : Nat) (l : List UclampTask) (e : UclampTask) (h : getTask tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getTask] at h
  | cons a0 t ih => first | grind [getTask] | (simp only [getTask] at h; (repeat' split at h) <;> grind)
theorem setTask_mp_hh (tid0 : Nat) (f0 : UclampTask → UclampTask) (l : List UclampTask) : setTask tid0 f0 l = l.map (fun y => (if y.tid == tid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setTask, List.map_cons, ih]
theorem setTask_mp_e_hh (tid0 : Nat) (f0 : UclampTask → UclampTask) (l : List UclampTask) (x : UclampTask) (h : x ∈ setTask tid0 f0 l) : ∃ y ∈ l, x = (if y.tid == tid0 then f0 y else y) := by
  rw [setTask_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setTask_mp_e_hh => x ∈ setTask tid0 f0 l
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
def cn (g : UclampTask → Nat) : List UclampTask → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : UclampTask → Nat) (l : List UclampTask) (x : UclampTask) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : UclampTask → UclampTask) (l : List UclampTask) (h : i ∉ l.map (·.tid)) : setTask i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setTask]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : UclampTask → UclampTask) (l : List UclampTask) (p : UclampTask) (h : getTask i l = some p) (n : NoDupNat (l.map (·.tid))) (hk : (f p).tid = p.tid) : (p ∈ l ∧ p.tid = i) ∧ (setTask i f l).map (·.tid) = l.map (·.tid) ∧ (∀ x ∈ setTask i f l, x = f p ∨ (x ∈ l ∧ x.tid ≠ i)) ∧ (∀ g : UclampTask → Nat, cn g (setTask i f l) + g p = cn g l + g (f p)) ∧ getTask i (setTask i f l) = some (f p) ∧ f p ∈ setTask i f l ∧ ∀ y ∈ l, y.tid ≠ i → y ∈ setTask i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getTask] at h; simp only [setTask]; split at h
    · rename_i z; cases h; have z' : p.tid = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getTask]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.tid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getTask]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List UclampTask) (h : getTask i l = none) : ∀ r ∈ l, r.tid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getTask] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List UclampTask) (h : getTask i l = none) : i ∉ l.map (·.tid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem f1 (l : List UclampTask) (a b : Nat) (g : a ≤ b) (h : ∀ t ∈ l, t.uclampMin ≤ t.uclampMax) : l.foldl (fun acc t => if t.runnable && t.uclampMin > acc then t.uclampMin else acc) a ≤ l.foldl (fun acc t => if t.runnable && t.uclampMax > acc then t.uclampMax else acc) b := by
  induction l generalizing a b with
  | nil => exact g
  | cons x t ih =>
    simp only [List.foldl_cons]; refine ih _ _ ?_ fun y m => h y (List.mem_cons_of_mem _ m); have := h x (by simp)
    cases x.runnable <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, decide_eq_true_eq]
    · exact g
    · split <;> split <;> omega
theorem f2 (l : List UclampTask) (a : Nat) (h : hasRunnable l = false) : l.foldl (fun acc t => if t.runnable && t.uclampMin > acc then t.uclampMin else acc) a = a := by
  induction l with
  | nil => rfl
  | cons x t ih => simp only [hasRunnable, List.any_cons, Bool.or_eq_false_iff] at h; simp only [List.foldl_cons, h.1, Bool.false_and, Bool.false_eq_true, if_false]; exact ih h.2
theorem um (c : Nat) (l : List UclampTask) (h : ∀ t ∈ l, t.uclampMin ≤ t.uclampMax) : rqUclampMin l ≤ rqUclampMax c l := by
  unfold rqUclampMin rqUclampMax; cases e : hasRunnable l
  · rw [f2 l 0 e]; exact Nat.zero_le _
  · exact f1 l 0 0 (Nat.le_refl _) h
theorem cl (v a b : Nat) (h : a ≤ b) : a ≤ clampNat v a b ∧ clampNat v a b ≤ b := by unfold clampNat; split <;> (try split) <;> omega
theorem cq (v w a b : Nat) (h : a ≤ b) (g : v ≤ w) : clampNat v a b ≤ clampNat w a b := by
  unfold clampNat; (repeat' split) <;> omega
theorem fin (s : SchedutilState) (h : ValidSchedutil s) (l : List UclampTask) (h4 : NoDupNat (l.map (·.tid))) (h9 : ∀ t ∈ l, t.util ≤ s.cfg.maxCapacity ∧ t.uclampMin ≤ t.uclampMax ∧ t.uclampMax ≤ s.cfg.maxCapacity) (b : Bool) (c d e : Nat) (n : Nat) (h5 : s.lastFreqUpdateNs ≤ n) (f : Nat) (h6 : s.cfg.minFreq ≤ f) (h7 : f ≤ s.cfg.maxFreq) : ValidSchedutil ⟨s.cfg, l, f, s.lastFreqUpdateNs, n, b, c, d, e⟩ :=
  ⟨h.1, h.2.1, h.2.2.1, h4, h5, h6, h7, um _ _ fun t m => (h9 t m).2.1, h9⟩
theorem step_ok (s : SchedutilState) (o : SchedutilOp) (h : ValidSchedutil s) : ValidSchedutil (stepSchedutil s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  cases o with
  | addTask i u a b =>
    simp only [stepSchedutil]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z; obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := z
      exact fin s h _ (by rw [List.map_append]; exact na _ _ h4 (gk _ _ (oi _ (Bool.eq_false_iff.2 z1)))) (fun x m => (List.mem_append.1 m).elim (h9 x) fun m => by rw [List.mem_singleton.1 m]; exact ⟨Nat.le_of_not_lt z2, Nat.le_of_not_lt z3, Nat.le_of_not_lt z4⟩) _ _ _ _ _ h5 _ h6 h7
  | setUclamp i a b =>
    simp only [stepSchedutil]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z; split
      · exact h
      · rename_i c e; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun t => { t with uclampMin := a, uclampMax := b }) _ c e h4 rfl
        exact fin s h _ (by rw [a2]; exact h4) (fun x m => (a3 x m).elim (fun q => by rw [q]; have w := h9 c a1; exact ⟨w.1, Nat.le_of_not_lt z.1, Nat.le_of_not_lt z.2⟩) fun q => h9 x q.1) _ _ _ _ _ h5 _ h6 h7
  | setUtil i u =>
    simp only [stepSchedutil]; split
    · exact h
    · rename_i z; split
      · exact h
      · rename_i c e; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun t => { t with util := u }) _ c e h4 rfl
        exact fin s h _ (by rw [a2]; exact h4) (fun x m => (a3 x m).elim (fun q => by rw [q]; have w := h9 c a1; exact ⟨Nat.le_of_not_lt z, w.2⟩) fun q => h9 x q.1) _ _ _ _ _ h5 _ h6 h7
  | setRunnable i r =>
    simp only [stepSchedutil]; split
    · exact h
    · rename_i c e; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun t => { t with runnable := r }) _ c e h4 rfl
      exact fin s h _ (by rw [a2]; exact h4) (fun x m => (a3 x m).elim (fun q => by rw [q]; have w := h9 c a1; exact w) fun q => h9 x q.1) _ _ _ _ _ h5 _ h6 h7
  | advanceTime d => exact ⟨h1, h2, h3, h4, Nat.le_trans h5 (Nat.le_add_right _ _), h6, h7, h8, h9⟩
  | forceNextUpdate => exact h
  | requestFreqUpdate =>
    simp only [stepSchedutil]; split
    · exact h
    · exact ⟨h1, h2, h3, h4, Nat.le_refl _, (cl _ _ _ h1).1, (cl _ _ _ h1).2, h8, h9⟩
theorem sm (s : SchedutilState) (o : SchedutilOp) (h : ValidSchedutil s) : s.nowNs ≤ (stepSchedutil s o).nowNs ∧ s.lastFreqUpdateNs ≤ (stepSchedutil s o).lastFreqUpdateNs := by
  have R : s.nowNs ≤ s.nowNs ∧ s.lastFreqUpdateNs ≤ s.lastFreqUpdateNs := ⟨Nat.le_refl _, Nat.le_refl _⟩
  cases o with
  | advanceTime d => exact ⟨Nat.le_add_right _ _, Nat.le_refl _⟩
  | forceNextUpdate => exact R
  | requestFreqUpdate => simp only [stepSchedutil]; split
                         · exact R
                         · exact ⟨Nat.le_refl _, h.2.2.2.2.1⟩
  | setRunnable i r => simp only [stepSchedutil]; split <;> exact R
  | _ => simp only [stepSchedutil]; split
         · exact R
         · first | exact R | (split <;> exact R)
theorem cA (l : List SchedutilOp) (s : SchedutilState) (h : ValidSchedutil s) : s.nowNs ≤ (runSchedutil s l).nowNs ∧ s.lastFreqUpdateNs ≤ (runSchedutil s l).lastFreqUpdateNs := by
  induction l generalizing s with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons o r ih => have a := sm s o h; have b := ih _ (step_ok s o h); exact ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2 b.2⟩
theorem cB (c : PolicyConfig) (u v : Nat) (h : c.minFreq ≤ c.maxFreq) (g : u ≤ v) : mapUtilToFreq c u ≤ mapUtilToFreq c v ∧ c.minFreq ≤ mapUtilToFreq c u ∧ mapUtilToFreq c v ≤ c.maxFreq :=
  ⟨cq _ _ _ _ h (Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ g)) _), (cl _ _ _ h).1, (cl _ _ _ h).2⟩
theorem cC (s : SchedutilState) (a : s.needFreqUpdate = false) (b : s.nowNs - s.lastFreqUpdateNs < s.cfg.rateLimitNs) : (stepSchedutil s .requestFreqUpdate).curFreq = s.curFreq ∧ (stepSchedutil s .requestFreqUpdate).lastFreqUpdateNs = s.lastFreqUpdateNs ∧ (stepSchedutil s .requestFreqUpdate).throttleCount = s.throttleCount + 1 := by
  simp only [stepSchedutil]; rw [if_pos (by rw [a]; simpa using b)]; exact ⟨rfl, rfl, rfl⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint gn
--nohint gk
--nohint f1
--nohint f2
--nohint um
--nohint cl
--nohint cq
--nohint fin
--nohint sm
--nohint cA
--nohint cB
--nohint cC



theorem run_ok (ops : List SchedutilOp) : ∀ s, ValidSchedutil s → ValidSchedutil (runSchedutil s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b c; exact run_ok _ _ ⟨a, b, c, trivial, Nat.le_refl _, Nat.le_refl _, a, Nat.zero_le _, fun x m => (by cases m)⟩
  · rename_i h; exact (cA _ _ h).1
  · rename_i h; exact (cA _ _ h).2
  · rename_i a b c; exact (cB _ _ _ a c).1
  · rename_i a b c; exact (cB _ _ _ a c).2.1
  · rename_i a b c; exact (cB _ _ _ a c).2.2
  · rename_i h a b; exact (cC _ a b).1
  · rename_i h a b; exact (cC _ a b).2.1
  · rename_i h a b; exact (cC _ a b).2.2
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
