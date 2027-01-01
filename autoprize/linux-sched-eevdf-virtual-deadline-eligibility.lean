/-
  AutoPrize (autoprize.org), problem linux-sched-eevdf-virtual-deadline-eligibility
  Accepted 2026-12-31, proof id 60224, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateEntity_len_le (pid vr vd : Nat) (l : List SchedEntity) : (updateEntity pid vr vd l).length ≤ l.length := by
  induction l <;> first | grind [updateEntity] | grind (splits := 20) [updateEntity, Option.isSome]
theorem updateEntity_len_eq (pid vr vd : Nat) (l : List SchedEntity) : (updateEntity pid vr vd l).length = l.length := by
  induction l <;> first | grind [updateEntity] | grind (splits := 20) [updateEntity, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem removeEntity_pm (k : Nat) (l : List SchedEntity) (x : SchedEntity) (h : x ∈ (removeEntity k l).1) : x ∈ l := by
  induction l <;> first | grind [removeEntity] | grind (splits := 20) [removeEntity, Option.isSome]
theorem removeEntity_pl (k : Nat) (l : List SchedEntity) (h : (removeEntity k l).2 = true) : (removeEntity k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeEntity] | grind (splits := 20) [removeEntity, Option.isSome]
theorem removeEntity_pf (k : Nat) (l : List SchedEntity) (h : (removeEntity k l).2 = false) : (removeEntity k l).1 = l := by
  induction l <;> first | grind [removeEntity] | grind (splits := 20) [removeEntity, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_pid_ap_id (a : SchedEntity) (l : List SchedEntity) (h : NoDupNat (l.map (·.pid))) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateEntity_pid_s_hh (pid vr vd : Nat) (l : List SchedEntity) : ((updateEntity pid vr vd l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [updateEntity]
  | cons a0 t ih =>
    simp only [updateEntity, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_pid_updateEntity_id (pid vr vd : Nat) (l : List SchedEntity) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((updateEntity pid vr vd l).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateEntity_pid_s_hh pid vr vd l)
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
theorem NoDupNat_SchedEntity_pid_uq_hh (l : List SchedEntity) (hn : NoDupNat (l.map (·.pid))) (x y : SchedEntity) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SchedEntity_pid_ax_hh (l : List SchedEntity) (a : SchedEntity) (hn : NoDupNat (l.map (·.pid))) (h : ∀ y ∈ l, y.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeEntity_xs_hh (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeEntity pid0 l).1 = a ++ b ∧ (x.pid == pid0) := by
  induction l with
  | nil => simp [removeEntity] at h
  | cons a0 t ih =>
    simp only [removeEntity] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem removeEntity_xl (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) : (removeEntity pid0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeEntity_xu (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) (y : SchedEntity) (hy : y ∈ (removeEntity pid0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeEntity_xv (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) (y : SchedEntity) (hy : y ∈ l) (hc : ¬ (y.pid == pid0)) : y ∈ (removeEntity pid0 l).1 := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem removeEntity_pid_xn_hh (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) (hn : (l.map (·.pid)).Nodup) : ((removeEntity pid0 l).1.map (·.pid)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeEntity_pid_xp (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = true) (hn : NoDupNat (l.map (·.pid))) : NoDupNat ((removeEntity pid0 l).1.map (·.pid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeEntity_pid_xn_hh (h := h) (hn := hn)
theorem removeEntity_xz (pid0 : Nat) (l : List SchedEntity) (h : (removeEntity pid0 l).2 = false) : (removeEntity pid0 l).1 = l := by
  induction l with
  | nil => simp [removeEntity]
  | cons a0 t ih => simp only [removeEntity] at h ⊢; split <;> simp_all
theorem updateEntity_yw (pid0 vr0 vd0 : Nat) (l : List SchedEntity) (x : SchedEntity) (h : x ∈ updateEntity pid0 vr0 vd0 l) : x ∈ l ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = (fun w1 : SchedEntity => { w1 with vruntime := vr0, vdeadline := vd0 }) y := by
  induction l with
  | nil => simp [updateEntity] at h
  | cons a0 t ih => simp only [updateEntity] at h; grind
theorem updateEntity_yz_hh (pid0 vr0 vd0 : Nat) (l : List SchedEntity) (h : ∀ y ∈ l, y.pid ≠ pid0) : updateEntity pid0 vr0 vd0 l = l := by
  induction l with
  | nil => simp [updateEntity]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateEntity, *]
theorem updateEntity_pid_yk_hh (pid0 vr0 vd0 : Nat) (l : List SchedEntity) (hf : ∀ y, ((fun w1 : SchedEntity => { w1 with vruntime := vr0, vdeadline := vd0 }) y).pid = y.pid) (hn : (l.map (·.pid)).Nodup) (x : SchedEntity) (h : x ∈ updateEntity pid0 vr0 vd0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = (fun w1 : SchedEntity => { w1 with vruntime := vr0, vdeadline := vd0 }) y := by
  induction l with
  | nil => simp [updateEntity] at h
  | cons a0 t ih => have hz := updateEntity_yz_hh pid0 vr0 vd0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateEntity] at h; grind
theorem updateEntity_NoDupNat_yi_hh (pid0 vr0 vd0 : Nat) (l : List SchedEntity) (y : SchedEntity) (hn : NoDupNat (l.map (·.pid))) (h : y ∈ l) : (y ∈ updateEntity pid0 vr0 vd0 l ∧ y.pid ≠ pid0) ∨ ((fun w1 : SchedEntity => { w1 with vruntime := vr0, vdeadline := vd0 }) y ∈ updateEntity pid0 vr0 vd0 l ∧ y.pid = pid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateEntity_yz_hh pid0 vr0 vd0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pid = pid0
      · exact Or.inr ⟨by simp [updateEntity, c], c⟩
      · exact Or.inl ⟨by simp [updateEntity, c], c⟩
    · by_cases c : a0.pid = pid0
      · have e : y.pid ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateEntity, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateEntity, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateEntity, c, q.1], q.2⟩
grind_pattern updateEntity_NoDupNat_yi_hh => updateEntity pid0 vr0 vd0 l, y ∈ l
theorem updateEntity_NoDupNat_ye_hh (pid0 vr0 vd0 : Nat) (l : List SchedEntity) (e x : SchedEntity) (hf : ∀ y, ((fun w1 : SchedEntity => { w1 with vruntime := vr0, vdeadline := vd0 }) y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (hm : e ∈ l) (hk : e.pid = pid0) (h : x ∈ updateEntity pid0 vr0 vd0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ x = (fun w1 : SchedEntity => { w1 with vruntime := vr0, vdeadline := vd0 }) e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateEntity_pid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_SchedEntity_pid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateEntity_NoDupNat_ye_hh => x ∈ updateEntity pid0 vr0 vd0 l, e ∈ l
theorem updateEntity_NoDupNat_yk (pid0 vr0 vd0 : Nat) (l : List SchedEntity) (hf : ∀ y, ((fun w1 : SchedEntity => { w1 with vruntime := vr0, vdeadline := vd0 }) y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (x : SchedEntity) (h : x ∈ updateEntity pid0 vr0 vd0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = (fun w1 : SchedEntity => { w1 with vruntime := vr0, vdeadline := vd0 }) y := by
  rw [NoDupNat_n_hh] at hn; exact updateEntity_pid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem pickEevdfAux_pk (vclock0 : Nat)  (l : List SchedEntity) : ∀ (best0 : Option SchedEntity) (e : SchedEntity) (h : pickEevdfAux vclock0 best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [pickEevdfAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [pickEevdfAux] | (cases o <;> simp only [pickEevdfAux] at h <;> grind)
theorem pickEevdf_pk (vclock0 : Nat) (es0 : List SchedEntity) (e : SchedEntity) (h : pickEevdf vclock0 es0 = some e) : e ∈ es0 := by
  grind [pickEevdf, pickEevdfAux_pk, List.mem_filter]
--auto
theorem uv (k v d : Nat) (l : List SchedEntity) : ∀ e ∈ updateEntity k v d l, e ∈ l ∨ ∃ x ∈ l, x.pid = k ∧ e.weight = x.weight ∧ e.slice = x.slice ∧ e.vruntime = v ∧ e.vdeadline = d := by
  induction l with
  | nil => intro e h; cases h
  | cons a t ih =>
    intro e h; simp only [updateEntity] at h; split at h
    · rename_i c; rcases List.mem_cons.1 h with g | g
      · exact Or.inr ⟨a, by simp, by simpa using c, by rw [g], by rw [g], by rw [g], by rw [g]⟩
      · exact Or.inl (List.mem_cons_of_mem _ g)
    · rcases List.mem_cons.1 h with g | g
      · exact Or.inl (by simp [g])
      · rcases ih e g with z | ⟨x, x1, x2⟩
        · exact Or.inl (List.mem_cons_of_mem _ z)
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ x1, x2⟩
theorem rs (k : Nat) (l : List SchedEntity) : (removeEntity k l).1.Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeEntity]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons_cons _
theorem mf (f : Nat) (l : List SchedEntity) : minVruntimeOf f l ≤ f ∧ ∀ e ∈ l, minVruntimeOf f l ≤ e.vruntime := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, fun e h => (by cases h)⟩
  | cons a t ih => simp only [minVruntimeOf]; exact ⟨Nat.le_trans (Nat.min_le_right _ _) ih.1, List.forall_mem_cons.2 ⟨Nat.min_le_left _ _, fun e h => Nat.le_trans (Nat.min_le_right _ _) (ih.2 e h)⟩⟩
theorem ps (v : Nat) (l : List SchedEntity) : ∀ b : SchedEntity, b.vruntime ≤ v → ∃ e, pickEevdfAux v (some b) l = some e ∧ (e = b ∨ e ∈ l) ∧ e.vruntime ≤ v ∧ e.vdeadline ≤ b.vdeadline ∧ ∀ x ∈ l, x.vruntime ≤ v → e.vdeadline ≤ x.vdeadline := by
  induction l with
  | nil => intro b h; exact ⟨b, rfl, Or.inl rfl, h, Nat.le_refl _, fun x h => (by cases h)⟩
  | cons a t ih =>
    intro b h; simp only [pickEevdfAux]; by_cases c : a.vruntime ≤ v
    · rw [if_pos (by simpa using c)]; by_cases d : a.vdeadline < b.vdeadline
      · rw [if_pos (by simpa using d)]; obtain ⟨e, e1, e2, e3, e4, e5⟩ := ih a c
        refine ⟨e, e1, Or.inr ?_, e3, by omega, List.forall_mem_cons.2 ⟨fun _ => e4, e5⟩⟩; rcases e2 with g | g
        · rw [g]; simp
        · exact List.mem_cons_of_mem _ g
      · rw [if_neg (by simpa using d)]; obtain ⟨e, e1, e2, e3, e4, e5⟩ := ih b h
        exact ⟨e, e1, e2.imp id (List.mem_cons_of_mem _), e3, e4, List.forall_mem_cons.2 ⟨fun _ => by omega, e5⟩⟩
    · rw [if_neg (by simpa using c)]; obtain ⟨e, e1, e2, e3, e4, e5⟩ := ih b h
      exact ⟨e, e1, e2.imp id (List.mem_cons_of_mem _), e3, e4, List.forall_mem_cons.2 ⟨fun q => absurd q c, e5⟩⟩
theorem pn (v : Nat) (l : List SchedEntity) : (pickEevdfAux v none l = none ∧ ∀ x ∈ l, ¬ x.vruntime ≤ v) ∨ ∃ e, pickEevdfAux v none l = some e ∧ e ∈ l ∧ e.vruntime ≤ v ∧ ∀ x ∈ l, x.vruntime ≤ v → e.vdeadline ≤ x.vdeadline := by
  induction l with
  | nil => exact Or.inl ⟨rfl, fun x h => (by cases h)⟩
  | cons a t ih =>
    simp only [pickEevdfAux]; by_cases c : a.vruntime ≤ v
    · rw [if_pos (by simpa using c)]; obtain ⟨e, e1, e2, e3, e4, e5⟩ := ps v t a c
      refine Or.inr ⟨e, e1, ?_, e3, List.forall_mem_cons.2 ⟨fun _ => e4, e5⟩⟩; rcases e2 with g | g
      · rw [g]; simp
      · exact List.mem_cons_of_mem _ g
    · rw [if_neg (by simpa using c)]; rcases ih with g | ⟨e, e1, e2, e3, e4⟩
      · exact Or.inl ⟨g.1, List.forall_mem_cons.2 ⟨c, g.2⟩⟩
      · exact Or.inr ⟨e, e1, List.mem_cons_of_mem _ e2, e3, List.forall_mem_cons.2 ⟨fun q => absurd q c, e4⟩⟩
theorem pk (v : Nat) (l : List SchedEntity) (e : SchedEntity) (h : pickEevdf v l = some e) : e ∈ l ∧ e.vruntime ≤ v ∧ ∀ x ∈ l, x.vruntime ≤ v → e.vdeadline ≤ x.vdeadline := by
  unfold pickEevdf at h; rcases pn v l with g | ⟨y, y1, y2⟩
  · rw [g.1] at h; cases h
  · rw [y1] at h; cases h; exact y2
--nohint uv
--nohint rs
--nohint mf
--nohint ps
--nohint pn
--nohint pk

set_option maxHeartbeats 0 in
theorem step_ok (s : EevdfState) (op : EevdfOp) (h : ValidEevdf s) : ValidEevdf (stepEevdf s op) := by
  simp only [ValidEevdf] at h
  cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEevdf]); (repeat' apply And.intro)))
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id]
  · omega
  · grind []
  · grind []
  · grind [NoDupNat, removeEntity, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz]
  · exact Nat.max_le.2 ⟨h.2.1, (mf _ _).1⟩
  · intro e he; have q := h.2.2.1 e ((rs _ _).subset he); exact ⟨q.1, q.2.1, Nat.max_le.2 ⟨q.2.2.1, (mf _ _).2 e he⟩, q.2.2.2⟩
  · grind [removeEntity, removeEntity_pm, removeEntity_pl, removeEntity_pf, removeEntity_xl, removeEntity_xu, removeEntity_xv, removeEntity_xz]
  · grind [NoDupNat, pickEevdfAux, pickEevdf, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, pickEevdfAux_pk, pickEevdf_pk]
  · exact Nat.max_le.2 ⟨Nat.le_trans h.2.1 (Nat.le_add_right _ _), (mf _ _).1⟩
  · intro e he; have q := h.2.2.1 e he; exact ⟨q.1, q.2.1, Nat.max_le.2 ⟨q.2.2.1, (mf _ _).2 e he⟩, q.2.2.2⟩
  · omega
  · grind [NoDupNat, updateEntity, pickEevdfAux, pickEevdf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]
  · exact Nat.max_le.2 ⟨Nat.le_trans h.2.1 (Nat.le_add_right _ _), (mf _ _).1⟩
  · rename_i cd _ b e0 d; have p := pk _ _ _ e0; have pq := h.2.2.1 _ p.1; intro e he; have m := (mf (s.vclock + cd) _).2 e he; rcases uv _ _ _ _ e he with g | ⟨x, x1, _, x3, x4, x5, x6⟩
    · have q := h.2.2.1 e g; exact ⟨q.1, q.2.1, Nat.max_le.2 ⟨q.2.2.1, m⟩, q.2.2.2⟩
    · have q := h.2.2.1 x x1; refine ⟨x3 ▸ q.1, x4 ▸ q.2.1, Nat.max_le.2 ⟨?_, m⟩, ?_⟩ <;> rw [x5]
      · omega
      · rw [x6]; omega
  · grind [updateEntity, pickEevdfAux, pickEevdf, updateEntity_len_le, updateEntity_len_eq, updateEntity_yw, pickEevdfAux_pk, pickEevdf_pk]
  · grind [NoDupNat, updateEntity, pickEevdfAux, pickEevdf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]
  · exact Nat.max_le.2 ⟨Nat.le_trans h.2.1 (Nat.le_add_right _ _), (mf _ _).1⟩
  · rename_i cd _ b e0 d; have p := pk _ _ _ e0; have pq := h.2.2.1 _ p.1; simp only [decide_eq_true_eq] at d; intro e he; have m := (mf (s.vclock + cd) _).2 e he; rcases uv _ _ _ _ e he with g | ⟨x, x1, _, x3, x4, x5, x6⟩
    · have q := h.2.2.1 e g; exact ⟨q.1, q.2.1, Nat.max_le.2 ⟨q.2.2.1, m⟩, q.2.2.2⟩
    · have q := h.2.2.1 x x1; refine ⟨x3 ▸ q.1, x4 ▸ q.2.1, Nat.max_le.2 ⟨?_, m⟩, ?_⟩ <;> rw [x5]
      · omega
      · rw [x6]; omega
  · grind [updateEntity, pickEevdfAux, pickEevdf, updateEntity_len_le, updateEntity_len_eq, updateEntity_yw, pickEevdfAux_pk, pickEevdf_pk]
theorem run_ok (ops : List EevdfOp) : ∀ s, ValidEevdf s → ValidEevdf (runEevdf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEevdf (initEevdf ) := by
  first | (simp [ValidEevdf, initEevdf, NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]; done) | grind [ValidEevdf, initEevdf, NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk] | (simp [ValidEevdf, initEevdf, NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]; omega)
theorem reach_ok  (ops : List EevdfOp) : ValidEevdf (runEevdf (initEevdf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEevdf (initEevdf ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEevdf, initEevdf, NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]; done) | grind [ValidEevdf, initEevdf, NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk] | (simp [ValidEevdf, initEevdf, NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]; omega))
  · grind [ValidEevdf, stepEevdf, NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]
  · exact (pk _ _ _ (by assumption)).2.1
  · exact (pk _ _ _ (by assumption)).2.2 _ (by assumption) (by assumption)
  · rename_i v l q; obtain ⟨x, x1, x2⟩ := q; rcases pn v l with g | ⟨y, y1, _⟩
    · exact absurd x2 (g.2 x x1)
    · unfold pickEevdf; rw [y1]; rfl
  · grind [ValidEevdf, stepEevdf, NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]
  · grind [ValidEevdf, stepEevdf, NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeEntity, updateEntity, pickEevdfAux, pickEevdf, minVruntimeOf, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeEntity_pm, removeEntity_pl, removeEntity_pf, NoDupNat_pid_ap_id, NoDupNat_pid_updateEntity_id, removeEntity_xl, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_pid_xp, removeEntity_xz, updateEntity_yw, updateEntity_NoDupNat_yk, pickEevdfAux_pk, pickEevdf_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
