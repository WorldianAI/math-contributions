/-
  AutoPrize (autoprize.org), problem linux-futex-pi-owner-boost-requeue-chain
  Accepted 2026-12-31, proof id 60114, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findTask_mem (k : Nat) (l : List PiTask) (e : PiTask) (h : findTask k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_none (k : Nat) (l : List PiTask) (h : findTask k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_isNone (k : Nat) (l : List PiTask) (h : (findTask k l).isSome = false) : findTask k l = none := by
  induction l <;> first | grind [findTask, Option.isSome] | grind (splits := 20) [findTask, Option.isSome, Option.isSome]
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNat_removeNat (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setEffPrio_len_le (tid p : Nat) (l : List PiTask) : (setEffPrio tid p l).length ≤ l.length := by
  induction l <;> first | grind [setEffPrio] | grind (splits := 20) [setEffPrio, Option.isSome]
theorem setEffPrio_len_eq (tid p : Nat) (l : List PiTask) : (setEffPrio tid p l).length = l.length := by
  induction l <;> first | grind [setEffPrio] | grind (splits := 20) [setEffPrio, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findTask_gs (tid : Nat) (l : List PiTask) (x : PiTask) (h : findTask tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_gn (tid : Nat) (l : List PiTask) (h : findTask tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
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
theorem NoDupNat_tid_ap_id (a : PiTask) (l : List PiTask) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setEffPrio_tid_s_hh (tid p : Nat) (l : List PiTask) : ((setEffPrio tid p l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [setEffPrio]
  | cons a0 t ih =>
    simp only [setEffPrio, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_setEffPrio_id (tid p : Nat) (l : List PiTask) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((setEffPrio tid p l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setEffPrio_tid_s_hh tid p l)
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
theorem NoDupNat_PiTask_tid_uq_hh (l : List PiTask) (hn : NoDupNat (l.map (·.tid))) (x y : PiTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PiTask_tid_ax_hh (l : List PiTask) (a : PiTask) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setEffPrio_yw (tid0 p0 : Nat) (l : List PiTask) (x : PiTask) (h : x ∈ setEffPrio tid0 p0 l) : x ∈ l ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = (fun w1 : PiTask => { w1 with effPrio := p0 }) y := by
  induction l with
  | nil => simp [setEffPrio] at h
  | cons a0 t ih => simp only [setEffPrio] at h; grind
theorem setEffPrio_yz_hh (tid0 p0 : Nat) (l : List PiTask) (h : ∀ y ∈ l, y.tid ≠ tid0) : setEffPrio tid0 p0 l = l := by
  induction l with
  | nil => simp [setEffPrio]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setEffPrio, *]
theorem setEffPrio_tid_yk_hh (tid0 p0 : Nat) (l : List PiTask) (hf : ∀ y, ((fun w1 : PiTask => { w1 with effPrio := p0 }) y).tid = y.tid) (hn : (l.map (·.tid)).Nodup) (x : PiTask) (h : x ∈ setEffPrio tid0 p0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = (fun w1 : PiTask => { w1 with effPrio := p0 }) y := by
  induction l with
  | nil => simp [setEffPrio] at h
  | cons a0 t ih => have hz := setEffPrio_yz_hh tid0 p0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setEffPrio] at h; grind
theorem setEffPrio_findTask_fs (tid0 p0 : Nat) (l : List PiTask) (hf : ∀ y, ((fun w1 : PiTask => { w1 with effPrio := p0 }) y).tid = y.tid) : findTask tid0 (setEffPrio tid0 p0 l) = (findTask tid0 l).map (fun w1 : PiTask => { w1 with effPrio := p0 }) := by
  induction l with
  | nil => simp [setEffPrio, findTask]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> simp [setEffPrio, findTask, c, hf, ih]
theorem setEffPrio_findTask_fo (tid0 p0 : Nat) (l : List PiTask) (j : Nat) (hf : ∀ y, ((fun w1 : PiTask => { w1 with effPrio := p0 }) y).tid = y.tid) (hj : j ≠ tid0) : findTask j (setEffPrio tid0 p0 l) = findTask j l := by
  induction l with
  | nil => simp [setEffPrio, findTask]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> by_cases c2 : a0.tid = j <;> first | (simp [setEffPrio, findTask, c, c2, hf, ih]; done) | (simp [setEffPrio, findTask, c, c2, hf, ih] <;> simp_all; done) | grind [setEffPrio, findTask]
theorem setEffPrio_NoDupNat_yi_hh (tid0 p0 : Nat) (l : List PiTask) (y : PiTask) (hn : NoDupNat (l.map (·.tid))) (h : y ∈ l) : (y ∈ setEffPrio tid0 p0 l ∧ y.tid ≠ tid0) ∨ ((fun w1 : PiTask => { w1 with effPrio := p0 }) y ∈ setEffPrio tid0 p0 l ∧ y.tid = tid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setEffPrio_yz_hh tid0 p0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.tid = tid0
      · exact Or.inr ⟨by simp [setEffPrio, c], c⟩
      · exact Or.inl ⟨by simp [setEffPrio, c], c⟩
    · by_cases c : a0.tid = tid0
      · have e : y.tid ≠ tid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setEffPrio, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setEffPrio, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setEffPrio, c, q.1], q.2⟩
grind_pattern setEffPrio_NoDupNat_yi_hh => setEffPrio tid0 p0 l, y ∈ l
theorem setEffPrio_NoDupNat_ye_hh (tid0 p0 : Nat) (l : List PiTask) (e x : PiTask) (hf : ∀ y, ((fun w1 : PiTask => { w1 with effPrio := p0 }) y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) (h : x ∈ setEffPrio tid0 p0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ x = (fun w1 : PiTask => { w1 with effPrio := p0 }) e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setEffPrio_tid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_PiTask_tid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setEffPrio_NoDupNat_ye_hh => x ∈ setEffPrio tid0 p0 l, e ∈ l
theorem setEffPrio_NoDupNat_yk (tid0 p0 : Nat) (l : List PiTask) (hf : ∀ y, ((fun w1 : PiTask => { w1 with effPrio := p0 }) y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (x : PiTask) (h : x ∈ setEffPrio tid0 p0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = (fun w1 : PiTask => { w1 with effPrio := p0 }) y := by
  rw [NoDupNat_n_hh] at hn; exact setEffPrio_tid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findTask_pk_hh (tid0 : Nat) (l : List PiTask) (e : PiTask) (h : findTask tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [findTask] at h
  | cons a0 t ih => first | grind [findTask] | (simp only [findTask] at h; (repeat' split at h) <;> grind)
grind_pattern findTask_pk_hh => findTask tid0 l, some e
theorem findTask_pk (tid0 : Nat) (l : List PiTask) (e : PiTask) (h : findTask tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findTask] at h
  | cons a0 t ih => first | grind [findTask] | (simp only [findTask] at h; (repeat' split at h) <;> grind)
theorem pickTopWaiterAux_pk (ts0 : List PiTask)  (l : List Nat) : ∀ (best0 : Option Nat) (e : Nat) (h : pickTopWaiterAux ts0 best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [pickTopWaiterAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [pickTopWaiterAux] | (cases o <;> simp only [pickTopWaiterAux] at h <;> grind)
theorem pickTopWaiter_pk (ts0 : List PiTask) (ws0 : List Nat) (e : Nat) (h : pickTopWaiter ts0 ws0 = some e) : e ∈ ws0 := by
  grind [pickTopWaiter, findTask_pk, pickTopWaiterAux_pk, List.mem_filter]
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem fi (k : Nat) (l : List PiTask) : (findTask k l).isSome = true ↔ k ∈ l.map (fun t => t.tid) := by
  induction l with
  | nil => simp [findTask]
  | cons a t ih => simp only [findTask, List.map_cons, List.mem_cons]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; rw [ih]; simp [Ne.symm c]
theorem ff (l : List PiTask) (n : (l.map (fun t => t.tid)).Nodup) (x : PiTask) (h : x ∈ l) : normalPrioOf l x.tid = x.normalPrio := by
  have : findTask x.tid l = some x := by
    induction l with
    | nil => simp at h
    | cons a t ih => simp only [List.map_cons, List.nodup_cons] at n; simp only [findTask]; rcases List.mem_cons.1 h with g | g
                     · subst g; simp
                     · rw [if_neg]
                       · exact ih n.2 g
                       · simp; intro c; exact n.1 (by rw [c]; exact List.mem_map_of_mem (f := fun t => t.tid) g)
  simp only [normalPrioOf, this]
theorem si (k p : Nat) (l : List PiTask) : (setEffPrio k p l).map (fun t => t.tid) = l.map (fun t => t.tid) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [setEffPrio]; split
                   · rfl
                   · simp only [List.map_cons, ih]
theorem sm (k p : Nat) (l : List PiTask) (n : (l.map (fun t => t.tid)).Nodup) (x : PiTask) (h : x ∈ setEffPrio k p l) : (∃ y ∈ l, y.tid = k ∧ x = { y with effPrio := p }) ∨ (x ∈ l ∧ x.tid ≠ k) := by
  induction l with
  | nil => simp [setEffPrio] at h
  | cons a t ih => simp only [List.map_cons, List.nodup_cons] at n; simp only [setEffPrio] at h; split at h
                   · rename_i d; simp at d; rcases List.mem_cons.1 h with g | g
                     · exact Or.inl ⟨a, by simp, d, g⟩
                     · exact Or.inr ⟨by simp [g], fun e => n.1 (by rw [d, ← e]; exact List.mem_map_of_mem (f := fun t => t.tid) g)⟩
                   · rename_i d; simp at d; rcases List.mem_cons.1 h with g | g
                     · exact Or.inr ⟨by simp [g], by rw [g]; exact d⟩
                     · rcases ih n.2 g with ⟨y, y1, y2⟩ | q
                       · exact Or.inl ⟨y, by simp [y1], y2⟩
                       · exact Or.inr ⟨by simp [q.1], q.2⟩
theorem mw (ts : List PiTask) (b : Nat) (ws : List Nat) : minWaiterPrio ts b ws ≤ b ∧ ∀ w ∈ ws, minWaiterPrio ts b ws ≤ normalPrioOf ts w := by
  induction ws with
  | nil => simp [minWaiterPrio]
  | cons a t ih => simp only [minWaiterPrio]; refine ⟨by have := ih.1; omega, fun w hw => ?_⟩; rcases List.mem_cons.1 hw with g | g
                   · subst g; omega
                   · have := ih.2 w g; omega
def KK (ts : List PiTask) (o : Nat) : Prop := (ts.map (fun t => t.tid)).Nodup ∧ ∀ t ∈ ts, t.effPrio ≤ t.normalPrio ∧ (t.tid ≠ o → t.effPrio = t.normalPrio)
theorem rb (ts : List PiTask) (o : Nat) (ws : List Nat) (h : KK ts o) : (reboostOwner ts o ws).map (fun t => t.tid) = ts.map (fun t => t.tid) ∧ (∀ t ∈ reboostOwner ts o ws, t.effPrio ≤ t.normalPrio ∧ (t.tid ≠ o → t.effPrio = t.normalPrio)) ∧ ∀ a ∈ reboostOwner ts o ws, a.tid = o → ∀ w ∈ ws, ∀ b ∈ reboostOwner ts o ws, b.tid = w → a.effPrio ≤ b.normalPrio := by
  have M := mw ts (normalPrioOf ts o) ws
  refine ⟨si _ _ _, fun t ht => ?_, fun a ha e w hw b hb e2 => ?_⟩
  · rcases sm _ _ _ h.1 t ht with ⟨y, y1, y2, y3⟩ | g
    · subst y3; have := ff ts h.1 y y1; rw [y2] at this; refine ⟨by simp only; rw [← this]; exact M.1, fun q => absurd y2 q⟩
    · exact h.2 t g.1
  · have bn : normalPrioOf ts w = b.normalPrio := by
      rcases sm _ _ _ h.1 b hb with ⟨y, y1, y2, y3⟩ | g
      · subst y3; rw [← e2]; exact ff ts h.1 y y1
      · rw [← e2]; exact ff ts h.1 b g.1
    rcases sm _ _ _ h.1 a ha with ⟨y, y1, y2, y3⟩ | g
    · subst y3; rw [← bn]; exact M.2 w hw
    · exact absurd e g.2
theorem pk (ts : List PiTask) (ws : List Nat) : ∀ o b, pickTopWaiterAux ts o ws = some b → (b ∈ ws ∨ o = some b) ∧ (∀ w ∈ ws, normalPrioOf ts b ≤ normalPrioOf ts w) ∧ ∀ c, o = some c → normalPrioOf ts b ≤ normalPrioOf ts c := by
  induction ws with
  | nil => intro o b h; simp only [pickTopWaiterAux] at h; subst h; exact ⟨Or.inr rfl, by simp, fun c e => by cases e; exact Nat.le_refl _⟩
  | cons a t ih =>
    intro o b h; simp only [pickTopWaiterAux] at h; obtain ⟨i1, i2, i3⟩ := ih _ b h; have j := i3 _ rfl
    cases o with
    | none => simp only at i1 j; refine ⟨Or.inl ?_, fun w hw => ?_, by simp⟩
              · rcases i1 with g | g
                · simp [g]
                · cases g; simp
              · rcases List.mem_cons.1 hw with g | g
                · rw [g]; exact j
                · exact i2 w g
    | some d => simp only at i1 j; refine ⟨?_, fun w hw => ?_, fun e he => ?_⟩
                · rcases i1 with g | g
                  · exact Or.inl (by simp [g])
                  · split at g
                    · cases g; exact Or.inl (by simp)
                    · exact Or.inr g
                · rcases List.mem_cons.1 hw with g | g
                  · rw [g]; split at j
                    · exact j
                    · rename_i q; simp at q; omega
                  · exact i2 w g
                · cases he; split at j
                  · rename_i q; simp at q; omega
                  · exact j
theorem pn (ts : List PiTask) (ws : List Nat) : ∀ o, pickTopWaiterAux ts o ws = none → ws = [] := by
  induction ws with
  | nil => intro o _; rfl
  | cons a t ih => intro o h; simp only [pickTopWaiterAux] at h; have := ih _ h; subst this; simp [pickTopWaiterAux] at h
theorem rm (x : Nat) (l : List Nat) (n : l.Nodup) : (removeNat x l).Nodup ∧ ∀ y, y ∈ removeNat x l ↔ y ∈ l ∧ y ≠ x := by
  induction l with
  | nil => simp [removeNat]
  | cons a t ih => rw [List.nodup_cons] at n; have i := ih n.2; simp only [removeNat]; split
                   · rename_i d; simp at d; subst d; refine ⟨n.2, fun y => ⟨fun g => ⟨by simp [g], fun e => n.1 (by rw [← e]; exact g)⟩, fun g => ?_⟩⟩
                     rcases List.mem_cons.1 g.1 with q | q
                     · exact absurd q g.2
                     · exact q
                   · rename_i d; simp at d; refine ⟨List.nodup_cons.2 ⟨fun g => n.1 ((i.2 _).1 g).1, i.1⟩, fun y => ?_⟩
                     rw [List.mem_cons, i.2, List.mem_cons]; constructor
                     · rintro (g | g)
                       · exact ⟨Or.inl g, by rw [g]; exact d⟩
                       · exact ⟨Or.inr g.1, g.2⟩
                     · rintro ⟨g | g, q⟩
                       · exact Or.inl g
                       · exact Or.inr ⟨g, q⟩
theorem bo (s : FutexPiState) (ts : List PiTask) (o : Nat) (ws ns : List Nat) (K : KK ts o) (T : ts.map (fun t => t.tid) = s.tasks.map (fun t => t.tid)) (h1 : ws.Nodup) (h2 : ns.Nodup) (h3 : ∀ w ∈ ws, w ∉ ns ∧ (findTask w s.tasks).isSome = true ∧ w ≠ o) (h4 : ∀ w ∈ ns, (findTask w s.tasks).isSome = true ∧ w ≠ o) (h5 : (findTask o s.tasks).isSome = true) (a b c d e f : Nat) :
    ValidFutexPi { tasks := reboostOwner ts o ws, owner := some o, piWaiters := ws, nonPiWaiters := ns, acquireTotal := a, releaseTotal := b, handoffTotal := c, requeueTotal := d, edeadlkTotal := e, epermTotal := f, rejectTotal := s.rejectTotal } := by
  have R := rb ts o ws K; have F : ∀ k, (findTask k s.tasks).isSome = true → (findTask k (reboostOwner ts o ws)).isSome = true := by intro k q; rw [fi] at q ⊢; rw [R.1, T]; exact q
  refine ⟨by simp only; rw [nn, R.1]; exact K.1, (nn _).2 h1, (nn _).2 h2, fun w hw => ⟨(h3 w hw).1, F _ (h3 w hw).2.1, fun q => (h3 w hw).2.2 (Option.some.inj q).symm⟩, fun w hw => ⟨F _ (h4 w hw).1, fun q => (h4 w hw).2 (Option.some.inj q).symm⟩, fun x q => by cases q; exact F _ h5, (fun q => by cases q), fun t ht => ⟨(R.2.1 t ht).1, fun q => (R.2.1 t ht).2 (fun z => q (by rw [z]))⟩, fun x y q hy z => ?_⟩
  cases q; exact R.2.2 y hy z
theorem step_ok (s : FutexPiState) (op : FutexPiOp) (h : ValidFutexPi s) : ValidFutexPi (stepFutexPi s op) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := id h
  have h1' := (nn _).1 h1; have h2' := (nn _).1 h2; have h3' := (nn _).1 h3
  have KO : ∀ o, s.owner = some o ∨ s.owner = none → KK s.tasks o := fun o q => ⟨h1', fun t ht => ⟨(h8 t ht).1, fun z => (h8 t ht).2 (by rcases q with q | q <;> rw [q] <;> simp; exact Ne.symm z)⟩⟩
  cases op with
  | spawnTask k p =>
    simp only [stepFutexPi]; split
    · exact h
    · rename_i c; rw [fi] at c
      have F : ∀ j, (findTask j s.tasks).isSome = true → (findTask j (s.tasks ++ [{ tid := k, normalPrio := p, effPrio := p }])).isSome = true := by intro j q; rw [fi] at q ⊢; rw [List.map_append]; exact List.mem_append_left _ q
      refine ⟨?_, h2, h3, fun w hw => ⟨(h4 w hw).1, F _ (h4 w hw).2.1, (h4 w hw).2.2⟩, fun w hw => ⟨F _ (h5 w hw).1, (h5 w hw).2⟩, fun o q => F _ (h6 o q), h7, fun t ht => ?_, fun o t q ht z w hw u hu z2 => ?_⟩
      · simp only; rw [nn, List.map_append, List.nodup_append]; refine ⟨h1', by simp, fun a ha b hb z => c ?_⟩; simp at hb; rw [← hb, ← z]; exact ha
      · rcases List.mem_append.1 ht with g | g
        · exact h8 t g
        · rw [List.mem_singleton.1 g]; exact ⟨Nat.le_refl _, fun _ => rfl⟩
      · have t1 : t ∈ s.tasks := by
          rcases List.mem_append.1 ht with g | g
          · exact g
          · rw [List.mem_singleton.1 g] at z; exact absurd ((fi _ _).1 (h6 o q)) (by rw [← z]; exact c)
        have u1 : u ∈ s.tasks := by
          rcases List.mem_append.1 hu with g | g
          · exact g
          · rw [List.mem_singleton.1 g] at z2; exact absurd ((fi _ _).1 (h4 w hw).2.1) (by rw [← z2]; exact c)
        exact h9 o t q t1 z w hw u u1 z2
  | lockPi k =>
    simp only [stepFutexPi]; split
    · exact h
    · rename_i c; simp only [Bool.or_eq_true, not_or, List.contains_iff_mem] at c
      have ck : (findTask k s.tasks).isSome = true := by cases q : findTask k s.tasks <;> simp_all
      split
      · rename_i e; have w0 := h7 e
        refine ⟨h1, h2, h3, fun w hw => by rw [w0] at hw; simp at hw, fun w hw => ⟨(h5 w hw).1, fun q => c.2 (by cases q; exact hw)⟩, fun o q => by cases q; exact ck, (fun q => by cases q), fun t ht => ⟨(h8 t ht).1, fun _ => (h8 t ht).2 (by rw [e]; simp)⟩, fun o t _ _ _ w hw => by rw [w0] at hw; simp at hw⟩
      · rename_i o e; split
        · exact h
        · rename_i ne; simp at ne; simp only [e]
          refine bo s s.tasks o _ _ (KO o (Or.inl e)) rfl ?_ h3' (fun w hw => ?_) (fun w hw => ⟨(h5 w hw).1, fun q => (h5 w hw).2 (by rw [e, q])⟩) (h6 o e) _ _ _ _ _ _
          · rw [List.nodup_append]; refine ⟨h2', by simp, fun a ha b hb z => c.1.2 ?_⟩; rw [← List.mem_singleton.1 hb, ← z]; exact ha
          · rcases List.mem_append.1 hw with g | g
            · exact ⟨(h4 w g).1, (h4 w g).2.1, fun q => (h4 w g).2.2 (by rw [e, q])⟩
            · rw [List.mem_singleton.1 g]; exact ⟨c.2, ck, Ne.symm ne⟩
  | unlockPi k =>
    simp only [stepFutexPi]; split
    · rename_i o e; split
      · rename_i d; simp at d; subst d
        have S : ∀ t ∈ setEffPrio o (normalPrioOf s.tasks o) s.tasks, t.effPrio = t.normalPrio := by
          intro t ht; rcases sm _ _ _ h1' t ht with ⟨y, y1, y2, y3⟩ | g
          · subst y3; have := ff _ h1' y y1; rw [y2] at this; exact this
          · exact (h8 t g.1).2 (by rw [e]; exact fun q => g.2 (Option.some.inj q).symm)
        have T := si o (normalPrioOf s.tasks o) s.tasks
        split
        · rename_i e2; have w0 := pn _ _ _ e2
          have F : ∀ j, (findTask j s.tasks).isSome = true → (findTask j (setEffPrio o (normalPrioOf s.tasks o) s.tasks)).isSome = true := by intro j q; rw [fi] at q ⊢; rw [T]; exact q
          refine ⟨by simp only; rw [nn, T]; exact h1', h2, h3, fun w hw => by rw [w0] at hw; simp at hw, fun w hw => ⟨F _ (h5 w hw).1, by simp⟩, (fun o q => by cases q), fun _ => w0, fun t ht => ⟨by rw [S t ht]; exact Nat.le_refl _, fun _ => S t ht⟩, (fun o t q => by cases q)⟩
        · rename_i x e2; have q := (pk _ _ _ _ e2).1
          have xm : x ∈ s.piWaiters := by rcases q with q | q; exact q; cases q
          have r := rm x _ h2'
          refine bo s _ x _ _ ⟨by rw [T]; exact h1', fun t ht => ⟨by rw [S t ht]; exact Nat.le_refl _, fun _ => S t ht⟩⟩ T r.1 h3' (fun w hw => ?_) (fun w hw => ⟨(h5 w hw).1, fun q => (h4 x xm).1 (by rw [← q]; exact hw)⟩) (h4 x xm).2.1 _ _ _ _ _ _
          have g := (r.2 w).1 hw; exact ⟨(h4 w g.1).1, (h4 w g.1).2.1, g.2⟩
      · exact h
    · exact h
  | waitNonPi k =>
    simp only [stepFutexPi]; split
    · exact h
    · rename_i c; simp only [Bool.or_eq_true, not_or, List.contains_iff_mem, beq_iff_eq] at c
      have ck : (findTask k s.tasks).isSome = true := by cases q : findTask k s.tasks <;> simp_all
      refine ⟨h1, h2, ?_, fun w hw => ⟨fun q => ?_, (h4 w hw).2⟩, fun w hw => ?_, h6, h7, h8, h9⟩
      · simp only; rw [nn, List.nodup_append]; refine ⟨h3', by simp, fun a ha b hb z => c.2 ?_⟩; rw [← List.mem_singleton.1 hb, ← z]; exact ha
      · rcases List.mem_append.1 q with g | g
        · exact (h4 w hw).1 g
        · rw [List.mem_singleton.1 g] at hw; exact c.1.2 hw
      · rcases List.mem_append.1 hw with g | g
        · exact h5 w g
        · rw [List.mem_singleton.1 g]; exact ⟨ck, c.1.1.2⟩
  | requeuePi n =>
    have ta : ∀ w ∈ s.nonPiWaiters.take n, w ∈ s.nonPiWaiters ∧ w ∉ s.nonPiWaiters.drop n := by
      intro w hw; refine ⟨List.mem_of_mem_take hw, fun q => ?_⟩
      have z := h3'; rw [← List.take_append_drop n s.nonPiWaiters, List.nodup_append] at z; exact z.2.2 w hw w q rfl
    have tn := h3'.sublist (List.take_sublist n _); have dn := h3'.sublist (List.drop_sublist n _)
    simp only [stepFutexPi]; split
    · exact h
    · split
      · rename_i o e; simp only [e]
        refine bo s s.tasks o _ _ (KO o (Or.inl e)) rfl ?_ dn (fun w hw => ?_) (fun w hw => ⟨(h5 w (List.mem_of_mem_drop hw)).1, fun q => (h5 w (List.mem_of_mem_drop hw)).2 (by rw [e, q])⟩) (h6 o e) _ _ _ _ _ _
        · rw [List.nodup_append]; exact ⟨h2', tn, fun a ha b hb z => (h4 a ha).1 (by rw [z]; exact (ta b hb).1)⟩
        · rcases List.mem_append.1 hw with g | g
          · exact ⟨fun q => (h4 w g).1 (List.mem_of_mem_drop q), (h4 w g).2.1, fun q => (h4 w g).2.2 (by rw [e, q])⟩
          · exact ⟨(ta w g).2, (h5 w (ta w g).1).1, fun q => (h5 w (ta w g).1).2 (by rw [e, q])⟩
      · rename_i e; split
        · exact h
        · rename_i x e2; have xm : x ∈ s.nonPiWaiters.take n := by rcases (pk _ _ _ _ e2).1 with q | q; exact q; cases q
          have r := rm x _ tn
          refine bo s s.tasks x _ _ (KO x (Or.inr e)) rfl r.1 dn (fun w hw => ?_) (fun w hw => ⟨(h5 w (List.mem_of_mem_drop hw)).1, fun q => (ta x xm).2 (by rw [← q]; exact hw)⟩) (h5 x (ta x xm).1).1 _ _ _ _ _ _
          have g := (r.2 w).1 hw; exact ⟨(ta w g.1).2, (h5 w (ta w g.1).1).1, g.2⟩
--nohint nn
--nohint fi
--nohint ff
--nohint si
--nohint sm
--nohint mw
--nohint KK
--nohint rb
--nohint pk
--nohint pn
--nohint rm
--nohint bo



theorem run_ok (ops : List FutexPiOp) : ∀ s, ValidFutexPi s → ValidFutexPi (runFutexPi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutexPi (initFutexPi ) := by
  first | (simp [ValidFutexPi, initFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]; done) | grind [ValidFutexPi, initFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk] | (simp [ValidFutexPi, initFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]; omega)
theorem reach_ok  (ops : List FutexPiOp) : ValidFutexPi (runFutexPi (initFutexPi ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutexPi (initFutexPi ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutexPi, initFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]; done) | grind [ValidFutexPi, initFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk] | (simp [ValidFutexPi, initFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]; omega))
  · grind [ValidFutexPi, stepFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]
  · grind [ValidFutexPi, stepFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]
  · grind [ValidFutexPi, stepFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]
  · rename_i s k v e
    have a : (findTask k s.tasks).isSome = true := v.2.2.2.2.2.1 k e
    have b : k ∉ s.piWaiters := fun q => (v.2.2.2.1 k q).2.2 e
    have c : k ∉ s.nonPiWaiters := fun q => (v.2.2.2.2.1 k q).2 e
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 a
    simp [stepFutexPi, ht, b, c, e]
  · grind [ValidFutexPi, stepFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]
  · grind [ValidFutexPi, stepFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]
  · grind [ValidFutexPi, stepFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]
  · grind [ValidFutexPi, stepFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]
  · grind [ValidFutexPi, stepFutexPi, NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]
  · rename_i e w hw; exact (pk _ _ _ _ e).2.1 w hw
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findTask, normalPrioOf, setEffPrio, removeNat, minWaiterPrio, pickTopWaiterAux, pickTopWaiter, reboostOwner, findTask_mem, findTask_none, findTask_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setEffPrio_len_le, setEffPrio_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setEffPrio_id, setEffPrio_yw, setEffPrio_findTask_fs, setEffPrio_findTask_fo, setEffPrio_NoDupNat_yk, findTask_pk, pickTopWaiterAux_pk, pickTopWaiter_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
