/-
  AutoPrize (autoprize.org), problem linux-cgroup-cpuset-hier-effective-mask
  Accepted 2026-12-31, proof id 60172, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findNode_mem (k : Nat) (l : List CpusetNode) (e : CpusetNode) (h : findNode k l = some e) : e ∈ l ∧ e.cid = k := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_none (k : Nat) (l : List CpusetNode) (h : findNode k l = none) : ∀ e ∈ l, e.cid ≠ k := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_isNone (k : Nat) (l : List CpusetNode) (h : (findNode k l).isSome = false) : findNode k l = none := by
  induction l <;> first | grind [findNode, Option.isSome] | grind (splits := 20) [findNode, Option.isSome, Option.isSome]
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_f (k : Nat) (l : List Nat) (h : memNat k l = false) : k ∉ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app (k : Nat) (l m : List Nat) : memNat k (l ++ m) = (memNat k l || memNat k m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem setNodeMask_len_le (cid newMask : Nat) (l : List CpusetNode) : (setNodeMask cid newMask l).length ≤ l.length := by
  induction l <;> first | grind [setNodeMask] | grind (splits := 20) [setNodeMask, Option.isSome]
theorem setNodeMask_len_eq (cid newMask : Nat) (l : List CpusetNode) : (setNodeMask cid newMask l).length = l.length := by
  induction l <;> first | grind [setNodeMask] | grind (splits := 20) [setNodeMask, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem findNode_gs (cid : Nat) (l : List CpusetNode) (x : CpusetNode) (h : findNode cid l = some x) : x ∈ l ∧ (x.cid == cid) := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_gn (cid : Nat) (l : List CpusetNode) (h : findNode cid l = none) : ∀ x ∈ l, ¬(x.cid == cid) := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_cid_ap_id (a : CpusetNode) (l : List CpusetNode) (h : NoDupNat (l.map (·.cid))) (h2 : ∀ x ∈ l, x.cid ≠ a.cid) : NoDupNat ((l ++ [a]).map (·.cid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setNodeMask_cid_s_hh (cid newMask : Nat) (l : List CpusetNode) : ((setNodeMask cid newMask l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [setNodeMask]
  | cons a0 t ih =>
    simp only [setNodeMask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cid_setNodeMask_id (cid newMask : Nat) (l : List CpusetNode) (h : NoDupNat (l.map (·.cid))) : NoDupNat ((setNodeMask cid newMask l).map (·.cid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setNodeMask_cid_s_hh cid newMask l)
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
theorem NoDupNat_CpusetNode_cid_uq_hh (l : List CpusetNode) (hn : NoDupNat (l.map (·.cid))) (x y : CpusetNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.cid = y.cid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CpusetNode_cid_ax_hh (l : List CpusetNode) (a : CpusetNode) (hn : NoDupNat (l.map (·.cid))) (h : ∀ y ∈ l, y.cid ≠ a.cid) : NoDupNat ((l ++ [a]).map (·.cid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_CpusetNode_effectiveCpus_uq_hh (l : List CpusetNode) (hn : NoDupNat (l.map (·.effectiveCpus))) (x y : CpusetNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.effectiveCpus = y.effectiveCpus) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CpusetNode_effectiveCpus_ax_hh (l : List CpusetNode) (a : CpusetNode) (hn : NoDupNat (l.map (·.effectiveCpus))) (h : ∀ y ∈ l, y.effectiveCpus ≠ a.effectiveCpus) : NoDupNat ((l ++ [a]).map (·.effectiveCpus)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setNodeMask_yw (cid0 newMask0 : Nat) (l : List CpusetNode) (x : CpusetNode) (h : x ∈ setNodeMask cid0 newMask0 l) : x ∈ l ∨ ∃ y ∈ l, y.cid = cid0 ∧ x = (fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) y := by
  induction l with
  | nil => simp [setNodeMask] at h
  | cons a0 t ih => simp only [setNodeMask] at h; grind
theorem setNodeMask_yz_hh (cid0 newMask0 : Nat) (l : List CpusetNode) (h : ∀ y ∈ l, y.cid ≠ cid0) : setNodeMask cid0 newMask0 l = l := by
  induction l with
  | nil => simp [setNodeMask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setNodeMask, *]
theorem setNodeMask_cid_yk_hh (cid0 newMask0 : Nat) (l : List CpusetNode) (hf : ∀ y, ((fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) y).cid = y.cid) (hn : (l.map (·.cid)).Nodup) (x : CpusetNode) (h : x ∈ setNodeMask cid0 newMask0 l) : (x ∈ l ∧ x.cid ≠ cid0) ∨ ∃ y ∈ l, y.cid = cid0 ∧ x = (fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) y := by
  induction l with
  | nil => simp [setNodeMask] at h
  | cons a0 t ih => have hz := setNodeMask_yz_hh cid0 newMask0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setNodeMask] at h; grind
theorem setNodeMask_findNode_fs (cid0 newMask0 : Nat) (l : List CpusetNode) (hf : ∀ y, ((fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) y).cid = y.cid) : findNode cid0 (setNodeMask cid0 newMask0 l) = (findNode cid0 l).map (fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) := by
  induction l with
  | nil => simp [setNodeMask, findNode]
  | cons a0 t ih => by_cases c : a0.cid = cid0 <;> simp [setNodeMask, findNode, c, hf, ih]
theorem setNodeMask_findNode_fo (cid0 newMask0 : Nat) (l : List CpusetNode) (j : Nat) (hf : ∀ y, ((fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) y).cid = y.cid) (hj : j ≠ cid0) : findNode j (setNodeMask cid0 newMask0 l) = findNode j l := by
  induction l with
  | nil => simp [setNodeMask, findNode]
  | cons a0 t ih => by_cases c : a0.cid = cid0 <;> by_cases c2 : a0.cid = j <;> first | (simp [setNodeMask, findNode, c, c2, hf, ih]; done) | (simp [setNodeMask, findNode, c, c2, hf, ih] <;> simp_all; done) | grind [setNodeMask, findNode]
theorem setNodeMask_NoDupNat_yi_hh (cid0 newMask0 : Nat) (l : List CpusetNode) (y : CpusetNode) (hn : NoDupNat (l.map (·.cid))) (h : y ∈ l) : (y ∈ setNodeMask cid0 newMask0 l ∧ y.cid ≠ cid0) ∨ ((fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) y ∈ setNodeMask cid0 newMask0 l ∧ y.cid = cid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setNodeMask_yz_hh cid0 newMask0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cid = cid0
      · exact Or.inr ⟨by simp [setNodeMask, c], c⟩
      · exact Or.inl ⟨by simp [setNodeMask, c], c⟩
    · by_cases c : a0.cid = cid0
      · have e : y.cid ≠ cid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setNodeMask, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setNodeMask, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setNodeMask, c, q.1], q.2⟩
grind_pattern setNodeMask_NoDupNat_yi_hh => setNodeMask cid0 newMask0 l, y ∈ l
theorem setNodeMask_NoDupNat_ye_hh (cid0 newMask0 : Nat) (l : List CpusetNode) (e x : CpusetNode) (hf : ∀ y, ((fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) y).cid = y.cid) (hn : NoDupNat (l.map (·.cid))) (hm : e ∈ l) (hk : e.cid = cid0) (h : x ∈ setNodeMask cid0 newMask0 l) : (x ∈ l ∧ x.cid ≠ cid0) ∨ x = (fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setNodeMask_cid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CpusetNode_cid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setNodeMask_NoDupNat_ye_hh => x ∈ setNodeMask cid0 newMask0 l, e ∈ l
theorem setNodeMask_NoDupNat_yk (cid0 newMask0 : Nat) (l : List CpusetNode) (hf : ∀ y, ((fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) y).cid = y.cid) (hn : NoDupNat (l.map (·.cid))) (x : CpusetNode) (h : x ∈ setNodeMask cid0 newMask0 l) : (x ∈ l ∧ x.cid ≠ cid0) ∨ ∃ y ∈ l, y.cid = cid0 ∧ x = (fun w1 : CpusetNode => { w1 with cpusMask := newMask0 }) y := by
  rw [NoDupNat_n_hh] at hn; exact setNodeMask_cid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findNode_pk_hh (cid0 : Nat) (l : List CpusetNode) (e : CpusetNode) (h : findNode cid0 l = some e) : e ∈ l ∧ (e.cid == cid0) := by
  induction l generalizing e with
  | nil => simp [findNode] at h
  | cons a0 t ih => first | grind [findNode] | (simp only [findNode] at h; (repeat' split at h) <;> grind)
grind_pattern findNode_pk_hh => findNode cid0 l, some e
theorem findNode_pk (cid0 : Nat) (l : List CpusetNode) (e : CpusetNode) (h : findNode cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findNode] at h
  | cons a0 t ih => first | grind [findNode] | (simp only [findNode] at h; (repeat' split at h) <;> grind)
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
def ky (n : CpusetNode) : Nat × Option Nat := (n.cid, n.parent)
def PK : List Nat → List (Nat × Option Nat) → Prop
  | _, [] => True
  | seen, k :: r => (match k.2 with | none => k.1 = 0 | some pid => pid ∈ seen) ∧ PK (k.1 :: seen) r
theorem pk (l : List CpusetNode) : ∀ seen, ParentsBefore seen l ↔ PK seen (l.map ky) := by
  induction l with
  | nil => intro seen; exact Iff.rfl
  | cons a t ih => intro seen; simp only [ParentsBefore, List.map_cons, PK, ih]; exact Iff.rfl
theorem ki (l : List CpusetNode) : l.map (fun n => n.cid) = (l.map ky).map Prod.fst := by rw [List.map_map]; rfl
theorem sk (c m : Nat) (l : List CpusetNode) : (setNodeMask c m l).map ky = l.map ky := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [setNodeMask]; split
                   · rfl
                   · simp only [List.map_cons, ih]
theorem rl (o : Nat) (l : List CpusetNode) : ∀ acc, (recomputeLoop o acc l).map ky = (acc ++ l).map ky := by
  induction l with
  | nil => intro acc; rw [recomputeLoop, List.append_nil]
  | cons a t ih => intro acc; simp only [recomputeLoop]; rw [ih]; simp [ky]
theorem fe (k : Nat) (l : List CpusetNode) (h : k ∈ l.map (fun n => n.cid)) : ∃ p, findNode k l = some p ∧ p ∈ l ∧ p.cid = k := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findNode]; by_cases c : a.cid = k
    · rw [if_pos (by simpa using c)]; exact ⟨a, rfl, by simp, c⟩
    · rw [if_neg (by simpa using c)]; rw [List.map_cons] at h; rcases List.mem_cons.1 h with g | g
      · exact absurd g.symm c
      · obtain ⟨p, p1, p2, p3⟩ := ih g; exact ⟨p, p1, List.mem_cons_of_mem _ p2, p3⟩
theorem fm (k : Nat) (l : List CpusetNode) (p : CpusetNode) (h : findNode k l = some p) : p ∈ l ∧ p.cid = k := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findNode] at h; split at h
    · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem mn (x : Nat) (l : List Nat) (h : memNat x l = false) : x ∉ l := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [memNat] at h; split at h
                   · cases h
                   · rename_i c; rw [List.mem_cons, not_or]; exact ⟨by simpa using c, ih h⟩
theorem ce (r p o : Nat) (hp : p ≠ 0) (ho : (p &&& o) = p) : computeEff r p ≠ 0 ∧ (computeEff r p &&& o) = computeEff r p ∧ (computeEff r p &&& p) = computeEff r p := by
  unfold computeEff; split
  · rename_i c; refine ⟨by simpa using c, ?_, ?_⟩
    · rw [Nat.and_assoc, ho]
    · rw [Nat.and_assoc, Nat.and_self]
  · exact ⟨hp, ho, Nat.and_self _⟩
def OK (o : Nat) (l : List CpusetNode) : Prop := ∀ n ∈ l, (n.effectiveCpus ≠ 0 ∧ (n.effectiveCpus &&& o) = n.effectiveCpus ∧ (n.parent = none → n.effectiveCpus = o)) ∧ ∀ pid, n.parent = some pid → ∃ p ∈ l, p.cid = pid ∧ n.effectiveCpus = computeEff n.cpusMask p.effectiveCpus ∧ (n.effectiveCpus &&& p.effectiveCpus) = n.effectiveCpus
theorem okk (o : Nat) (ho : o ≠ 0) (l : List CpusetNode) : ∀ acc seen, (∀ x ∈ seen, x ∈ acc.map (fun n => n.cid)) → ParentsBefore seen l → OK o acc → OK o (recomputeLoop o acc l) := by
  induction l with
  | nil => exact fun acc seen _ _ h => h
  | cons a t ih =>
    intro acc seen hs hp ha; simp only [recomputeLoop]; simp only [ParentsBefore] at hp; refine ih _ (a.cid :: seen) (fun x hx => ?_) hp.2 (fun x hx => ?_)
    · rw [List.map_append]; rcases List.mem_cons.1 hx with g | g
      · rw [g]; simp
      · exact List.mem_append_left _ (hs x g)
    · rcases List.mem_append.1 hx with g | g
      · refine ⟨(ha x g).1, fun pid e => ?_⟩; obtain ⟨p, p1, p2⟩ := (ha x g).2 pid e; exact ⟨p, List.mem_append_left _ p1, p2⟩
      · rw [List.mem_singleton.1 g]; dsimp only; cases e : a.parent with
        | none => exact ⟨⟨ho, Nat.and_self _, fun _ => rfl⟩, fun pid q => (by cases q)⟩
        | some k =>
          rw [e] at hp; obtain ⟨p, p1, p2, p3⟩ := fe k acc (hs k hp.1); dsimp only; rw [p1]; dsimp only
          have q := (ha p p2).1; have c := ce a.cpusMask p.effectiveCpus o q.1 q.2.1
          refine ⟨⟨c.1, c.2.1, fun q => (by cases q)⟩, fun pid q => ?_⟩; cases q; exact ⟨p, List.mem_append_left _ p2, p3, rfl, c.2.2⟩
theorem uq (l : List CpusetNode) (h : (l.map (fun n => n.cid)).Nodup) (x y : CpusetNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.cid = y.cid) : x = y := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h; rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (List.mem_map.2 ⟨y, k, by rw [← e, g]⟩) h.1
    · exact absurd (List.mem_map.2 ⟨x, g, by rw [e, k]⟩) h.1
    · exact ih h.2 g k
theorem fin' (s : CpusetState) (h : ValidCpuset s) (o c m : Nat) (ho : o ≠ 0) : NoDupNat ((recomputeLoop o [] (setNodeMask c m s.nodes)).map (fun n => n.cid)) ∧ ParentsBefore [] (recomputeLoop o [] (setNodeMask c m s.nodes)) ∧ (∀ n ∈ recomputeLoop o [] (setNodeMask c m s.nodes), n.effectiveCpus ≠ 0 ∧ (n.effectiveCpus &&& o) = n.effectiveCpus ∧ (n.parent = none → n.effectiveCpus = o)) ∧ (∀ n ∈ recomputeLoop o [] (setNodeMask c m s.nodes), ∀ pid, n.parent = some pid → ∀ p ∈ recomputeLoop o [] (setNodeMask c m s.nodes), p.cid = pid → n.effectiveCpus = computeEff n.cpusMask p.effectiveCpus ∧ (n.effectiveCpus &&& p.effectiveCpus) = n.effectiveCpus) := by
  have e : (recomputeLoop o [] (setNodeMask c m s.nodes)).map ky = s.nodes.map ky := by rw [rl, List.nil_append, sk]
  have a : NoDupNat ((recomputeLoop o [] (setNodeMask c m s.nodes)).map (fun n => n.cid)) := by rw [ki, e, ← ki]; exact h.2.1
  have k := okk o ho (setNodeMask c m s.nodes) [] [] (fun x hx => (by cases hx)) ((pk _ _).2 (by rw [sk]; exact (pk _ _).1 h.2.2.1)) (fun x hx => (by cases hx))
  refine ⟨a, (pk _ _).2 (by rw [e]; exact (pk _ _).1 h.2.2.1), fun n hn => (k n hn).1, fun n hn pid q p hp r => ?_⟩
  obtain ⟨p', p1, p2, p3⟩ := (k n hn).2 pid q; rw [uq _ ((nn _).1 a) p p' hp p1 (r.trans p2.symm)]; exact p3
theorem pa (n : CpusetNode) (k : Nat) (hn : n.parent = some k) (l : List CpusetNode) : ∀ seen, ParentsBefore seen l → (k ∈ seen ∨ k ∈ l.map (fun n => n.cid)) → ParentsBefore seen (l ++ [n]) := by
  induction l with
  | nil => intro seen _ h; simp only [List.nil_append, ParentsBefore, hn]; exact ⟨h.elim id (fun g => (by cases g)), trivial⟩
  | cons a t ih =>
    intro seen h m; simp only [List.cons_append, ParentsBefore] at h ⊢; refine ⟨h.1, ih _ h.2 ?_⟩; rcases m with g | g
    · exact Or.inl (List.mem_cons_of_mem _ g)
    · rw [List.map_cons] at g; rcases List.mem_cons.1 g with q | q
      · exact Or.inl (by simp [q])
      · exact Or.inr q
theorem pi (l : List CpusetNode) : ∀ seen, ParentsBefore seen l → ∀ n ∈ l, ∀ k, n.parent = some k → k ∈ seen ∨ k ∈ l.map (fun n => n.cid) := by
  induction l with
  | nil => intro _ _ n h; cases h
  | cons a t ih =>
    intro seen h n hn k e; simp only [ParentsBefore] at h; rw [List.map_cons]; rcases List.mem_cons.1 hn with g | g
    · rw [g] at e; rw [e] at h; exact Or.inl h.1
    · rcases ih _ h.2 n g k e with q | q
      · rcases List.mem_cons.1 q with w | w
        · exact Or.inr (by simp [w])
        · exact Or.inl w
      · exact Or.inr (List.mem_cons_of_mem _ q)
theorem md (s : CpusetState) (h : ValidCpuset s) (c k r : Nat) (p : CpusetNode) (hc : c ∉ s.nodes.map (fun n => n.cid)) (e : findNode k s.nodes = some p) (n : CpusetNode) (hn : n = { cid := c, parent := some k, cpusMask := r, effectiveCpus := computeEff r p.effectiveCpus }) : ∀ x ∈ s.nodes ++ [n], ∀ pid, x.parent = some pid → ∀ y ∈ s.nodes ++ [n], y.cid = pid → x.effectiveCpus = computeEff x.cpusMask y.effectiveCpus ∧ (x.effectiveCpus &&& y.effectiveCpus) = x.effectiveCpus := by
  have f := fm _ _ _ e; have kn : k ∈ s.nodes.map (fun n => n.cid) := List.mem_map.2 ⟨p, f⟩
  intro x hx pid q y hy w; rcases List.mem_append.1 hx with a | a <;> rcases List.mem_append.1 hy with b | b
  · exact h.2.2.2.2 x a pid q y b w
  · rw [List.mem_singleton.1 b, hn] at w; dsimp only at w; rcases pi _ _ h.2.2.1 x a pid q with g | g
    · cases g
    · rw [← w] at g; exact absurd g hc
  · rw [List.mem_singleton.1 a, hn] at q ⊢; cases q; rw [uq _ ((nn _).1 h.2.1) y p b f.1 (w.trans f.2.symm)]; have z := h.2.2.2.1 p f.1; have c := ce r p.effectiveCpus s.onlineCpus z.1 z.2.1; exact ⟨rfl, c.2.2⟩
  · rw [List.mem_singleton.1 a, hn] at q; cases q; rw [List.mem_singleton.1 b, hn] at w; dsimp only at w; rw [← w] at kn; exact absurd kn hc
theorem hs (s : CpusetState) (h : ValidCpuset s) (o : Nat) (ho : o ≠ 0) : ∀ n ∈ (stepCpuset s (.hotplugSetOnline o)).nodes, n.effectiveCpus ≠ 0 ∧ (n.effectiveCpus &&& o) = n.effectiveCpus := by
  have e : (stepCpuset s (.hotplugSetOnline o)).nodes = recomputeLoop o [] (setNodeMask 0 o s.nodes) := by simp [stepCpuset, ho]
  rw [e]; intro n hn; have q := (fin' s h o 0 o ho).2.2.1 n hn; exact ⟨q.1, q.2.1⟩
--nohint nn
--nohint ky
--nohint PK
--nohint pk
--nohint ki
--nohint sk
--nohint rl
--nohint fe
--nohint fm
--nohint mn
--nohint ce
--nohint OK
--nohint okk
--nohint uq
--nohint fin
--nohint pa
--nohint pi
--nohint md
--nohint hs

set_option maxHeartbeats 0 in
theorem step_ok (s : CpusetState) (op : CpusetOp) (h : ValidCpuset s) : ValidCpuset (stepCpuset s op) := by
  have hv0 := h
  simp only [ValidCpuset] at h
  cases op <;> (try simp only [stepCpuset]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCpuset]); (repeat' apply And.intro)))
  · omega
  · grind [NoDupNat, memNat, findNode, computeEff, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, findNode_pk]
  · rename_i e; have f := fm _ _ _ e; exact pa _ _ rfl _ _ h.2.2.1 (Or.inr (List.mem_map.2 ⟨_, f⟩))
  · grind [memNat, findNode, computeEff, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, findNode_gs, findNode_gn, memNat_app_or, findNode_pk]
  · rename_i c _ _ e; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at c; exact md s h _ _ _ _ (mn _ _ c.2) e _ rfl
  · omega
  · exact (fin' s h _ _ _ h.1).1
  · exact (fin' s h _ _ _ h.1).2.1
  · exact (fin' s h _ _ _ h.1).2.2.1
  · exact (fin' s h _ _ _ h.1).2.2.2
  · grind []
  · rename_i c; exact (fin' s h _ _ _ (by simpa using c)).1
  · rename_i c; exact (fin' s h _ _ _ (by simpa using c)).2.1
  · rename_i c; exact (fin' s h _ _ _ (by simpa using c)).2.2.1
  · rename_i c; exact (fin' s h _ _ _ (by simpa using c)).2.2.2
theorem run_ok (ops : List CpusetOp) : ∀ s, ValidCpuset s → ValidCpuset (runCpuset s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCpuset, initCpuset, NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk]; done) | grind [ValidCpuset, initCpuset, NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk] | (simp [ValidCpuset, initCpuset, NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk]; omega))
  · grind [ValidCpuset, stepCpuset, NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk]
  · (simp_all [NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, initCpuset, stepCpuset, runCpuset, ValidCpuset, cpusetWitnessTrace, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk]; done)
  · rename_i s o h ho _ n hn q; exact (hs s h o ho n hn).1 q
  · rename_i s o h ho _ n hn; exact (hs s h o ho n hn).2
  · rfl
  · rfl
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuset]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuset]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuset]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuset]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCpuset]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCpuset]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, findNode, computeEff, setNodeMask, recomputeLoop, ParentsBefore, findNode_mem, findNode_none, findNode_isNone, memNat_iff, memNat_f, memNat_app, NoDupNat_append, setNodeMask_len_le, setNodeMask_len_eq, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cid_ap_id, NoDupNat_cid_setNodeMask_id, setNodeMask_yw, setNodeMask_findNode_fs, setNodeMask_findNode_fo, setNodeMask_NoDupNat_yk, findNode_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
