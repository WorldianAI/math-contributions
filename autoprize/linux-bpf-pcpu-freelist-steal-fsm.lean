/-
  AutoPrize (autoprize.org), problem linux-bpf-pcpu-freelist-steal-fsm
  Accepted 2026-12-31, proof id 60219, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasId_iff (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_f (k : Nat) (l : List Nat) (h : hasId k l = false) : k ∉ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app (k : Nat) (l m : List Nat) : hasId k (l ++ m) = (hasId k l || hasId k m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem removeId_hasId_len (k : Nat) (l : List Nat) (h : hasId k l = true) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [hasId, removeId] | grind (splits := 20) [hasId, removeId, Option.isSome]
theorem removeId_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeId k l) : x ∈ l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeId k l = l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeId k l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem noDupNat_removeId (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeId k l) := by
  induction l <;> first | grind [removeId, noDupNat, removeId_mem, hasId_iff] | grind (splits := 20) [removeId, noDupNat, removeId_mem, hasId_iff, Option.isSome]
theorem removeId_not (k : Nat) (l : List Nat) (h : noDupNat l) : k ∉ removeId k l := by
  induction l <;> first | grind [removeId, noDupNat, removeId_mem, hasId_iff] | grind (splits := 20) [removeId, noDupNat, removeId_mem, hasId_iff, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasId_iff] | grind (splits := 20) [noDupNat, hasId_iff, Option.isSome]
theorem allLt_cat (k : Nat) (l m : List Nat) : allLt k (l ++ m) ↔ allLt k l ∧ allLt k m := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_removeId_p (k : Nat) (q : Nat) (l : List Nat) (h : allLt k l) : allLt k (removeId q l) := by
  induction l <;> first | grind [allLt, removeId] | grind (splits := 20) [allLt, removeId, Option.isSome]
theorem allLt_mono (k j : Nat) (l : List Nat) (h : allLt k l) (hj : k ≤ j) : allLt j l := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_gp (n : Nat) (l : List Nat) : allLt n l ↔ ∀ x ∈ l, (x < n) := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem hasId_mt (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem removeId_sub (k x : Nat) (l : List Nat) (h : x ∈ removeId k l) : x ∈ l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_noDupNat_hr (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeId k l) := by
  induction l <;> first | grind [removeId, noDupNat, hasId_mt, removeId_sub] | grind (splits := 20) [removeId, noDupNat, hasId_mt, removeId_sub, Option.isSome]
theorem hasId_app_or (x : Nat) (l m : List Nat) : hasId x (l ++ m) = (hasId x l || hasId x m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem removeId_hasId_z (k : Nat) (l : List Nat) (h : hasId k l = false) : removeId k l = l := by
  induction l <;> first | grind [removeId, hasId] | grind (splits := 20) [removeId, hasId, Option.isSome]
theorem removeId_hasId_r (k x : Nat) (l : List Nat) (h : hasId x l = false) : hasId x (removeId k l) = false := by
  induction l <;> first | grind [removeId, hasId] | grind (splits := 20) [removeId, hasId, Option.isSome]
theorem noDupNat_removeId_u (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeId k l) := by
  induction l <;> first | grind [noDupNat, removeId, removeId_hasId_r] | grind (splits := 20) [noDupNat, removeId, removeId_hasId_r, Option.isSome]
theorem removeId_hasId_l (k : Nat) (l : List Nat) (h : noDupNat l) (h2 : hasId k l = true) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [noDupNat, removeId, hasId, removeId_hasId_z] | grind (splits := 20) [noDupNat, removeId, hasId, removeId_hasId_z, Option.isSome]
theorem hasId_m_hh (k : Nat) (l : List Nat) : hasId k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a0 t ih => simp only [hasId]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasId_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasId_m_hh]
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
--auto
theorem hm (x : Nat) (l : List Nat) : hasId x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasId]
  | cons a t ih => simp only [hasId, List.mem_cons]; split
                   · rename_i c; have c : a = x := by simpa using c
                     simp [c]
                   · rename_i c; have c : ¬ a = x := by simpa using c
                     rw [ih]; exact ⟨Or.inr, fun z => z.resolve_left (fun e => c e.symm)⟩
theorem nn (l : List Nat) : noDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => simp only [noDupNat, List.nodup_cons, ih, ← hm, Bool.not_eq_true]
theorem lt (n : Nat) (l : List Nat) : allLt n l ↔ ∀ x ∈ l, x < n := by
  induction l with
  | nil => simp [allLt]
  | cons a t ih => simp only [allLt, ih, List.forall_mem_cons]
theorem sf (l : List (List Nat)) : sumLens l = (flattenLists l).length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumLens, flattenLists, List.length_append, ih]
theorem sl (v : List Nat) (l : List (List Nat)) : ∀ i, (setListAt l i v).length = l.length ∧ (i < l.length → getListAt (setListAt l i v) i = v ∧ (∀ a, (flattenLists (setListAt l i v)).count a + (getListAt l i).count a = (flattenLists l).count a + v.count a)) := by
  induction l with
  | nil => intro i; exact ⟨by cases i <;> rfl, fun h => (by cases h)⟩
  | cons b t ih => intro i; cases i with
    | zero => refine ⟨rfl, fun _ => ⟨rfl, fun a => ?_⟩⟩; simp only [setListAt, getListAt, flattenLists, List.count_append]; omega
    | succ i => refine ⟨congrArg (· + 1) (ih i).1, fun h => ⟨((ih i).2 (Nat.lt_of_succ_lt_succ h)).1, fun a => ?_⟩⟩
                have := ((ih i).2 (Nat.lt_of_succ_lt_succ h)).2 a; simp only [setListAt, getListAt, flattenLists, List.count_append]; omega
theorem s2 (v : List Nat) (l : List (List Nat)) : ∀ i, setListAt (setListAt l i v) i (getListAt l i) = l := by
  induction l with
  | nil => intro i; cases i <;> rfl
  | cons b t ih => intro i; cases i with
    | zero => rfl
    | succ i => exact congrArg (b :: ·) (ih i)
theorem rc (n : Nat) (l : List Nat) (h : hasId n l = true) (a : Nat) : l.count a = (n :: removeId n l).count a := by
  induction l with
  | nil => cases h
  | cons b t ih => simp only [hasId] at h; simp only [removeId]; split at h
                   · rename_i c; rw [if_pos c]; have c : b = n := by simpa using c
                     rw [c]
                   · rename_i c; rw [if_neg c]; have := ih h; simp only [List.count_cons] at this ⊢; omega
theorem vt (s : PcpuState) (h : ValidPcpu s) (L : List (List Nat)) (E I : List Nat) (P : ∀ a, (flattenLists L ++ E ++ I).count a = (allPcpuIds s).count a) : sumLens L + E.length + I.length = s.totalNodes ∧ noDupNat (flattenLists L ++ E ++ I) ∧ allLt s.totalNodes (flattenLists L ++ E ++ I) := by
  have p := List.perm_iff_count.2 P; refine ⟨?_, (nn _).2 (p.nodup_iff.2 ((nn _).1 h.2.2.2.1)), (lt _ _).2 (fun x m => (lt _ _).1 h.2.2.2.2 x (p.mem_iff.1 m))⟩
  have := p.length_eq; have := h.2.2.1; simp only [allPcpuIds, List.length_append, sf] at *; omega
theorem fs (n c : Nat) (l : List (List Nat)) (hn : 1 ≤ n) (k : Nat) : (∀ i, findStealCpuAux n c l k = some i → i < n ∧ getListAt l i ≠ []) ∧ (findStealCpuAux n c l k = none → ∀ j, 1 ≤ j → j ≤ k → getListAt l ((c + j) % n) = []) := by
  induction k with
  | zero => exact ⟨fun i h => (by cases h), fun _ j a b => (by omega)⟩
  | succ k ih =>
    simp only [findStealCpuAux]; split
    · rename_i z; refine ⟨fun i h => ?_, fun h => (by cases h)⟩; cases h; exact ⟨Nat.mod_lt _ hn, by simpa using z⟩
    · rename_i z; refine ⟨ih.1, fun h j a b => ?_⟩; by_cases e : j = k + 1
      · subst e; simpa using z
      · exact ih.2 h j a (by omega)
theorem ne (l : List (List Nat)) (h : 0 < (flattenLists l).length) : ∃ i, i < l.length ∧ getListAt l i ≠ [] := by
  induction l with
  | nil => cases h
  | cons b t ih => cases b with
    | cons x y => exact ⟨0, Nat.succ_pos _, by simp [getListAt]⟩
    | nil => obtain ⟨i, a, b⟩ := ih h; exact ⟨i + 1, Nat.succ_lt_succ a, b⟩
theorem ex (s : PcpuState) (h : ValidPcpu s) (c : Nat) (hc : c < s.nrCpus) (e : getListAt s.cpuLists c = []) (p : 0 < sumLens s.cpuLists) : ∃ i, findStealCpuAux s.nrCpus c s.cpuLists (s.nrCpus - 1) = some i := by
  cases q : findStealCpuAux s.nrCpus c s.cpuLists (s.nrCpus - 1) with
  | some i => exact ⟨i, rfl⟩
  | none =>
    rw [sf] at p; obtain ⟨i, a, b⟩ := ne _ p; rw [h.2.1] at a; have r := (fs _ _ _ h.1 _).2 q
    refine absurd ?_ b; by_cases z : c < i
    · have r := r (i - c) (by omega) (by omega); rwa [show c + (i - c) = i by omega, Nat.mod_eq_of_lt a] at r
    · have : i ≠ c := fun y => b (y ▸ e)
      have r := r (i + s.nrCpus - c) (by omega) (by omega); rwa [show c + (i + s.nrCpus - c) = i + s.nrCpus by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a] at r
theorem po (s : PcpuState) (h : ValidPcpu s) (c i : Nat) (r : List Nat) (hc : c < s.nrCpus) (e : getListAt s.cpuLists c = i :: r) : ∀ a, (flattenLists (setListAt s.cpuLists c r) ++ s.extraList ++ (i :: s.inUse)).count a = (allPcpuIds s).count a := by
  intro a; have q := ((sl r s.cpuLists c).2 (by rw [h.2.1]; exact hc)).2 a; rw [e] at q
  simp only [allPcpuIds, List.count_append, List.count_cons] at q ⊢; omega
theorem pu (s : PcpuState) (h : ValidPcpu s) (c n : Nat) (hc : c < s.nrCpus) (e : hasId n s.inUse = true) : ∀ a, (flattenLists (setListAt s.cpuLists c (n :: getListAt s.cpuLists c)) ++ s.extraList ++ removeId n s.inUse).count a = (allPcpuIds s).count a := by
  intro a; have q := ((sl (n :: getListAt s.cpuLists c) s.cpuLists c).2 (by rw [h.2.1]; exact hc)).2 a; have r := rc n _ e a
  simp only [allPcpuIds, List.count_append, List.count_cons] at q r ⊢; omega
theorem pa (n : Nat) (hn : 1 ≤ n) (k : Nat) : ∀ i l, l.length = n → (populateAux n i k l).length = n ∧ ∀ a, (flattenLists (populateAux n i k l)).count a = (flattenLists l).count a + (List.range' i k).count a := by
  induction k with
  | zero => intro i l h; exact ⟨h, fun a => (by simp [populateAux])⟩
  | succ k ih =>
    intro i l h; have c : i % n < l.length := by rw [h]; exact Nat.mod_lt _ hn
    have q := sl (i :: getListAt l (i % n)) l (i % n); have r := ih (i + 1) _ (q.1.trans h)
    refine ⟨r.1, fun a => ?_⟩; have r := r.2 a; have q := (q.2 c).2 a
    simp only [populateAux, List.range'_succ, List.count_cons] at q r ⊢; omega
theorem me (n : Nat) : (mkEmptyLists n).length = n ∧ flattenLists (mkEmptyLists n) = [] := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ⟨congrArg (· + 1) ih.1, ih.2⟩
theorem ii (c n : Nat) : ValidPcpu (initPcpu c n) := by
  have hn : 1 ≤ max 1 c := Nat.le_max_left _ _
  have q := pa _ hn n 0 _ (me (max 1 c)).1; rw [(me _).2] at q
  have p : (flattenLists (populateAux (max 1 c) 0 n (mkEmptyLists (max 1 c))) ++ [] ++ []).Perm (List.range' 0 n) := List.perm_iff_count.2 (fun a => by rw [List.append_nil, List.append_nil, q.2 a]; simp)
  refine ⟨hn, q.1, ?_, (nn _).2 (p.nodup_iff.2 List.nodup_range'), (lt _ _).2 (fun x m => ?_)⟩
  · have := p.length_eq; rw [List.length_range', List.append_nil, List.append_nil] at this; exact (sf _).trans this
  · have := List.mem_range'_1.1 (p.mem_iff.1 m); show x < n; omega
theorem pp (s : PcpuState) (h : ValidPcpu s) (c n : Nat) (e : hasId n s.inUse = true) : (stepPcpu (stepPcpu s (.push c n)) (.pop c)).cpuLists = s.cpuLists ∧ (stepPcpu (stepPcpu s (.push c n)) (.pop c)).inUse = n :: removeId n s.inUse ∧ (stepPcpu (stepPcpu s (.push c n)) (.pop c)).localPops = s.localPops + 1 ∧ (stepPcpu (stepPcpu s (.push c n)) (.pop c)).localPushes = s.localPushes + 1 := by
  have g := ((sl (n :: getListAt s.cpuLists (c % s.nrCpus)) s.cpuLists (c % s.nrCpus)).2 (by rw [h.2.1]; exact Nat.mod_lt _ h.1)).1
  simp only [stepPcpu, e, if_true, g, s2]; exact ⟨trivial, trivial, trivial, trivial⟩
theorem st (s : PcpuState) (h : ValidPcpu s) (c : Nat) (e : getListAt s.cpuLists (c % s.nrCpus) = []) (p : 0 < sumLens s.cpuLists) : (stepPcpu s (.pop c)).stealPops = s.stealPops + 1 ∧ (stepPcpu s (.pop c)).extraList = s.extraList ∧ (stepPcpu s (.pop c)).inUse.length = s.inUse.length + 1 := by
  obtain ⟨i, f⟩ := ex s h _ (Nat.mod_lt _ h.1) e p; have g := ((fs _ _ _ h.1 _).1 _ f).2
  cases q : getListAt s.cpuLists i with
  | nil => exact absurd q g
  | cons a t => simp only [stepPcpu, e, f, q, List.length_cons]; exact ⟨trivial, trivial, trivial⟩
--nohint hm
--nohint nn
--nohint lt
--nohint sf
--nohint sl
--nohint s2
--nohint rc
--nohint vt
--nohint fs
--nohint ne
--nohint ex
--nohint po
--nohint pu
--nohint pa
--nohint me
--nohint ii
--nohint pp
--nohint st
theorem gz (l : List (List Nat)) (h : flattenLists l = []) : ∀ i, getListAt l i = [] := by
  induction l with
  | nil => intro i; cases i <;> rfl
  | cons b t ih => have h := List.append_eq_nil_iff.1 h
                   intro i; cases i with
                   | zero => exact h.1
                   | succ i => exact ih h.2 i
theorem ze (s : PcpuState) (h : ValidPcpu s) (c : Nat) (z : sumLens s.cpuLists = 0) : (s.extraList ≠ [] → (stepPcpu s (.pop c)).extraPops = s.extraPops + 1 ∧ (stepPcpu s (.pop c)).inUse.length = s.inUse.length + 1) ∧ (s.extraList = [] → (stepPcpu s (.pop c)).emptyPops = s.emptyPops + 1) := by
  rw [sf] at z; have g := gz _ (List.length_eq_zero_iff.1 z)
  have f : findStealCpuAux s.nrCpus (c % s.nrCpus) s.cpuLists (s.nrCpus - 1) = none := by
    cases q : findStealCpuAux s.nrCpus (c % s.nrCpus) s.cpuLists (s.nrCpus - 1) with
    | none => rfl
    | some i => exact absurd (g i) ((fs _ _ _ h.1 _).1 _ q).2
  cases e : s.extraList with
  | nil => refine ⟨fun x => absurd rfl x, fun _ => ?_⟩; simp only [stepPcpu, g, f, e]
  | cons a t => refine ⟨fun _ => ?_, fun x => (by cases x)⟩; simp only [stepPcpu, g, f, e, List.length_cons]; exact ⟨trivial, trivial⟩

set_option maxHeartbeats 0 in
theorem step_ok (s : PcpuState) (op : PcpuOp) (h : ValidPcpu s) : ValidPcpu (stepPcpu s op) := by
  have hv0 := h
  simp only [ValidPcpu] at h
  cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPcpu]); (repeat' apply And.intro)))
  · omega
  · rename_i c _ i r e; exact (sl _ _ _).1.trans h.2.1
  · rename_i c _ i r e; exact (vt s h _ _ _ (po s h _ _ _ (Nat.mod_lt _ h.1) e)).1
  · rename_i c _ i r e; exact (vt s h _ _ _ (po s h _ _ _ (Nat.mod_lt _ h.1) e)).2.1
  · rename_i c _ i r e; exact (vt s h _ _ _ (po s h _ _ _ (Nat.mod_lt _ h.1) e)).2.2
  · omega
  · rename_i sc f _ i r e; exact (sl _ _ _).1.trans h.2.1
  · rename_i sc f _ i r e; exact (vt s h _ _ _ (po s h _ _ _ ((fs _ _ _ h.1 _).1 _ f).1 e)).1
  · rename_i sc f _ i r e; exact (vt s h _ _ _ (po s h _ _ _ ((fs _ _ _ h.1 _).1 _ f).1 e)).2.1
  · rename_i sc f _ i r e; exact (vt s h _ _ _ (po s h _ _ _ ((fs _ _ _ h.1 _).1 _ f).1 e)).2.2
  · omega
  · omega
  · grind [sumLens, getListAt, findStealCpuAux]
  · rename_i e; exact (vt s h _ _ _ (fun a => by simp only [allPcpuIds, e, List.count_append, List.count_cons]; omega)).2.1
  · grind [allLt, flattenLists, getListAt, findStealCpuAux, allPcpuIds, allLt_cat, allLt_mono, allLt_lt, allLt_gp, gz]
  · omega
  · rename_i c n m; exact (sl _ _ _).1.trans h.2.1
  · rename_i c n m; exact (vt s h _ _ _ (pu s h _ _ (Nat.mod_lt _ h.1) m)).1
  · rename_i c n m; exact (vt s h _ _ _ (pu s h _ _ (Nat.mod_lt _ h.1) m)).2.1
  · rename_i c n m; exact (vt s h _ _ _ (pu s h _ _ (Nat.mod_lt _ h.1) m)).2.2
  · omega
  · omega
  · grind [hasId, removeId, sumLens, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, hasId_mt, removeId_sub, hasId_app_or, removeId_hasId_z, removeId_hasId_r]
  · grind [hasId, removeId, noDupNat, flattenLists, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]
  · grind [hasId, removeId, allLt, flattenLists, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, hasId_app_or, removeId_hasId_z, removeId_hasId_r]
theorem run_ok (ops : List PcpuOp) : ∀ s, ValidPcpu s → ValidPcpu (runPcpu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ii _ _)
  · exact (pp _ (by assumption) _ _ (by assumption)).1
  · rw [(pp _ (by assumption) _ _ (by assumption)).2.1]; exact (hm _ _).2 (by simp)
  · exact (pp _ (by assumption) _ _ (by assumption)).2.2.2
  · exact (pp _ (by assumption) _ _ (by assumption)).2.2.1
  · exact (st _ (by assumption) _ (by assumption) (by assumption)).1
  · exact (st _ (by assumption) _ (by assumption) (by assumption)).2.1
  · exact (st _ (by assumption) _ (by assumption) (by assumption)).2.2
  · exact ((ze _ (by assumption) _ (by assumption)).1 (by assumption)).1
  · exact ((ze _ (by assumption) _ (by assumption)).1 (by assumption)).2
  · (simp_all [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, initPcpu, stepPcpu, runPcpu, allPcpuIds, ValidPcpu, pcpuWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze]; done)
  · exact (ze _ (by assumption) _ (by assumption)).2 (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPcpu]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze]))
  · (with_reducible apply run_ok; first | (simp [ValidPcpu, initPcpu, hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze]; done) | grind [ValidPcpu, initPcpu, hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze] | (simp [ValidPcpu, initPcpu, hasId, removeId, noDupNat, allLt, sumLens, flattenLists, getListAt, setListAt, mkEmptyLists, populateAux, findStealCpuAux, allPcpuIds, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, allLt_cat, allLt_removeId_p, allLt_mono, allLt_lt, allLt_gp, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l, gz, ze]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
