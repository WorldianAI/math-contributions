/-
  AutoPrize (autoprize.org), problem linux-ipc-sem-semop-rollback-undo-bounds
  Accepted 2026-12-31, proof id 59730, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getUndo_mem (k : Nat) (l : List SemUndo) (e : SemUndo) (h : getUndo k l = some e) : e ∈ l ∧ e.pid = k := by
  induction l <;> first | grind [getUndo] | grind (splits := 20) [getUndo, Option.isSome]
theorem getUndo_none (k : Nat) (l : List SemUndo) (h : getUndo k l = none) : ∀ e ∈ l, e.pid ≠ k := by
  induction l <;> first | grind [getUndo] | grind (splits := 20) [getUndo, Option.isSome]
theorem getUndo_isNone (k : Nat) (l : List SemUndo) (h : (getUndo k l).isSome = false) : getUndo k l = none := by
  induction l <;> first | grind [getUndo, Option.isSome] | grind (splits := 20) [getUndo, Option.isSome, Option.isSome]
theorem removeUndo_len (k : Nat) (l : List SemUndo) (e : SemUndo) (h : getUndo k l = some e) : (removeUndo k l).length + 1 = l.length := by
  induction l <;> first | grind [getUndo, removeUndo] | grind (splits := 20) [getUndo, removeUndo, Option.isSome]
theorem removeUndo_mem (k : Nat) (l : List SemUndo) (x : SemUndo) (h : x ∈ removeUndo k l) : x ∈ l := by
  induction l <;> first | grind [removeUndo] | grind (splits := 20) [removeUndo, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getUndo_gs (pid : Nat) (l : List SemUndo) (x : SemUndo) (h : getUndo pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [getUndo] | grind (splits := 20) [getUndo, Option.isSome]
theorem getUndo_gn (pid : Nat) (l : List SemUndo) (h : getUndo pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [getUndo] | grind (splits := 20) [getUndo, Option.isSome]
theorem removeUndo_gm (pid : Nat) (l : List SemUndo) (x : SemUndo) (h : x ∈ removeUndo pid l) : x ∈ l := by
  induction l <;> first | grind [removeUndo] | grind (splits := 20) [removeUndo, Option.isSome]
theorem removeUndo_gk (pid : Nat) (l : List SemUndo) (x : SemUndo) (h : x ∈ l) (hc : ¬(x.pid == pid)) : x ∈ removeUndo pid l := by
  induction l <;> first | grind [removeUndo] | grind (splits := 20) [removeUndo, Option.isSome]
theorem removeUndo_getUndo_gl (pid : Nat) (l : List SemUndo) (h : (getUndo pid l).isSome = true) : (removeUndo pid l).length + 1 = l.length := by
  induction l <;> first | grind [removeUndo, getUndo, Option.isSome] | grind (splits := 20) [removeUndo, getUndo, Option.isSome, Option.isSome]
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
theorem NoDupNat_pid_ap_id (a : SemUndo) (l : List SemUndo) (h : NoDupNat (l.map (·.pid))) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeUndo_pid_s_hh (pid : Nat) (l : List SemUndo) : ((removeUndo pid l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [removeUndo]
  | cons a0 t ih =>
    simp only [removeUndo, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_pid_removeUndo_id (pid : Nat) (l : List SemUndo) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((removeUndo pid l).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeUndo_pid_s_hh pid l)
theorem nl (i : Nat) (v : Nat) (l : List Nat) : (setNatAt i v l).length = l.length := by
  induction l generalizing i with
  | nil => simp [setNatAt, setIntAt]
  | cons a t ih => cases i <;> simp [setNatAt, ih]
theorem nm (i : Nat) (v x : Nat) (l : List Nat) (h : x ∈ setNatAt i v l) : x = v ∨ x ∈ l := by
  induction l generalizing i with
  | nil => simp [setNatAt] at h
  | cons a t ih =>
    cases i with
    | zero => simp only [setNatAt] at h; rcases List.mem_cons.1 h with h | h
              · exact Or.inl h
              · exact Or.inr (by simp [h])
    | succ j => simp only [setNatAt] at h; rcases List.mem_cons.1 h with h | h
                · exact Or.inr (by simp [h])
                · rcases ih j h with h | h
                  · exact Or.inl h
                  · exact Or.inr (by simp [h])
theorem zl (i : Nat) (v : Int) (l : List Int) : (setIntAt i v l).length = l.length := by
  induction l generalizing i with
  | nil => simp [setNatAt, setIntAt]
  | cons a t ih => cases i <;> simp [setIntAt, ih]
theorem zm (i : Nat) (v x : Int) (l : List Int) (h : x ∈ setIntAt i v l) : x = v ∨ x ∈ l := by
  induction l generalizing i with
  | nil => simp [setIntAt] at h
  | cons a t ih =>
    cases i with
    | zero => simp only [setIntAt] at h; rcases List.mem_cons.1 h with h | h
              · exact Or.inl h
              · exact Or.inr (by simp [h])
    | succ j => simp only [setIntAt] at h; rcases List.mem_cons.1 h with h | h
                · exact Or.inr (by simp [h])
                · rcases ih j h with h | h
                  · exact Or.inl h
                  · exact Or.inr (by simp [h])

def BA (m : Nat) (l : List Int) : Prop := ∀ a ∈ l, -(Int.ofNat m) ≤ a ∧ a ≤ Int.ofNat m
theorem ta (m : Nat) (sops : List SemBuf) : ∀ vals adjs v' a', tryAtomicSemop m vals adjs sops = some (v', a') → (∀ v ∈ vals, v ≤ m) → BA m adjs → v'.length = vals.length ∧ a'.length = adjs.length ∧ (∀ v ∈ v', v ≤ m) ∧ BA m a' := by
  induction sops with
  | nil => intro vals adjs v' a' h h1 h2; simp only [tryAtomicSemop, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, h1, h2⟩
  | cons o t ih =>
    intro vals adjs v' a' h h1 h2; simp only [tryAtomicSemop] at h
    split at h
    · rename_i vv aa _ _; split at h
      · split at h
        · exact ih _ _ _ _ h h1 h2
        · cases h
      · split at h
        · cases h
        · rename_i c
          have b : ∀ x ∈ setNatAt o.semNum (Int.ofNat vv + o.semOp).toNat vals, x ≤ m := by
            intro x hx; rcases nm _ _ _ _ hx with q | q
            · rw [q]; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.ofNat_eq_natCast] at c ⊢; exact (by omega)
            · exact h1 x q
          split at h
          · split at h
            · cases h
            · rename_i d
              have e : BA m (setIntAt o.semNum (aa - o.semOp) adjs) := by
                intro x hx; rcases zm _ _ _ _ hx with q | q
                · rw [q]; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at d; omega
                · exact h2 x q
              have r := ih _ _ _ _ h b e; rw [nl, zl] at r; exact r
          · have r := ih _ _ _ _ h b h2; rw [nl] at r; exact r
    · cases h
theorem gu (k : Nat) (l : List SemUndo) (u : SemUndo) (h : getUndo k l = some u) : u ∈ l ∧ u.pid = k := by
  induction l with
  | nil => simp [getUndo] at h
  | cons a t ih => simp only [getUndo] at h; split at h
                   · rename_i c; cases h; simp at c; exact ⟨by simp, c⟩
                   · obtain ⟨p, q⟩ := ih h; exact ⟨by simp [p], q⟩
theorem mz (m n : Nat) : (mkZeroAdjs n).length = n ∧ BA m (mkZeroAdjs n) := by
  induction n with
  | zero => exact ⟨rfl, by simp [BA, mkZeroAdjs]⟩
  | succ k ih => refine ⟨by simp [mkZeroAdjs, ih.1], ?_⟩; intro a ha; simp only [mkZeroAdjs] at ha; rcases List.mem_cons.1 ha with h | h
                 · rw [h]; simp only [Int.ofNat_eq_natCast]; omega
                 · exact ih.2 a h
theorem cu (s : SemState) (p : Nat) (hv : ValidSem s) : (match getUndo p s.undos with | some u => u.adjs | none => mkZeroAdjs s.nsems).length = s.nsems ∧ BA s.semvmx (match getUndo p s.undos with | some u => u.adjs | none => mkZeroAdjs s.nsems) := by
  split
  · rename_i u h; exact hv.2.2.2 u (gu _ _ _ h).1
  · exact mz _ _
theorem um (x u : SemUndo) (l : List SemUndo) (h : x ∈ upsertUndo u l) : x = u ∨ x ∈ l := by
  induction l with
  | nil => simp [upsertUndo] at h; exact Or.inl h
  | cons a t ih => simp only [upsertUndo] at h; split at h <;> grind
theorem ud (u : SemUndo) (l : List SemUndo) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((upsertUndo u l).map (·.pid)) := by
  induction l with
  | nil => simp [upsertUndo, NoDupNat]
  | cons a t ih =>
    simp only [List.map_cons, NoDupNat] at h; simp only [upsertUndo]; split
    · rename_i c; simp at c; simp only [List.map_cons, NoDupNat]; rw [← c]; exact h
    · rename_i c; simp at c; simp only [List.map_cons, NoDupNat]; refine ⟨?_, ih h.2⟩
      intro q; obtain ⟨y, h1, h2⟩ := List.mem_map.1 q; rcases um _ _ _ h1 with e | e
      · rw [e] at h2; exact c h2.symm
      · exact h.1 (List.mem_map.2 ⟨y, e, h2⟩)
theorem rm (k : Nat) (x : SemUndo) (l : List SemUndo) (h : x ∈ removeUndo k l) : x ∈ l := by
  induction l with
  | nil => simp [removeUndo] at h
  | cons a t ih => simp only [removeUndo] at h; split at h <;> grind
theorem rd (k : Nat) (l : List SemUndo) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((removeUndo k l).map (·.pid)) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    simp only [List.map_cons, NoDupNat] at h; simp only [removeUndo]; split
    · exact h.2
    · simp only [List.map_cons, NoDupNat]; refine ⟨?_, ih h.2⟩
      intro q; obtain ⟨y, h1, h2⟩ := List.mem_map.1 q; exact h.1 (List.mem_map.2 ⟨y, rm _ _ _ h1, h2⟩)
theorem ap (m : Nat) (l : List Nat) : ∀ a, (∀ v ∈ l, v ≤ m) → (applyUndoAdjs m l a).length = l.length ∧ ∀ v ∈ applyUndoAdjs m l a, v ≤ m := by
  induction l with
  | nil => intro a h; exact ⟨rfl, h⟩
  | cons b t ih =>
    intro a h; cases a with
    | nil => exact ⟨rfl, h⟩
    | cons c r =>
      have q := ih r (fun v hv => h v (by simp [hv])); refine ⟨by simp [applyUndoAdjs, q.1], ?_⟩
      intro v hv; simp only [applyUndoAdjs] at hv; rcases List.mem_cons.1 hv with e | e
      · rw [e]; simp only [clampNat, Int.ofNat_eq_natCast]; split
        · omega
        · split <;> omega
      · exact q.2 v e
theorem step_ok (s : SemState) (op : SemOp) (h : ValidSem s) : ValidSem (stepSem s op) := by
  cases op with
  | semop p sops =>
    simp only [stepSem]; split
    · exact h
    · rename_i v' a' e
      have c := cu s p h; have r := ta _ _ _ _ _ _ e h.2.1 c.2
      refine ⟨r.1.trans h.1, r.2.2.1, ?_, ?_⟩
      · dsimp only; split
        · exact ud _ _ h.2.2.1
        · exact h.2.2.1
      · dsimp only; split
        · intro u hu; rcases um _ _ _ hu with q | q
          · rw [q]; exact ⟨r.2.1.trans c.1, r.2.2.2⟩
          · exact h.2.2.2 u q
        · exact h.2.2.2
  | setval n v =>
    simp only [stepSem]; split
    · exact h
    · rename_i c; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at c
      refine ⟨(nl _ _ _).trans h.1, ?_, ?_, ?_⟩
      · intro x hx; rcases nm _ _ _ _ hx with q | q
        · rw [q]; dsimp only; omega
        · exact h.2.1 x q
      · dsimp only; rw [List.map_map]; exact h.2.2.1
      · intro u hu; obtain ⟨y, h1, h2⟩ := List.mem_map.1 hu; have g := h.2.2.2 y h1; rw [← h2]
        refine ⟨(zl _ _ _).trans g.1, ?_⟩; intro a ha; rcases zm _ _ _ _ ha with q | q
        · rw [q]; dsimp only [Int.ofNat_eq_natCast]; omega
        · exact g.2 a q
  | exitSem p =>
    simp only [stepSem]; split
    · exact h
    · have q := fun a => ap s.semvmx s.vals a h.2.1
      exact ⟨(q _).1.trans h.1, (q _).2, rd _ _ h.2.2.1, fun u hu => h.2.2.2 u (rm _ _ _ hu)⟩
def zf (v : Nat) (a : Int) : Int := (v : Int) + a
theorem zs (i : Nat) (x : Nat) (b : Int) (l : List Nat) : ∀ (i : Nat) (r : List Int) (v : Nat) (a : Int), getNatAt i l = some v → getIntAt i r = some a → (x : Int) + b = v + a → List.zipWith zf (setNatAt i x l) (setIntAt i b r) = List.zipWith zf l r := by
  induction l with
  | nil => intro i r v a h; simp [getNatAt] at h
  | cons c t ih =>
    intro i r v a h1 h2 h3; cases r with
    | nil => simp [getIntAt] at h2
    | cons d r =>
      cases i with
      | zero => simp only [getNatAt, getIntAt, Option.some.injEq] at h1 h2; subst h1; subst h2; simp only [setNatAt, setIntAt, List.zipWith_cons_cons, zf, h3]
      | succ j => simp only [getNatAt, getIntAt] at h1 h2; simp only [setNatAt, setIntAt, List.zipWith_cons_cons, ih j r v a h1 h2 h3]
theorem tz (m : Nat) (sops : List SemBuf) : ∀ vals adjs v' a', (∀ o ∈ sops, o.semUndo = true) → tryAtomicSemop m vals adjs sops = some (v', a') → List.zipWith zf v' a' = List.zipWith zf vals adjs := by
  induction sops with
  | nil => intro vals adjs v' a' _ h; simp only [tryAtomicSemop, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | cons o t ih =>
    intro vals adjs v' a' hu h; have hu2 : ∀ o ∈ t, o.semUndo = true := fun o ho => hu o (by simp [ho])
    simp only [tryAtomicSemop, hu o (by simp), if_true] at h
    split at h
    · rename_i v a h1 h2; split at h
      · split at h
        · exact ih _ _ _ _ hu2 h
        · cases h
      · split at h
        · cases h
        · rename_i c; split at h
          · cases h
          · rw [ih _ _ _ _ hu2 h]; refine zs 0 _ _ _ _ _ _ _ h1 h2 ?_
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.ofNat_eq_natCast] at c ⊢; omega
    · cases h
theorem az (m : Nat) (o : List Nat) : ∀ (v : List Nat) (a : List Int), v.length = a.length → (∀ x ∈ o, x ≤ m) → List.zipWith zf v a = o.map Int.ofNat → applyUndoAdjs m v a = o := by
  induction o with
  | nil => intro v a h1 _ h; cases v with
           | nil => rfl
           | cons b t => cases a <;> simp at h h1
  | cons x t ih =>
    intro v a h1 h2 h; cases v with
    | nil => simp at h
    | cons b l => cases a with
      | nil => simp at h
      | cons c r =>
        simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, zf, Int.ofNat_eq_natCast] at h
        simp only [applyUndoAdjs, ih l r (by simpa using h1) (fun y hy => h2 y (by simp [hy])) h.2, List.cons.injEq, and_true, clampNat, Int.ofNat_eq_natCast]
        have := h2 x (by simp); have := h.1; split
        · omega
        · split <;> omega
theorem z0 (l : List Nat) : List.zipWith zf l (mkZeroAdjs l.length) = l.map Int.ofNat := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [mkZeroAdjs, zf, ih]
theorem gn (k : Nat) (l : List SemUndo) (u : SemUndo) (hu : u.pid = k) (h : getUndo k l = none) : getUndo k (upsertUndo u l) = some u ∧ removeUndo k (upsertUndo u l) = l := by
  induction l with
  | nil => simp [upsertUndo, getUndo, removeUndo, hu]
  | cons a t ih =>
    simp only [getUndo] at h; split at h
    · cases h
    · rename_i c; have r := ih h; simp only [upsertUndo, hu, c, Bool.false_eq_true, if_false, getUndo, removeUndo, r.1, r.2, and_self]
theorem c4 (s : SemState) (p : Nat) (sops : List SemBuf) (v' : List Nat) (a' : List Int) (hv : ValidSem s) (hn : getUndo p s.undos = none) (hu : ∀ o ∈ sops, o.semUndo = true) (ht : tryAtomicSemop s.semvmx s.vals (mkZeroAdjs s.nsems) sops = some (v', a')) : (stepSem (stepSem s (.semop p sops)) (.exitSem p)).vals = s.vals ∧ getUndo p (stepSem (stepSem s (.semop p sops)) (.exitSem p)).undos = none := by
  have r := ta _ _ _ _ _ _ ht hv.2.1 (mz _ _).2
  have q := tz _ _ _ _ _ _ hu ht
  rw [← hv.1, z0] at q
  cases sops with
  | nil => simp only [tryAtomicSemop, Option.some.injEq, Prod.mk.injEq] at ht; obtain ⟨rfl, rfl⟩ := ht; simp [stepSem, hn, tryAtomicSemop]
  | cons o t =>
    have e : ((o :: t).any (·.semUndo)) = true := by simp [hu o (by simp)]
    have g := gn p s.undos ⟨p, a'⟩ rfl hn
    simp only [stepSem, hn, ht, e, if_true, g.1, g.2, and_true]
    exact az _ _ _ _ (by rw [r.1, r.2.1, (mz s.semvmx _).1, hv.1]) hv.2.1 q


theorem run_ok (ops : List SemOp) : ∀ s, ValidSem s → ValidSem (runSem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initVals : List Nat) (semvmx : Nat) : ValidSem (initSem initVals semvmx) := by
  first | (simp [ValidSem, initSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]; done) | grind [ValidSem, initSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4] | (simp [ValidSem, initSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]; omega)
theorem reach_ok (initVals : List Nat) (semvmx : Nat) (ops : List SemOp) : ValidSem (runSem (initSem initVals semvmx) ops) := run_ok ops _ (init_ok initVals semvmx)
grind_pattern reach_ok => runSem (initSem initVals semvmx) ops

theorem mx1 (s : SemState) (o : SemOp) : (stepSem s o).semvmx = s.semvmx := by
  cases o <;> simp only [stepSem] <;> split <;> rfl
theorem mx (ops : List SemOp) : ∀ s : SemState, (runSem s ops).semvmx = s.semvmx := by
  induction ops with
  | nil => intro s; rfl
  | cons o t ih => intro s; exact (ih _).trans (mx1 s o)
--nohint mx1

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSem, initSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]; done) | grind [ValidSem, initSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4] | (simp [ValidSem, initSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]; omega))
  · rename_i iv m ops v h
    have q := (reach_ok iv m ops).2.1 v h
    rw [mx] at q; exact q
  · grind [ValidSem, stepSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]
  · grind [ValidSem, stepSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]
  · grind [ValidSem, stepSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]
  · grind [ValidSem, stepSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]
  · grind [ValidSem, stepSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]
  · grind [ValidSem, stepSem, NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getNatAt, setNatAt, getIntAt, setIntAt, mkZeroAdjs, getUndo, upsertUndo, removeUndo, clampNat, applyUndoAdjs, tryAtomicSemop, getUndo_mem, getUndo_none, getUndo_isNone, removeUndo_len, removeUndo_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getUndo_gs, getUndo_gn, removeUndo_gm, removeUndo_gk, removeUndo_getUndo_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_removeUndo_id, nl, nm, zl, zm, ta, gu, mz, cu, um, ud, rm, rd, ap, tz, az, z0, gn, c4]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
