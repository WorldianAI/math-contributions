/-
  AutoPrize (autoprize.org), problem linux-rcu-tree-gp-qs-reader-grace-period-safety
  Accepted 2026-12-31, proof id 60121, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findCpu_mem (k : Nat) (l : List CpuState) (e : CpuState) (h : findCpu k l = some e) : e ∈ l ∧ e.cpu = k := by
  induction l <;> first | grind [findCpu] | grind (splits := 20) [findCpu, Option.isSome]
theorem findCpu_none (k : Nat) (l : List CpuState) (h : findCpu k l = none) : ∀ e ∈ l, e.cpu ≠ k := by
  induction l <;> first | grind [findCpu] | grind (splits := 20) [findCpu, Option.isSome]
theorem findCpu_isNone (k : Nat) (l : List CpuState) (h : (findCpu k l).isSome = false) : findCpu k l = none := by
  induction l <;> first | grind [findCpu, Option.isSome] | grind (splits := 20) [findCpu, Option.isSome, Option.isSome]
theorem updateCpu_len_le (cpu : Nat) (f : CpuState → CpuState) (l : List CpuState) : (updateCpu cpu f l).length ≤ l.length := by
  induction l <;> first | grind [updateCpu] | grind (splits := 20) [updateCpu, Option.isSome]
theorem updateCpu_len_eq (cpu : Nat) (f : CpuState → CpuState) (l : List CpuState) : (updateCpu cpu f l).length = l.length := by
  induction l <;> first | grind [updateCpu] | grind (splits := 20) [updateCpu, Option.isSome]
theorem clearAllQs_len_le  (l : List CpuState) : (clearAllQs  l).length ≤ l.length := by
  induction l <;> first | grind [clearAllQs] | grind (splits := 20) [clearAllQs, Option.isSome]
theorem clearAllQs_len_eq  (l : List CpuState) : (clearAllQs  l).length = l.length := by
  induction l <;> first | grind [clearAllQs] | grind (splits := 20) [clearAllQs, Option.isSome]
theorem findCpu_gs (cpu : Nat) (l : List CpuState) (x : CpuState) (h : findCpu cpu l = some x) : x ∈ l ∧ (x.cpu == cpu) := by
  induction l <;> first | grind [findCpu] | grind (splits := 20) [findCpu, Option.isSome]
theorem findCpu_gn (cpu : Nat) (l : List CpuState) (h : findCpu cpu l = none) : ∀ x ∈ l, ¬(x.cpu == cpu) := by
  induction l <;> first | grind [findCpu] | grind (splits := 20) [findCpu, Option.isSome]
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
theorem updateCpu_yw (cpu0 : Nat) (f0 : CpuState → CpuState) (l : List CpuState) (x : CpuState) (h : x ∈ updateCpu cpu0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateCpu] at h
  | cons a0 t ih => simp only [updateCpu] at h; grind
theorem updateCpu_yz_hh (cpu0 : Nat) (f0 : CpuState → CpuState) (l : List CpuState) (h : ∀ y ∈ l, y.cpu ≠ cpu0) : updateCpu cpu0 f0 l = l := by
  induction l with
  | nil => simp [updateCpu]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateCpu, *]
theorem updateCpu_cpu_yk_hh (cpu0 : Nat) (f0 : CpuState → CpuState) (l : List CpuState) (hf : ∀ y, (f0 y).cpu = y.cpu) (hn : (l.map (·.cpu)).Nodup) (x : CpuState) (h : x ∈ updateCpu cpu0 f0 l) : (x ∈ l ∧ x.cpu ≠ cpu0) ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateCpu] at h
  | cons a0 t ih => have hz := updateCpu_yz_hh cpu0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateCpu] at h; grind
theorem updateCpu_findCpu_fs (cpu0 : Nat) (f0 : CpuState → CpuState) (l : List CpuState) (hf : ∀ y, (f0 y).cpu = y.cpu) : findCpu cpu0 (updateCpu cpu0 f0 l) = (findCpu cpu0 l).map f0 := by
  induction l with
  | nil => simp [updateCpu, findCpu]
  | cons a0 t ih => by_cases c : a0.cpu = cpu0 <;> simp [updateCpu, findCpu, c, hf, ih]
theorem updateCpu_findCpu_fo (cpu0 : Nat) (f0 : CpuState → CpuState) (l : List CpuState) (j : Nat) (hf : ∀ y, (f0 y).cpu = y.cpu) (hj : j ≠ cpu0) : findCpu j (updateCpu cpu0 f0 l) = findCpu j l := by
  induction l with
  | nil => simp [updateCpu, findCpu]
  | cons a0 t ih => by_cases c : a0.cpu = cpu0 <;> by_cases c2 : a0.cpu = j <;> first | (simp [updateCpu, findCpu, c, c2, hf, ih]; done) | (simp [updateCpu, findCpu, c, c2, hf, ih] <;> simp_all; done) | grind [updateCpu, findCpu]
theorem findCpu_pk_hh (cpu0 : Nat) (l : List CpuState) (e : CpuState) (h : findCpu cpu0 l = some e) : e ∈ l ∧ (e.cpu == cpu0) := by
  induction l generalizing e with
  | nil => simp [findCpu] at h
  | cons a0 t ih => first | grind [findCpu] | (simp only [findCpu] at h; (repeat' split at h) <;> grind)
grind_pattern findCpu_pk_hh => findCpu cpu0 l, some e
theorem findCpu_pk (cpu0 : Nat) (l : List CpuState) (e : CpuState) (h : findCpu cpu0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findCpu] at h
  | cons a0 t ih => first | grind [findCpu] | (simp only [findCpu] at h; (repeat' split at h) <;> grind)
theorem updateCpu_mp_hh (cpu0 : Nat) (f0 : CpuState → CpuState) (l : List CpuState) : updateCpu cpu0 f0 l = l.map (fun y => (if y.cpu == cpu0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateCpu, List.map_cons, ih]
theorem updateCpu_mp_e_hh (cpu0 : Nat) (f0 : CpuState → CpuState) (l : List CpuState) (x : CpuState) (h : x ∈ updateCpu cpu0 f0 l) : ∃ y ∈ l, x = (if y.cpu == cpu0 then f0 y else y) := by
  rw [updateCpu_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateCpu_mp_e_hh => x ∈ updateCpu cpu0 f0 l
theorem clearAllQs_mp_hh  (l : List CpuState) : clearAllQs l = l.map (fun y => { y with qsReported := false }) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [clearAllQs, List.map_cons, ih]
theorem clearAllQs_mp_e_hh  (l : List CpuState) (x : CpuState) (h : x ∈ clearAllQs l) : ∃ y ∈ l, x = { y with qsReported := false } := by
  rw [clearAllQs_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern clearAllQs_mp_e_hh => x ∈ clearAllQs l
--auto
theorem ue (k : Nat) (f : CpuState → CpuState) (l : List CpuState) : updateCpu k f l = l.map (fun c => if c.cpu == k then f c else c) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateCpu, List.map_cons, ih]
theorem um (k : Nat) (f : CpuState → CpuState) (hf : ∀ x, (f x).cpu = x.cpu) (l : List CpuState) (h : ∀ i (c : CpuState), l[i]? = some c → c.cpu = i) : ∀ i (c : CpuState), (updateCpu k f l)[i]? = some c → c.cpu = i := by
  intro i c hc; rw [ue, List.getElem?_map] at hc
  cases e : l[i]? with
  | none => rw [e] at hc; simp at hc
  | some y => rw [e] at hc; simp only [Option.map_some, Option.some.injEq] at hc; have := h i y e; rw [← hc]; split
              · rw [hf]; exact this
              · exact this
theorem uq (k : Nat) (f : CpuState → CpuState) (l : List CpuState) (c : CpuState) (h : c ∈ updateCpu k f l) : ∃ y ∈ l, c = f y ∨ c = y := by
  rw [ue] at h; obtain ⟨y, h1, h2⟩ := List.mem_map.1 h; refine ⟨y, h1, ?_⟩; split at h2
  · exact Or.inl h2.symm
  · exact Or.inr h2.symm
theorem ic (n : Nat) : (initCpusAux n).length = n ∧ (∀ i (c : CpuState), (initCpusAux n)[i]? = some c → c.cpu = i) ∧ ∀ c ∈ initCpusAux n, c.readDepth = 0 ∧ c.readerGp = none ∧ c.qsReported = false := by
  induction n with
  | zero => simp [initCpusAux]
  | succ n ih => refine ⟨by simp [initCpusAux, ih.1], fun i c hc => ?_, fun c hc => ?_⟩
                 · simp only [initCpusAux, List.getElem?_append, ih.1] at hc; split at hc
                   · exact ih.2.1 i c hc
                   · have : i - n = 0 := by
                       cases g : i - n with
                       | zero => rfl
                       | succ j => rw [g] at hc; simp at hc
                     rw [this] at hc; simp at hc; rw [← hc]; simp only; omega
                 · rcases List.mem_append.1 hc with q | q
                   · exact ih.2.2 c q
                   · rw [List.mem_singleton.1 q]; exact ⟨rfl, rfl, rfl⟩
theorem iv (n : Nat) : ValidRcu (initRcu n) := by
  have m := ic n
  refine ⟨m.2.1, fun c hc => ?_, (fun z => by cases z), by simp [initRcu], rfl, rfl⟩
  have := m.2.2 c hc; exact ⟨by simp [this], fun g z => by rw [this.2.1] at z; cases z⟩
theorem fc (k : Nat) (l : List CpuState) (c : CpuState) (h : findCpu k l = some c) : c ∈ l ∧ c.cpu = k := by
  induction l with
  | nil => simp [findCpu] at h
  | cons a t ih => simp only [findCpu] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem uz (k : Nat) (f : CpuState → CpuState) (l : List CpuState) (c : CpuState) (h : c ∈ updateCpu k f l) : ∃ y ∈ l, (y.cpu = k ∧ c = f y) ∨ c = y := by
  rw [ue] at h; obtain ⟨y, h1, h2⟩ := List.mem_map.1 h; refine ⟨y, h1, ?_⟩; split at h2
  · rename_i d; simp at d; exact Or.inl ⟨d, h2.symm⟩
  · exact Or.inr h2.symm
theorem ui (l : List CpuState) (h : ∀ i (c : CpuState), l[i]? = some c → c.cpu = i) (a b : CpuState) (ha : a ∈ l) (hb : b ∈ l) (e : a.cpu = b.cpu) : a = b := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha; obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
  have p := h i a hi; have q := h j b hj; have : i = j := by omega
  subst this; rw [hi] at hj; exact Option.some.inj hj
theorem ce (l : List CpuState) : clearAllQs l = l.map (fun c => { c with qsReported := false }) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [clearAllQs, List.map_cons, ih]
theorem ci (l : List CpuState) (h : ∀ i (c : CpuState), l[i]? = some c → c.cpu = i) : ∀ i (c : CpuState), (clearAllQs l)[i]? = some c → c.cpu = i := by
  intro i c hc; rw [ce, List.getElem?_map] at hc
  cases e : l[i]? with
  | none => rw [e] at hc; simp at hc
  | some y => rw [e] at hc; simp only [Option.map_some, Option.some.injEq] at hc; rw [← hc]; exact h i y e
theorem fp (g : Nat) (l : List RcuCb) : (l.filter (fun cb => decide (g < cb.targetGp))).length + (l.filter (fun cb => decide (cb.targetGp ≤ g))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons, decide_eq_true_eq]; by_cases c : g < a.targetGp
                   · rw [if_pos c, if_neg (by omega)]; simp only [List.length_cons]; omega
                   · rw [if_neg c, if_pos (by omega)]; simp only [List.length_cons]; omega
--nohint fc
--nohint uz
--nohint ui
--nohint ce
--nohint ci
--nohint fp
--nohint ue
--nohint um
--nohint uq
--nohint ic
--nohint iv

set_option maxHeartbeats 0 in
theorem step_ok (s : RcuState) (op : RcuOp) (h : ValidRcu s) : ValidRcu (stepRcu s op) := by
  simp only [ValidRcu] at h
  cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRcu]); (repeat' apply And.intro)))
  · exact um _ _ (by intro x; split <;> rfl) _ h.1
  · intro c hc; obtain ⟨y, y1, y2⟩ := uq _ _ _ _ hc; have v := h.2.1 y y1; rcases y2 with z | z
    · rw [z]; split
      · exact ⟨by simp, fun g e => by simp only [Option.some.injEq] at e; omega⟩
      · rename_i d; simp at d; exact ⟨⟨fun e => by simp at e, fun e => absurd (v.1.2 e) d⟩, v.2⟩
    · rw [z]; exact v
  · grind [findCpu, updateCpu, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]
  · grind [findCpu, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_gs, findCpu_gn, findCpu_pk]
  · omega
  · omega
  · exact um _ _ (by intro x; split <;> rfl) _ h.1
  · intro c hc; obtain ⟨y, y1, y2⟩ := uq _ _ _ _ hc; have v := h.2.1 y y1; rcases y2 with z | z
    · rw [z]; split
      · exact ⟨by simp, fun g e => by simp only [Option.some.injEq] at e; omega⟩
      · rename_i d; simp at d; exact ⟨⟨fun e => by simp at e, fun e => absurd (v.1.2 e) d⟩, v.2⟩
    · rw [z]; exact v
  · grind [findCpu, updateCpu, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]
  · grind [findCpu, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_gs, findCpu_gn, findCpu_pk]
  · omega
  · omega
  · exact um _ _ (by intro x; split <;> rfl) _ h.1
  · intro c hc; obtain ⟨y, y1, y2⟩ := uq _ _ _ _ hc; have v := h.2.1 y y1; rcases y2 with z | z
    · rw [z]; split
      · exact ⟨by simp, fun g e => by cases e⟩
      · rename_i d; simp at d; exact ⟨⟨fun e => v.1.1 (by simp only at e; omega), fun e => by have := v.1.2 e; simp only; omega⟩, v.2⟩
    · rw [z]; exact v
  · grind [findCpu, updateCpu, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]
  · grind [findCpu, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_gs, findCpu_gn, findCpu_pk]
  · omega
  · omega
  · exact ci _ h.1
  · grind [clearAllQs, clearAllQs_len_le, clearAllQs_len_eq]
  · grind [clearAllQs, clearAllQs_len_le, clearAllQs_len_eq]
  · grind []
  · omega
  · omega
  · exact um _ _ (by intro x; rfl) _ h.1
  · grind [findCpu, updateCpu, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]
  · rename_i k _ _ b e d; simp at d; intro gp c hc hq g hg; obtain ⟨y, y1, y2⟩ := uz _ _ _ _ hc; rcases y2 with z | z
    · have m := fc _ _ _ e; have := ui _ h.1 y b y1 m.1 (by rw [z.1, m.2]); subst this
      have n := (h.2.1 y y1).1.1 d; rw [z.2] at hg; simp only at hg; rw [n] at hg; cases hg
    · subst z; exact h.2.2.1 gp c y1 hq g hg
  · grind [findCpu, findCpu_mem, findCpu_none, findCpu_isNone, findCpu_gs, findCpu_gn, findCpu_pk]
  · omega
  · omega
  · exact ci _ h.1
  · grind [clearAllQs, clearAllQs_len_le, clearAllQs_len_eq]
  · grind [clearAllQs, clearAllQs_len_le, clearAllQs_len_eq]
  · grind []
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · omega
  · have := fp s.gpSeq s.pendingCbs; have := h.2.2.2.2.2; rw [List.length_append]; omega
theorem run_ok (ops : List RcuOp) : ∀ s, ValidRcu s → ValidRcu (runRcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (iv _)
  · grind [ValidRcu, stepRcu, initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]
  · grind [ValidRcu, stepRcu, initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]
  · grind [ValidRcu, stepRcu, initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [initCpusAux, findCpu, updateCpu, clearAllQs, findCpu_mem, findCpu_none, findCpu_isNone, updateCpu_len_le, updateCpu_len_eq, clearAllQs_len_le, clearAllQs_len_eq, findCpu_gs, findCpu_gn, updateCpu_yw, updateCpu_findCpu_fs, updateCpu_findCpu_fo, findCpu_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
