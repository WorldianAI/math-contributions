/-
  AutoPrize (autoprize.org), problem linux-kernel-exit-wait4-subreaper-wnohang
  Accepted 2026-12-31, proof id 60131, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getProc_mem (k : Nat) (l : List Proc) (e : Proc) (h : getProc k l = some e) : e ∈ l ∧ e.pid = k := by
  induction l <;> first | grind [getProc] | grind (splits := 20) [getProc, Option.isSome]
theorem getProc_none (k : Nat) (l : List Proc) (h : getProc k l = none) : ∀ e ∈ l, e.pid ≠ k := by
  induction l <;> first | grind [getProc] | grind (splits := 20) [getProc, Option.isSome]
theorem getProc_isNone (k : Nat) (l : List Proc) (h : (getProc k l).isSome = false) : getProc k l = none := by
  induction l <;> first | grind [getProc, Option.isSome] | grind (splits := 20) [getProc, Option.isSome, Option.isSome]
theorem mapProc_mem (k : Nat) (fn : Proc → Proc) (l : List Proc) (x : Proc) (h : x ∈ mapProc k fn l) : x ∈ l ∨ ∃ e, getProc k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getProc, mapProc] | grind (splits := 20) [getProc, mapProc, Option.isSome]
theorem mapProc_same (k : Nat) (fn : Proc → Proc) (l : List Proc) (hf : ∀ e, (fn e).pid = e.pid) : getProc k (mapProc k fn l) = (getProc k l).map fn := by
  induction l <;> first | grind [getProc, mapProc] | grind (splits := 20) [getProc, mapProc, Option.isSome]
theorem mapProc_other (k j : Nat) (fn : Proc → Proc) (l : List Proc) (hf : ∀ e, (fn e).pid = e.pid) (h : j ≠ k) : getProc j (mapProc k fn l) = getProc j l := by
  induction l <;> first | grind [getProc, mapProc] | grind (splits := 20) [getProc, mapProc, Option.isSome]
theorem mapProc_length (k : Nat) (fn : Proc → Proc) (l : List Proc) : (mapProc k fn l).length = l.length := by
  induction l <;> first | grind [mapProc] | grind (splits := 20) [mapProc, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getProc_gs (pid : Nat) (l : List Proc) (x : Proc) (h : getProc pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [getProc] | grind (splits := 20) [getProc, Option.isSome]
theorem getProc_gn (pid : Nat) (l : List Proc) (h : getProc pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [getProc] | grind (splits := 20) [getProc, Option.isSome]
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
theorem NoDupNat_pid_ap_id (a : Proc) (l : List Proc) (h : NoDupNat (l.map (·.pid))) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapProc_pid_s_hh (pid : Nat) (f : Proc → Proc) (l : List Proc) (hf_f : ∀ x, (f x).pid = x.pid) : ((mapProc pid f l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [mapProc]
  | cons a0 t ih =>
    simp only [mapProc, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_pid_mapProc_id (pid : Nat) (f : Proc → Proc) (l : List Proc) (hf_f : ∀ x, (f x).pid = x.pid) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((mapProc pid f l).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapProc_pid_s_hh pid f l hf_f)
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
theorem NoDupNat_Proc_pid_uq_hh (l : List Proc) (hn : NoDupNat (l.map (·.pid))) (x y : Proc) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Proc_pid_ax_hh (l : List Proc) (a : Proc) (hn : NoDupNat (l.map (·.pid))) (h : ∀ y ∈ l, y.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem mapProc_yw (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (x : Proc) (h : x ∈ mapProc pid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapProc] at h
  | cons a0 t ih => simp only [mapProc] at h; grind
theorem mapProc_yz_hh (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (h : ∀ y ∈ l, y.pid ≠ pid0) : mapProc pid0 f0 l = l := by
  induction l with
  | nil => simp [mapProc]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapProc, *]
theorem mapProc_pid_yk_hh (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (hf : ∀ y, (f0 y).pid = y.pid) (hn : (l.map (·.pid)).Nodup) (x : Proc) (h : x ∈ mapProc pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapProc] at h
  | cons a0 t ih => have hz := mapProc_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapProc] at h; grind
theorem mapProc_getProc_fs (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (hf : ∀ y, (f0 y).pid = y.pid) : getProc pid0 (mapProc pid0 f0 l) = (getProc pid0 l).map f0 := by
  induction l with
  | nil => simp [mapProc, getProc]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> simp [mapProc, getProc, c, hf, ih]
theorem mapProc_getProc_fo (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (j : Nat) (hf : ∀ y, (f0 y).pid = y.pid) (hj : j ≠ pid0) : getProc j (mapProc pid0 f0 l) = getProc j l := by
  induction l with
  | nil => simp [mapProc, getProc]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> by_cases c2 : a0.pid = j <;> first | (simp [mapProc, getProc, c, c2, hf, ih]; done) | (simp [mapProc, getProc, c, c2, hf, ih] <;> simp_all; done) | grind [mapProc, getProc]
theorem mapProc_NoDupNat_yi_hh (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (y : Proc) (hn : NoDupNat (l.map (·.pid))) (h : y ∈ l) : (y ∈ mapProc pid0 f0 l ∧ y.pid ≠ pid0) ∨ (f0 y ∈ mapProc pid0 f0 l ∧ y.pid = pid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapProc_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pid = pid0
      · exact Or.inr ⟨by simp [mapProc, c], c⟩
      · exact Or.inl ⟨by simp [mapProc, c], c⟩
    · by_cases c : a0.pid = pid0
      · have e : y.pid ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapProc, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapProc, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapProc, c, q.1], q.2⟩
grind_pattern mapProc_NoDupNat_yi_hh => mapProc pid0 f0 l, y ∈ l
theorem mapProc_NoDupNat_ye_hh (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (e x : Proc) (hf : ∀ y, (f0 y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (hm : e ∈ l) (hk : e.pid = pid0) (h : x ∈ mapProc pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapProc_pid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_Proc_pid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapProc_NoDupNat_ye_hh => x ∈ mapProc pid0 f0 l, e ∈ l
theorem mapProc_NoDupNat_yk (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (hf : ∀ y, (f0 y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (x : Proc) (h : x ∈ mapProc pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapProc_pid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getProc_pk_hh (pid0 : Nat) (l : List Proc) (e : Proc) (h : getProc pid0 l = some e) : e ∈ l ∧ (e.pid == pid0) := by
  induction l generalizing e with
  | nil => simp [getProc] at h
  | cons a0 t ih => first | grind [getProc] | (simp only [getProc] at h; (repeat' split at h) <;> grind)
grind_pattern getProc_pk_hh => getProc pid0 l, some e
theorem getProc_pk (pid0 : Nat) (l : List Proc) (e : Proc) (h : getProc pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getProc] at h
  | cons a0 t ih => first | grind [getProc] | (simp only [getProc] at h; (repeat' split at h) <;> grind)
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
--nohint nn
theorem g1 (k : Nat) (l : List Proc) (p : Proc) (h : getProc k l = some p) : p.pid = k ∧ p ∈ l := by
  induction l with
  | nil => simp [getProc] at h
  | cons a t ih => simp only [getProc] at h; split at h
                   · cases h; rename_i c; simp at c; simp [c]
                   · have := ih h; simp [this]
theorem ga (k : Nat) (l m : List Proc) (p : Proc) (h : getProc k l = some p) : getProc k (l ++ m) = some p := by
  induction l with
  | nil => simp [getProc] at h
  | cons a t ih => simp only [getProc, List.cons_append] at *; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem gm (k : Nat) (f : Proc → Proc) (hf : ∀ x, (f x).pid = x.pid) (l : List Proc) : getProc k (l.map f) = (getProc k l).map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, getProc, hf, ih]; split <;> rfl
theorem fr (l : List Proc) (h : ∀ p ∈ l, p.ppid < p.pid) (m : Nat) (hm : 1 < m) (i : Proc) (h1 : getProc 1 l = some i) (h2 : i.state = .running) : ∀ n q, q < m → findReaperFuel n q l < m ∧ ∃ r, getProc (findReaperFuel n q l) l = some r ∧ r.state = .running ∧ (r.pid = 1 ∨ r.isSubreaper = true) := by
  have b : 1 < m ∧ ∃ r, getProc 1 l = some r ∧ r.state = .running ∧ (r.pid = 1 ∨ r.isSubreaper = true) := ⟨hm, i, h1, h2, Or.inl (g1 _ _ _ h1).1⟩
  intro n; induction n with
  | zero => intro q _; exact b
  | succ n ih =>
    intro q hq; simp only [findReaperFuel]; split
    · exact b
    · split
      · exact b
      · rename_i p e; have g := g1 _ _ _ e; split
        · rename_i c; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at c
          refine ⟨by omega, p, by rw [g.1]; exact e, c.1, c.2.symm⟩
        · exact ih _ (by have := h p g.2; omega)
def ex (pid r : Nat) (x : Proc) : Proc := if x.pid == pid then { x with state := .exitZombie } else if x.ppid == pid && x.state != .exitDead then { x with ppid := r } else x
theorem e0 (pid r : Nat) (x : Proc) : (ex pid r x).pid = x.pid := by unfold ex; split <;> (try split) <;> rfl
theorem e1 (pid r : Nat) (x : Proc) (h : x.pid ≠ pid) : (ex pid r x).state = x.state ∧ (ex pid r x).isSubreaper = x.isSubreaper ∧ (ex pid r x).reapedBy = x.reapedBy ∧ (ex pid r x).ppid = if x.ppid = pid ∧ x.state ≠ .exitDead then r else x.ppid := by
  unfold ex; rw [if_neg (by simpa using h)]; split
  · rename_i c; simp at c; simp [c]
  · rename_i c; simp at c; refine ⟨rfl, rfl, rfl, ?_⟩; rw [if_neg]; rintro ⟨a, b⟩; exact b (c a)
def V2 (s : ExitState) : Prop :=
  NoDupNat (s.procs.map (·.pid)) ∧ NoDupNat s.reapedLog ∧ 1 < s.nextPid ∧
  s.reapedLog.length = s.reapCount ∧
  (∃ initP, getProc 1 s.procs = some initP ∧ initP.state = .running ∧ initP.ppid = 0 ∧ initP.isSubreaper = true) ∧
  (∀ p ∈ s.procs, 1 ≤ p.pid ∧ p.pid < s.nextPid ∧ p.ppid < p.pid ∧
    (p.state = .exitDead ↔ p.reapedBy.isSome) ∧
    (p.state = .exitDead ↔ p.pid ∈ s.reapedLog) ∧
    (1 < p.pid → p.state ≠ .exitDead →
      ∃ par, getProc p.ppid s.procs = some par ∧ par.state = .running)) ∧
  (∀ r ∈ s.reapedLog, r < s.nextPid)
theorem v2 (s : ExitState) (h : V2 s) : ValidExit s := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
theorem fk (s : ExitState) (k : Nat) (p : Proc) (h : V2 s) (e : getProc k s.procs = some p) (hr : p.state = .running) : ∀ x ∈ s.procs ++ [{ pid := s.nextPid, ppid := k, state := .running, isSubreaper := false, reapedBy := none }], 1 ≤ x.pid ∧ x.pid < s.nextPid + 1 ∧ x.ppid < x.pid ∧ (x.state = .exitDead ↔ x.reapedBy.isSome) ∧ (x.state = .exitDead ↔ x.pid ∈ s.reapedLog) ∧ (1 < x.pid → x.state ≠ .exitDead → ∃ par, getProc x.ppid (s.procs ++ [{ pid := s.nextPid, ppid := k, state := .running, isSubreaper := false, reapedBy := none }]) = some par ∧ par.state = .running) := by
  intro x hx; rcases List.mem_append.1 hx with g | g
  · have v := h.2.2.2.2.2.1 x g; refine ⟨v.1, by omega, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, fun a b => ?_⟩
    obtain ⟨r, r1, r2⟩ := v.2.2.2.2.2 a b; exact ⟨r, ga _ _ _ _ r1, r2⟩
  · simp only [List.mem_singleton] at g; subst g; have q := g1 _ _ _ e; have v := h.2.2.2.2.2.1 p q.2; have n := h.2.2.1
    refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp, ?_, fun _ _ => ⟨p, ga _ _ _ _ e, hr⟩⟩
    constructor
    · intro z; cases z
    · intro z; have := h.2.2.2.2.2.2 _ z; simp only at this; omega
theorem de (s : ExitState) (k : Nat) (p : Proc) (h : ValidExit s) (e : getProc k s.procs = some p) (hk : 1 < k) (hr : p.state = .running) : ∀ r, r = findReaperFuel s.procs.length p.ppid s.procs → (NoDupNat ((s.procs.map (ex k r)).map (fun x => x.pid))) ∧ (∃ i, getProc 1 (s.procs.map (ex k r)) = some i ∧ i.state = .running ∧ i.ppid = 0 ∧ i.isSubreaper = true) ∧ (∀ x ∈ s.procs.map (ex k r), 1 ≤ x.pid ∧ x.pid < s.nextPid ∧ x.ppid < x.pid ∧ (x.state = .exitDead ↔ x.reapedBy.isSome) ∧ (x.state = .exitDead ↔ x.pid ∈ s.reapedLog) ∧ (1 < x.pid → x.state ≠ .exitDead → ∃ par, getProc x.ppid (s.procs.map (ex k r)) = some par ∧ par.state = .running)) ∧ (∀ c d, getProc c s.procs = some d → d.ppid = k → d.state ≠ .exitDead → ∃ c' r', getProc c (s.procs.map (ex k r)) = some c' ∧ getProc c'.ppid (s.procs.map (ex k r)) = some r' ∧ r'.state = .running ∧ (r'.pid = 1 ∨ r'.isSubreaper = true)) := by
  intro r hre; obtain ⟨i, i1, i2, i3, i4⟩ := h.2.2.2.2.1; have A := h.2.2.2.2.2; have q := g1 _ _ _ e; have vp := A p q.2
  have F := fr s.procs (fun x hx => (A x hx).2.2.1) k hk i i1 i2 s.procs.length p.ppid (by omega); rw [← hre] at F
  obtain ⟨F1, w, w1, w2, w3⟩ := F; have wq := g1 _ _ _ w1; have wn := e1 k r w (by omega)
  have G : getProc r (s.procs.map (ex k r)) = some (ex k r w) := by rw [gm _ _ (e0 k r), w1]; rfl
  refine ⟨?_, ⟨ex k r i, by rw [gm _ _ (e0 k r), i1]; rfl, ?_⟩, ?_, ?_⟩
  · rw [List.map_map]; have : ((fun x : Proc => x.pid) ∘ ex k r) = fun x => x.pid := by funext x; exact e0 k r x
    rw [this]; exact h.1
  · have ip := (g1 _ _ _ i1).1; have n := e1 k r i (by omega); rw [n.1, n.2.1, n.2.2.2, i3, if_neg (by omega)]; exact ⟨i2, rfl, i4⟩
  · intro x hx; obtain ⟨y, hy, z⟩ := List.mem_map.1 hx; subst z; have v := A y hy; rw [e0]
    by_cases c : y.pid = k
    · have yp : y = p := by
        have u : ∀ l : List Proc, NoDupNat (l.map (fun x => x.pid)) → y ∈ l → getProc y.pid l = some y := by
          intro l; induction l with
          | nil => intro _ h; simp at h
          | cons a t ih => intro hn hm; simp only [List.map_cons, NoDupNat] at hn; simp only [getProc]; rcases List.mem_cons.1 hm with g | g
                           · subst g; simp
                           · rw [if_neg]
                             · exact ih hn.2 g
                             · simp; intro c; exact hn.1 (by rw [c]; exact List.mem_map_of_mem (f := fun x => x.pid) g)
        have := u _ h.1 hy; rw [c, e] at this; exact (Option.some.inj this).symm
      subst yp; have n : ex k r y = { y with state := .exitZombie } := by unfold ex; rw [if_pos (by simpa using c)]
      rw [n]; simp only [hr] at v; have v4 := v.2.2.2.1; have v5 := v.2.2.2.2.1
      refine ⟨v.1, v.2.1, v.2.2.1, ⟨fun z => (by cases z), fun z => (by have := v4.2 z; cases this)⟩, ⟨fun z => (by cases z), fun z => (by have := v5.2 z; cases this)⟩, fun a _ => ?_⟩
      obtain ⟨t, t1, t2⟩ := v.2.2.2.2.2 a (by simp); have tq := g1 _ _ _ t1
      refine ⟨ex k r t, by simp only; rw [gm _ _ (e0 k r), t1]; rfl, ?_⟩; rw [(e1 k r t (by omega)).1]; exact t2
    · have n := e1 k r y c; rw [n.1, n.2.2.1, n.2.2.2]; by_cases d : y.ppid = k ∧ y.state ≠ .exitDead
      · rw [if_pos d]; refine ⟨v.1, v.2.1, by omega, v.2.2.2.1, v.2.2.2.2.1, fun _ _ => ⟨_, G, by rw [wn.1]; exact w2⟩⟩
      · rw [if_neg d]; refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, fun a b => ?_⟩
        obtain ⟨t, t1, t2⟩ := v.2.2.2.2.2 a b; have tq := g1 _ _ _ t1
        refine ⟨ex k r t, by rw [gm _ _ (e0 k r), t1]; rfl, ?_⟩; rw [(e1 k r t (by rw [tq.1]; exact fun z => d ⟨z, b⟩)).1]; exact t2
  · intro c d d1 d2 d3; have dq := g1 _ _ _ d1; have dv := A d dq.2; have n := e1 k r d (by omega)
    refine ⟨ex k r d, ex k r w, by rw [gm _ _ (e0 k r), d1]; rfl, ?_, by rw [wn.1]; exact w2, by rw [e0, wn.2.1]; exact w3⟩
    rw [n.2.2.2, if_pos ⟨d2, d3⟩]; exact G
--nohint g1
--nohint ga
--nohint gm
--nohint fr
--nohint ex
--nohint e0
--nohint e1
--nohint v2
--nohint fk
--nohint de
--inv V2

set_option maxHeartbeats 0 in
theorem step_ok (s : ExitState) (op : ExitOp) (h : V2 s) : V2 (stepExit s op) := by
  have hv0 := h
  simp only [V2] at h
  cases op <;> (try simp only [stepExit]) <;> (repeat' split) <;> (first | exact h | ((try simp only [V2]); (repeat' apply And.intro)))
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, getProc_pk]
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, getProc_pk]
  · omega
  · omega
  · obtain ⟨i, i1, i2⟩ := h.2.2.2.2.1; exact ⟨i, ga _ _ _ _ i1, i2⟩
  · exact fk s _ _ h (by assumption) (by simp_all)
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [NoDupNat, getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, getProc_pk]
  · omega
  · omega
  · grind [getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, getProc_gs, getProc_gn, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, getProc_pk]
  · grind [getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, getProc_gs, getProc_gn, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, getProc_pk]
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · exact (de s _ _ (v2 _ h) (by assumption) (by first | (simp_all; done) | (simp_all; omega)) (by simp_all) _ rfl).1
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, getProc_pk]
  · omega
  · omega
  · exact (de s _ _ (v2 _ h) (by assumption) (by first | (simp_all; done) | (simp_all; omega)) (by simp_all) _ rfl).2.1
  · exact (de s _ _ (v2 _ h) (by assumption) (by first | (simp_all; done) | (simp_all; omega)) (by simp_all) _ rfl).2.2.1
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [NoDupNat, getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, getProc_pk]
  · omega
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, getProc_gs, getProc_gn, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, getProc_pk]
  · grind [getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, getProc_gs, getProc_gn, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, getProc_pk]
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
theorem run_ok (ops : List ExitOp) : ∀ s, V2 s → V2 (runExit s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : V2 (initExit ) := by
  first | (simp [V2, initExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]; done) | grind [V2, initExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk] | (simp [V2, initExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]; omega)
theorem reach_ok  (ops : List ExitOp) : V2 (runExit (initExit ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runExit (initExit ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · (first | (have hr := reach_ok ‹_›) | skip); simp only [V2] at *; grind [NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [V2, stepExit, NoDupNat, getProc, mapProc, findReaperFuel, ValidExit, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · rename_i s k p c d v e k1 r e2 pp nd _
    have q := (de s k p v e k1 r _ rfl).2.2.2 c d e2 pp nd
    show ∃ c' r', getProc c (stepExit s (ExitOp.doExit k)).procs = some c' ∧ getProc c'.ppid (stepExit s (ExitOp.doExit k)).procs = some r' ∧ r'.state = .running ∧ (r'.pid = 1 ∨ r'.isSubreaper = true)
    simp only [stepExit, e]; rw [if_neg (by simp [r]; omega)]; exact q
  · (simp_all [NoDupNat, getProc, mapProc, findReaperFuel, initExit, stepExit, runExit, ValidExit, exitWitnessTrace, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]; done)
  · (simp_all [NoDupNat, getProc, mapProc, findReaperFuel, initExit, stepExit, runExit, ValidExit, exitWitnessTrace, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]; done)
  · (simp_all [NoDupNat, getProc, mapProc, findReaperFuel, initExit, stepExit, runExit, ValidExit, exitWitnessTrace, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]; done)
  · (simp_all [NoDupNat, getProc, mapProc, findReaperFuel, initExit, stepExit, runExit, ValidExit, exitWitnessTrace, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
