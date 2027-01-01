/-
  AutoPrize (autoprize.org), problem linux-kernel-stop-machine-barrier-ack-ret
  Accepted 2026-12-31, proof id 60212, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCpuStop_mem (k : Nat) (l : List CpuStop) (e : CpuStop) (h : getCpuStop k l = some e) : e ∈ l ∧ e.cpu = k := by
  induction l <;> first | grind [getCpuStop] | grind (splits := 20) [getCpuStop, Option.isSome]
theorem getCpuStop_none (k : Nat) (l : List CpuStop) (h : getCpuStop k l = none) : ∀ e ∈ l, e.cpu ≠ k := by
  induction l <;> first | grind [getCpuStop] | grind (splits := 20) [getCpuStop, Option.isSome]
theorem getCpuStop_isNone (k : Nat) (l : List CpuStop) (h : (getCpuStop k l).isSome = false) : getCpuStop k l = none := by
  induction l <;> first | grind [getCpuStop, Option.isSome] | grind (splits := 20) [getCpuStop, Option.isSome, Option.isSome]
theorem mapCpuStop_mem (k : Nat) (fn : CpuStop → CpuStop) (l : List CpuStop) (x : CpuStop) (h : x ∈ mapCpuStop k fn l) : x ∈ l ∨ ∃ e, getCpuStop k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getCpuStop, mapCpuStop] | grind (splits := 20) [getCpuStop, mapCpuStop, Option.isSome]
theorem mapCpuStop_same (k : Nat) (fn : CpuStop → CpuStop) (l : List CpuStop) (hf : ∀ e, (fn e).cpu = e.cpu) : getCpuStop k (mapCpuStop k fn l) = (getCpuStop k l).map fn := by
  induction l <;> first | grind [getCpuStop, mapCpuStop] | grind (splits := 20) [getCpuStop, mapCpuStop, Option.isSome]
theorem mapCpuStop_other (k j : Nat) (fn : CpuStop → CpuStop) (l : List CpuStop) (hf : ∀ e, (fn e).cpu = e.cpu) (h : j ≠ k) : getCpuStop j (mapCpuStop k fn l) = getCpuStop j l := by
  induction l <;> first | grind [getCpuStop, mapCpuStop] | grind (splits := 20) [getCpuStop, mapCpuStop, Option.isSome]
theorem mapCpuStop_length (k : Nat) (fn : CpuStop → CpuStop) (l : List CpuStop) : (mapCpuStop k fn l).length = l.length := by
  induction l <;> first | grind [mapCpuStop] | grind (splits := 20) [mapCpuStop, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getCpuStop_gs (cpu : Nat) (l : List CpuStop) (x : CpuStop) (h : getCpuStop cpu l = some x) : x ∈ l ∧ (x.cpu == cpu) := by
  induction l <;> first | grind [getCpuStop] | grind (splits := 20) [getCpuStop, Option.isSome]
theorem getCpuStop_gn (cpu : Nat) (l : List CpuStop) (h : getCpuStop cpu l = none) : ∀ x ∈ l, ¬(x.cpu == cpu) := by
  induction l <;> first | grind [getCpuStop] | grind (splits := 20) [getCpuStop, Option.isSome]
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
theorem NoDupNat_cpu_ap_id (a : CpuStop) (l : List CpuStop) (h : NoDupNat (l.map (·.cpu))) (h2 : ∀ x ∈ l, x.cpu ≠ a.cpu) : NoDupNat ((l ++ [a]).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapCpuStop_cpu_s_hh (cpu : Nat) (f : CpuStop → CpuStop) (l : List CpuStop) (hf_f : ∀ x, (f x).cpu = x.cpu) : ((mapCpuStop cpu f l).map (·.cpu)).Sublist (l.map (·.cpu)) := by
  induction l with
  | nil => simp [mapCpuStop]
  | cons a0 t ih =>
    simp only [mapCpuStop, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpu_mapCpuStop_id (cpu : Nat) (f : CpuStop → CpuStop) (l : List CpuStop) (hf_f : ∀ x, (f x).cpu = x.cpu) (h : NoDupNat (l.map (·.cpu))) : NoDupNat ((mapCpuStop cpu f l).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapCpuStop_cpu_s_hh cpu f l hf_f)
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
theorem NoDupNat_CpuStop_cpu_uq_hh (l : List CpuStop) (hn : NoDupNat (l.map (·.cpu))) (x y : CpuStop) (hx : x ∈ l) (hy : y ∈ l) (e : x.cpu = y.cpu) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CpuStop_cpu_ax_hh (l : List CpuStop) (a : CpuStop) (hn : NoDupNat (l.map (·.cpu))) (h : ∀ y ∈ l, y.cpu ≠ a.cpu) : NoDupNat ((l ++ [a]).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem mapCpuStop_yw (cpu0 : Nat) (f0 : CpuStop → CpuStop) (l : List CpuStop) (x : CpuStop) (h : x ∈ mapCpuStop cpu0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapCpuStop] at h
  | cons a0 t ih => simp only [mapCpuStop] at h; grind
theorem mapCpuStop_yz_hh (cpu0 : Nat) (f0 : CpuStop → CpuStop) (l : List CpuStop) (h : ∀ y ∈ l, y.cpu ≠ cpu0) : mapCpuStop cpu0 f0 l = l := by
  induction l with
  | nil => simp [mapCpuStop]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapCpuStop, *]
theorem mapCpuStop_cpu_yk_hh (cpu0 : Nat) (f0 : CpuStop → CpuStop) (l : List CpuStop) (hf : ∀ y, (f0 y).cpu = y.cpu) (hn : (l.map (·.cpu)).Nodup) (x : CpuStop) (h : x ∈ mapCpuStop cpu0 f0 l) : (x ∈ l ∧ x.cpu ≠ cpu0) ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapCpuStop] at h
  | cons a0 t ih => have hz := mapCpuStop_yz_hh cpu0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapCpuStop] at h; grind
theorem mapCpuStop_getCpuStop_fs (cpu0 : Nat) (f0 : CpuStop → CpuStop) (l : List CpuStop) (hf : ∀ y, (f0 y).cpu = y.cpu) : getCpuStop cpu0 (mapCpuStop cpu0 f0 l) = (getCpuStop cpu0 l).map f0 := by
  induction l with
  | nil => simp [mapCpuStop, getCpuStop]
  | cons a0 t ih => by_cases c : a0.cpu = cpu0 <;> simp [mapCpuStop, getCpuStop, c, hf, ih]
theorem mapCpuStop_getCpuStop_fo (cpu0 : Nat) (f0 : CpuStop → CpuStop) (l : List CpuStop) (j : Nat) (hf : ∀ y, (f0 y).cpu = y.cpu) (hj : j ≠ cpu0) : getCpuStop j (mapCpuStop cpu0 f0 l) = getCpuStop j l := by
  induction l with
  | nil => simp [mapCpuStop, getCpuStop]
  | cons a0 t ih => by_cases c : a0.cpu = cpu0 <;> by_cases c2 : a0.cpu = j <;> first | (simp [mapCpuStop, getCpuStop, c, c2, hf, ih]; done) | (simp [mapCpuStop, getCpuStop, c, c2, hf, ih] <;> simp_all; done) | grind [mapCpuStop, getCpuStop]
theorem mapCpuStop_NoDupNat_yi_hh (cpu0 : Nat) (f0 : CpuStop → CpuStop) (l : List CpuStop) (y : CpuStop) (hn : NoDupNat (l.map (·.cpu))) (h : y ∈ l) : (y ∈ mapCpuStop cpu0 f0 l ∧ y.cpu ≠ cpu0) ∨ (f0 y ∈ mapCpuStop cpu0 f0 l ∧ y.cpu = cpu0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapCpuStop_yz_hh cpu0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cpu = cpu0
      · exact Or.inr ⟨by simp [mapCpuStop, c], c⟩
      · exact Or.inl ⟨by simp [mapCpuStop, c], c⟩
    · by_cases c : a0.cpu = cpu0
      · have e : y.cpu ≠ cpu0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapCpuStop, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapCpuStop, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapCpuStop, c, q.1], q.2⟩
grind_pattern mapCpuStop_NoDupNat_yi_hh => mapCpuStop cpu0 f0 l, y ∈ l
theorem mapCpuStop_NoDupNat_ye_hh (cpu0 : Nat) (f0 : CpuStop → CpuStop) (l : List CpuStop) (e x : CpuStop) (hf : ∀ y, (f0 y).cpu = y.cpu) (hn : NoDupNat (l.map (·.cpu))) (hm : e ∈ l) (hk : e.cpu = cpu0) (h : x ∈ mapCpuStop cpu0 f0 l) : (x ∈ l ∧ x.cpu ≠ cpu0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapCpuStop_cpu_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CpuStop_cpu_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapCpuStop_NoDupNat_ye_hh => x ∈ mapCpuStop cpu0 f0 l, e ∈ l
theorem mapCpuStop_NoDupNat_yk (cpu0 : Nat) (f0 : CpuStop → CpuStop) (l : List CpuStop) (hf : ∀ y, (f0 y).cpu = y.cpu) (hn : NoDupNat (l.map (·.cpu))) (x : CpuStop) (h : x ∈ mapCpuStop cpu0 f0 l) : (x ∈ l ∧ x.cpu ≠ cpu0) ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapCpuStop_cpu_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getCpuStop_pk_hh (cpu0 : Nat) (l : List CpuStop) (e : CpuStop) (h : getCpuStop cpu0 l = some e) : e ∈ l ∧ (e.cpu == cpu0) := by
  induction l generalizing e with
  | nil => simp [getCpuStop] at h
  | cons a0 t ih => first | grind [getCpuStop] | (simp only [getCpuStop] at h; (repeat' split at h) <;> grind)
grind_pattern getCpuStop_pk_hh => getCpuStop cpu0 l, some e
theorem getCpuStop_pk (cpu0 : Nat) (l : List CpuStop) (e : CpuStop) (h : getCpuStop cpu0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getCpuStop] at h
  | cons a0 t ih => first | grind [getCpuStop] | (simp only [getCpuStop] at h; (repeat' split at h) <;> grind)
--auto
--inv V2
def V2 (s : StopState) : Prop := ValidStop s ∧ ∀ c ∈ s.cpus, c.fnRan = false → c.retVal = 0
theorem v2 (s : StopState) (h : V2 s) : ValidStop s := h.1
def G (np : StopPhase) (q : Bool) (x : CpuStop) : CpuStop := { x with localPhase := np, acked := false, irqDisabled := q }
theorem mc (i : Nat) (f : CpuStop → CpuStop) (hf : ∀ x, (f x).cpu = x.cpu) (l : List CpuStop) : (mapCpuStop i f l).map (·.cpu) = l.map (·.cpu) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapCpuStop]; split
                   · simp only [List.map_cons, hf]
                   · simp only [List.map_cons, ih]
theorem ml (i : Nat) (f : CpuStop → CpuStop) (l : List CpuStop) : (mapCpuStop i f l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapCpuStop]; split
                   · rfl
                   · simp only [List.length_cons, ih]
theorem gc (i : Nat) (l : List CpuStop) (c : CpuStop) (h : getCpuStop i l = some c) : c ∈ l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [getCpuStop] at h; split at h
                   · cases h; simp
                   · exact List.mem_cons_of_mem _ (ih h)
theorem mm (i : Nat) (f : CpuStop → CpuStop) (l : List CpuStop) (c : CpuStop) (h : getCpuStop i l = some c) : (∀ x ∈ mapCpuStop i f l, x ∈ l ∨ x = f c) ∧ ∀ x ∈ l, x ∈ mapCpuStop i f l ∨ x = c := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getCpuStop] at h; simp only [mapCpuStop]; split at h
    · rename_i z; cases h; rw [if_pos z]
      exact ⟨fun x m => (List.mem_cons.1 m).elim Or.inr (fun g => Or.inl (List.mem_cons_of_mem _ g)), fun x m => (List.mem_cons.1 m).elim Or.inr (fun g => Or.inl (List.mem_cons_of_mem _ g))⟩
    · rename_i z; rw [if_neg z]; have q := ih h
      exact ⟨fun x m => (List.mem_cons.1 m).elim (fun g => Or.inl (by rw [g]; simp)) (fun g => (q.1 x g).imp (List.mem_cons_of_mem _) id), fun x m => (List.mem_cons.1 m).elim (fun g => Or.inl (by rw [g]; simp)) (fun g => (q.2 x g).imp (List.mem_cons_of_mem _) id)⟩
def fo (a : Int) (l : List CpuStop) : Int := l.foldl (fun acc c => if c.retVal < acc then c.retVal else acc) a
theorem fc (a : Int) (c : CpuStop) (l : List CpuStop) : fo a (c :: l) = fo (if c.retVal < a then c.retVal else a) l := rfl
theorem fm (n : Int) (l : List CpuStop) : ∀ a, fo (if n < a then n else a) l = if n < fo a l then n else fo a l := by
  induction l with
  | nil => intro a; rfl
  | cons c t ih =>
    intro a; rw [fc, fc, ← ih]; congr 1; repeat' split
    all_goals omega
theorem ag (i : Nat) (n : Int) (f : CpuStop → CpuStop) (hf : ∀ x, (f x).retVal = n) (l : List CpuStop) (c : CpuStop) (h : getCpuStop i l = some c) (z : c.retVal = 0) : ∀ a, a ≤ 0 → fo a (mapCpuStop i f l) = if n < fo a l then n else fo a l := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    intro a ha; simp only [getCpuStop] at h; simp only [mapCpuStop]; split at h
    · rename_i y; cases h; rw [if_pos y, fc, fc, hf, z, if_neg (show ¬ (0 : Int) < a by omega)]; exact fm _ _ _
    · rename_i y; rw [if_neg y, fc, fc]; exact ih h _ (by split <;> omega)
theorem as (i : Nat) (f : CpuStop → CpuStop) (hf : ∀ x, (f x).retVal = x.retVal) (l : List CpuStop) : ∀ a, fo a (mapCpuStop i f l) = fo a l := by
  induction l with
  | nil => intro a; rfl
  | cons b t ih => intro a; simp only [mapCpuStop]; split
                   · rw [fc, fc, hf]
                   · rw [fc, fc, ih]
theorem gf (p : StopPhase) (q : Bool) (l : List CpuStop) : ∀ a, fo a (l.map (G p q)) = fo a l := by
  induction l with
  | nil => intro a; rfl
  | cons b t ih => intro a; exact ih _
theorem uc (a : CpuStop) (l : List CpuStop) : unackedCount (a :: l) = (if a.acked = false then 1 else 0) + unackedCount l := by
  simp only [unackedCount, List.filter_cons]; cases a.acked <;> simp <;> omega
theorem gu (p : StopPhase) (q : Bool) (l : List CpuStop) : unackedCount (l.map (G p q)) = l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => rw [List.map_cons, uc, ih, if_pos (show (G p q b).acked = false from rfl), List.length_cons]; omega
theorem us (i : Nat) (f : CpuStop → CpuStop) (hf : ∀ x, (f x).acked = x.acked) (l : List CpuStop) : unackedCount (mapCpuStop i f l) = unackedCount l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [mapCpuStop]; split
                   · rw [uc, uc, hf]
                   · rw [uc, uc, ih]
theorem ua (i : Nat) (f : CpuStop → CpuStop) (hf : ∀ x, (f x).acked = true) (l : List CpuStop) (c : CpuStop) (h : getCpuStop i l = some c) (z : c.acked = false) : unackedCount (mapCpuStop i f l) + 1 = unackedCount l := by
  induction l with
  | nil => cases h
  | cons b t ih =>
    simp only [getCpuStop] at h; simp only [mapCpuStop]; split at h
    · rename_i y; cases h; rw [if_pos y, uc, uc, hf, z, if_neg (by decide), if_pos rfl]; omega
    · rename_i y; rw [if_neg y, uc, uc]; have := ih h; omega
theorem u0 (l : List CpuStop) (h : unackedCount l = 0) : ∀ x ∈ l, x.acked = true := by
  induction l with
  | nil => intro x m; cases m
  | cons b t ih =>
    rw [uc] at h; refine List.forall_mem_cons.2 ⟨?_, ih (by omega)⟩
    cases e : b.acked with
    | true => rfl
    | false => rw [e, if_pos rfl] at h; omega
theorem adv (s : StopState) (h : V2 s) (np : StopPhase) (q : Bool) (a k : Nat) (n0 : np ≠ .none) (ha : a = if np == .exit then 0 else s.numCpus) (hq : q = isIrqDisabledPhase np)
    (H : ∀ x ∈ s.cpus, (phaseRank np < 3 → x.fnRan = false ∧ x.retVal = 0) ∧ (np = .exit → x.active = true → x.fnRan = true)) :
    V2 { s with globalPhase := np, threadAck := a, cpus := s.cpus.map (G np q), phaseTransitions := k } := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := h
  refine ⟨⟨h1, (List.length_map _).trans h2, ?_, ?_, ?_, h6.trans (gf _ _ _ 0).symm, h7, ?_⟩, ?_⟩
  · show NoDupNat ((s.cpus.map (G np q)).map (·.cpu)); rw [List.map_map]; exact h3
  · intro e; rcases e with e | e
    · exact absurd e n0
    · have e : np = .exit := e
      show a = 0; rw [ha, e]; rfl
  · intro _ e; have e : np ≠ .exit := e
    show a = _; rw [ha, gu, h2]; cases np <;> first | rfl | exact absurd rfl e
  · intro x m; obtain ⟨y, my, r⟩ := List.mem_map.1 m; subst r; have z := h8 y my
    exact ⟨z.1, rfl, hq, z.2.2.2.1, (H y my).1, fun _ _ g => (by cases g), (H y my).2⟩
  · intro x m; obtain ⟨y, my, r⟩ := List.mem_map.1 m; subst r; exact h9 y my
theorem step_ok (s : StopState) (op : StopOp) (h : V2 s) : V2 (stepStop s op) := by
  have h' := h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩ := h
  have R : V2 { s with rejectCount := s.rejectCount + 1 } := ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩
  cases op with
  | startMachine =>
    simp only [stepStop]; split
    · exact R
    · rename_i c
      have p : s.globalPhase = .none := by cases e : s.globalPhase <;> first | rfl | (rw [e] at c; exact (c rfl).elim)
      refine adv s h' .prepare false _ _ (by decide) rfl rfl (fun x m => ⟨fun _ => (h8 x m).2.2.2.2.1 (by rw [p]; decide), fun e => by cases e⟩)
  | cpuRunFn i ret =>
    simp only [stepStop]; by_cases p : s.globalPhase = .run
    · rw [if_neg (by rw [p]; decide)]; cases e : getCpuStop i s.cpus with
      | none => exact R
      | some c =>
        dsimp only; by_cases z : (!c.active || c.acked || c.fnRan) = true
        · rw [if_pos z]; exact R
        · rw [if_neg z]; have z2 : c.fnRan = false := by revert z; cases c.active <;> cases c.acked <;> cases c.fnRan <;> simp
          have hN : (if ret < 0 then ret else 0) ≤ 0 := by split <;> omega
          generalize (if ret < 0 then ret else 0) = N at hN ⊢
          have cm := gc _ _ _ e; have q := h8 c cm
          refine ⟨⟨h1, (ml _ _ _).trans h2, ?_, h4, fun a b => (h5 a b).trans (us i (fun x => { x with fnRan := true, retVal := N }) (fun _ => rfl) _).symm, ?_, ?_, ?_⟩, ?_⟩
          · show NoDupNat ((mapCpuStop i _ s.cpus).map (·.cpu)); rw [mc i (fun x => { x with fnRan := true, retVal := N }) (fun _ => rfl)]; exact h3
          · have g := ag i N (fun x => { x with fnRan := true, retVal := N }) (fun _ => rfl) s.cpus c e (h9 c cm z2) 0 (Int.le_refl _)
            refine Eq.trans ?_ g.symm; have h6 : s.errRet = fo 0 s.cpus := h6
            rw [← h6]
          · show (if N < s.errRet then N else s.errRet) ≤ 0; split <;> omega
          · intro x m; rcases (mm _ _ _ _ e).1 x m with g | g
            · exact h8 x g
            · subst g; exact ⟨q.1, q.2.1, q.2.2.1, hN, fun r => absurd (show phaseRank s.globalPhase < 3 from r) (by rw [p]; decide), fun _ _ _ => rfl, fun _ _ => rfl⟩
          · intro x m; rcases (mm _ _ _ _ e).1 x m with g | g
            · exact h9 x g
            · subst g; intro y; cases y
    · rw [if_pos (by revert p; cases s.globalPhase <;> simp)]; exact R
  | cpuAck i =>
    simp only [stepStop]; by_cases p : (s.globalPhase == .none || s.globalPhase == .exit) = true
    · rw [if_pos p]; exact R
    · rw [if_neg p]; have p1 : s.globalPhase ≠ .none := fun e => p (by rw [e]; rfl)
      have p2 : s.globalPhase ≠ .exit := fun e => p (by rw [e]; rfl)
      cases e : getCpuStop i s.cpus with
      | none => exact R
      | some c =>
        dsimp only; by_cases z : (c.acked || (s.globalPhase == .run && c.active && !c.fnRan)) = true
        · rw [if_pos z]; exact R
        · rw [if_neg z]; have z1 : c.acked = false := by revert z; cases c.acked <;> simp
          have z2 : s.globalPhase = .run → c.active = true → c.fnRan = true := by
            intro a b; rw [a, b, z1] at z; revert z; cases c.fnRan <;> simp
          have u := h5 p1 p2; have w := ua i (fun x => { x with acked := true }) (fun _ => rfl) s.cpus c e z1
          by_cases k : (s.threadAck == 1) = true
          · rw [if_pos k]; have k : s.threadAck = 1 := by simpa using k
            have A : ∀ x ∈ s.cpus, x.acked = true ∨ x = c := fun x m => ((mm i (fun x => { x with acked := true }) _ _ e).2 x m).imp (u0 _ (by omega) x) id
            refine adv s h' (nextPhase s.globalPhase) _ _ _ (by cases s.globalPhase <;> decide) rfl rfl (fun x m => ?_)
            have q := h8 x m
            cases g : s.globalPhase with
            | none => exact absurd g p1
            | exit => exact absurd g p2
            | prepare => exact ⟨fun _ => q.2.2.2.2.1 (by rw [g]; decide), fun e => by cases e⟩
            | disableIrq => exact ⟨fun r => absurd r (by decide), fun e => by cases e⟩
            | run => exact ⟨fun r => absurd r (by decide), fun _ a => (A x m).elim (q.2.2.2.2.2.1 g a) (fun y => by rw [y] at a ⊢; exact z2 g a)⟩
          · rw [if_neg k]; have q := h8 c (gc _ _ _ e)
            refine ⟨⟨h1, (ml _ _ _).trans h2, ?_, fun y => (y.elim p1 p2).elim, fun _ _ => ?_, h6.trans (as i (fun x => { x with acked := true }) (fun _ => rfl) _ 0).symm, h7, ?_⟩, ?_⟩
            · show NoDupNat ((mapCpuStop i _ s.cpus).map (·.cpu)); rw [mc i (fun x => { x with acked := true }) (fun _ => rfl)]; exact h3
            · show s.threadAck - 1 = unackedCount (mapCpuStop i (fun x => { x with acked := true }) s.cpus); omega
            · intro x m; rcases (mm _ _ _ _ e).1 x m with g | g
              · exact h8 x g
              · subst g; exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, fun r a _ => z2 r a, fun r => absurd r p2⟩
            · intro x m; rcases (mm _ _ _ _ e).1 x m with g | g
              · exact h9 x g
              · subst g; exact h9 c (gc _ _ _ e)
theorem mk (M k : Nat) : ∀ i, (mkCpuStopsAux M k i).length = k ∧ (∀ c ∈ mkCpuStopsAux M k i, (i ≤ c.cpu ∧ c.cpu < i + k) ∧ c.localPhase = .none ∧ c.irqDisabled = false ∧ c.retVal = 0 ∧ c.fnRan = false) ∧ NoDupNat ((mkCpuStopsAux M k i).map (·.cpu)) ∧ fo 0 (mkCpuStopsAux M k i) = 0 := by
  induction k with
  | zero => exact fun i => ⟨rfl, fun c m => (by cases m), trivial, rfl⟩
  | succ k ih =>
    intro i; obtain ⟨a, b, c, d⟩ := ih (i + 1); refine ⟨congrArg (· + 1) a, ?_, ⟨fun m => ?_, c⟩, d⟩
    · refine List.forall_mem_cons.2 ⟨⟨⟨Nat.le_refl _, by dsimp only; omega⟩, rfl, rfl, rfl, rfl⟩, fun x m => ?_⟩
      have q := b x m; exact ⟨by omega, q.2⟩
    · obtain ⟨x, m1, m2⟩ := List.mem_map.1 m; have := (b x m1).1; dsimp only at m2; omega
theorem ii (n M : Nat) (h : 0 < n) : V2 (initStop n M) := by
  obtain ⟨a, b, c, d⟩ := mk M n 0
  exact ⟨⟨h, a, c, fun _ => rfl, fun e => absurd rfl e, d.symm, Int.le_refl _, fun x m => by
    have q := b x m; exact ⟨by have := q.1; show x.cpu < n; omega, q.2.1, q.2.2.1, by rw [q.2.2.2.1]; exact Int.le_refl _, fun _ => ⟨q.2.2.2.2, q.2.2.2.1⟩, fun e => (by cases e), fun e => (by cases e)⟩⟩, fun x m _ => (b x m).2.2.2.1⟩
--nohint V2
--nohint v2
--nohint G
--nohint mc
--nohint ml
--nohint gc
--nohint mm
--nohint fo
--nohint fc
--nohint fm
--nohint ag
--nohint as
--nohint gf
--nohint uc
--nohint gu
--nohint us
--nohint ua
--nohint u0
--nohint adv
--nohint mk
--nohint ii
theorem np (p : StopPhase) : phaseRank p ≤ phaseRank (nextPhase p) ∧ (p = .exit → nextPhase p = .exit) := by cases p <;> decide
theorem ps (p : StopPhase) (n : Nat) (c : ¬ (p != .none || n == 0) = true) : phaseRank p ≤ phaseRank .prepare ∧ (p = .exit → StopPhase.prepare = .exit) := by
  cases p <;> first | exact (c rfl).elim | decide
theorem rk (s : StopState) (op : StopOp) : phaseRank s.globalPhase ≤ phaseRank (stepStop s op).globalPhase ∧ (s.globalPhase = .exit → (stepStop s op).globalPhase = .exit) := by
  cases op <;> simp only [stepStop] <;> repeat' split
  all_goals first
    | exact ⟨Nat.le_refl _, id⟩
    | exact np _
    | exact ps _ _ (by assumption)
theorem rr (ops : List StopOp) : ∀ s : StopState, phaseRank s.globalPhase ≤ phaseRank (runStop s ops).globalPhase ∧ (s.globalPhase = .exit → (runStop s ops).globalPhase = .exit) := by
  induction ops with
  | nil => exact fun s => ⟨Nat.le_refl _, id⟩
  | cons a t ih => intro s; have q := rk s a; have r := ih (stepStop s a); exact ⟨Nat.le_trans q.1 r.1, fun e => r.2 (q.2 e)⟩
theorem fl (l : List CpuStop) : ∀ a, fo a l ≤ a ∧ ∀ c ∈ l, fo a l ≤ c.retVal := by
  induction l with
  | nil => exact fun a => ⟨Int.le_refl _, fun c m => by cases m⟩
  | cons b t ih =>
    intro a; rw [fc]; have q := ih (if b.retVal < a then b.retVal else a)
    have r : (if b.retVal < a then b.retVal else a) ≤ a ∧ (if b.retVal < a then b.retVal else a) ≤ b.retVal := by split <;> omega
    exact ⟨Int.le_trans q.1 r.1, List.forall_mem_cons.2 ⟨Int.le_trans q.1 r.2, q.2⟩⟩
theorem fz (l : List CpuStop) (h : ∀ c ∈ l, c.retVal = 0) : fo 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons b t ih => rw [List.forall_mem_cons] at h; rw [fc, h.1]; exact ih h.2
--nohint



theorem run_ok (ops : List StopOp) : ∀ s, V2 s → V2 (runStop s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n m ops p ; exact (run_ok ops _ (ii n m p)).1.1 
  · rename_i n m ops p ; exact (run_ok ops _ (ii n m p)).1.2.1 
  · rename_i n m ops p ; exact (run_ok ops _ (ii n m p)).1.2.2.1 
  · rename_i n m ops p x; exact (run_ok ops _ (ii n m p)).1.2.2.2.1 x
  · rename_i n m ops p x y; exact (run_ok ops _ (ii n m p)).1.2.2.2.2.1 x y
  · rename_i n m ops p ; exact (run_ok ops _ (ii n m p)).1.2.2.2.2.2.1 
  · rename_i n m ops p ; exact (run_ok ops _ (ii n m p)).1.2.2.2.2.2.2.1 
  · rename_i n m ops p c k ; exact (((run_ok ops _ (ii n m p)).1.2.2.2.2.2.2.2 c k).1 )
  · rename_i n m ops p c k ; exact (((run_ok ops _ (ii n m p)).1.2.2.2.2.2.2.2 c k).2.1 )
  · rename_i n m ops p c k ; exact (((run_ok ops _ (ii n m p)).1.2.2.2.2.2.2.2 c k).2.2.1 )
  · rename_i n m ops p c k ; exact (((run_ok ops _ (ii n m p)).1.2.2.2.2.2.2.2 c k).2.2.2.1 )
  · rename_i n m ops p c k x; exact (((run_ok ops _ (ii n m p)).1.2.2.2.2.2.2.2 c k).2.2.2.2.1 x).1
  · rename_i n m ops p c k x; exact (((run_ok ops _ (ii n m p)).1.2.2.2.2.2.2.2 c k).2.2.2.2.1 x).2
  · rename_i n m ops p c k x y z; exact (((run_ok ops _ (ii n m p)).1.2.2.2.2.2.2.2 c k).2.2.2.2.2.1 x y z)
  · rename_i n m ops p c k x y; exact (((run_ok ops _ (ii n m p)).1.2.2.2.2.2.2.2 c k).2.2.2.2.2.2 x y)
  · exact (rr _ _).1
  · exact (rr _ _).2 (by assumption)
  · grind [V2, stepStop, phaseRank, nextPhase, isIrqDisabledPhase, NoDupNat, getCpuStop, mapCpuStop, mkCpuStopsAux, aggMinRet, unackedCount, ValidStop, getCpuStop_mem, getCpuStop_none, getCpuStop_isNone, mapCpuStop_mem, mapCpuStop_same, mapCpuStop_other, mapCpuStop_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuStop_gs, getCpuStop_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuStop_id, mapCpuStop_yw, mapCpuStop_getCpuStop_fs, mapCpuStop_getCpuStop_fo, mapCpuStop_NoDupNat_yk, getCpuStop_pk, np, rk, rr, fl, fz]
  · grind [V2, stepStop, phaseRank, nextPhase, isIrqDisabledPhase, NoDupNat, getCpuStop, mapCpuStop, mkCpuStopsAux, aggMinRet, unackedCount, ValidStop, getCpuStop_mem, getCpuStop_none, getCpuStop_isNone, mapCpuStop_mem, mapCpuStop_same, mapCpuStop_other, mapCpuStop_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuStop_gs, getCpuStop_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuStop_id, mapCpuStop_yw, mapCpuStop_getCpuStop_fs, mapCpuStop_getCpuStop_fo, mapCpuStop_NoDupNat_yk, getCpuStop_pk, np, rk, rr, fl, fz]
  · grind [V2, stepStop, phaseRank, nextPhase, isIrqDisabledPhase, NoDupNat, getCpuStop, mapCpuStop, mkCpuStopsAux, aggMinRet, unackedCount, ValidStop, getCpuStop_mem, getCpuStop_none, getCpuStop_isNone, mapCpuStop_mem, mapCpuStop_same, mapCpuStop_other, mapCpuStop_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuStop_gs, getCpuStop_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuStop_id, mapCpuStop_yw, mapCpuStop_getCpuStop_fs, mapCpuStop_getCpuStop_fo, mapCpuStop_NoDupNat_yk, getCpuStop_pk, np, rk, rr, fl, fz]
  · grind [V2, stepStop, phaseRank, nextPhase, isIrqDisabledPhase, NoDupNat, getCpuStop, mapCpuStop, mkCpuStopsAux, aggMinRet, unackedCount, ValidStop, getCpuStop_mem, getCpuStop_none, getCpuStop_isNone, mapCpuStop_mem, mapCpuStop_same, mapCpuStop_other, mapCpuStop_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuStop_gs, getCpuStop_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuStop_id, mapCpuStop_yw, mapCpuStop_getCpuStop_fs, mapCpuStop_getCpuStop_fo, mapCpuStop_NoDupNat_yk, getCpuStop_pk, np, rk, rr, fl, fz]
  · (simp_all [phaseRank, nextPhase, isIrqDisabledPhase, NoDupNat, getCpuStop, mapCpuStop, mkCpuStopsAux, aggMinRet, initStop, stepStop, runStop, unackedCount, ValidStop, stopWitnessTrace, getCpuStop_mem, getCpuStop_none, getCpuStop_isNone, mapCpuStop_mem, mapCpuStop_same, mapCpuStop_other, mapCpuStop_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuStop_gs, getCpuStop_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuStop_id, mapCpuStop_yw, mapCpuStop_getCpuStop_fs, mapCpuStop_getCpuStop_fo, mapCpuStop_NoDupNat_yk, getCpuStop_pk, np, rk, rr, fl, fz]; done)
  · grind [V2, stepStop, phaseRank, nextPhase, isIrqDisabledPhase, NoDupNat, getCpuStop, mapCpuStop, mkCpuStopsAux, aggMinRet, unackedCount, ValidStop, getCpuStop_mem, getCpuStop_none, getCpuStop_isNone, mapCpuStop_mem, mapCpuStop_same, mapCpuStop_other, mapCpuStop_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCpuStop_gs, getCpuStop_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_mapCpuStop_id, mapCpuStop_yw, mapCpuStop_getCpuStop_fs, mapCpuStop_getCpuStop_fo, mapCpuStop_NoDupNat_yk, getCpuStop_pk, np, rk, rr, fl, fz]
  · rename_i s h c m; rw [h.2.2.2.2.2.1]; exact (fl _ 0).2 c m
  · rename_i s h c; rw [h.2.2.2.2.2.1]; exact fz _ c
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
