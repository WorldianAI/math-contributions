/-
  AutoPrize (autoprize.org), problem linux-rcu-refscale-nesting-overhead-sound
  Accepted 2026-12-31, proof id 61237, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getReader_mem (k : Nat) (l : List ReaderTask) (e : ReaderTask) (h : getReader k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [getReader] | grind (splits := 20) [getReader, Option.isSome]
theorem getReader_none (k : Nat) (l : List ReaderTask) (h : getReader k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [getReader] | grind (splits := 20) [getReader, Option.isSome]
theorem getReader_isNone (k : Nat) (l : List ReaderTask) (h : (getReader k l).isSome = false) : getReader k l = none := by
  induction l <;> first | grind [getReader, Option.isSome] | grind (splits := 20) [getReader, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setReader_len_le (tid : Nat) (f : ReaderTask → ReaderTask) (l : List ReaderTask) : (setReader tid f l).length ≤ l.length := by
  induction l <;> first | grind [setReader] | grind (splits := 20) [setReader, Option.isSome]
theorem setReader_len_eq (tid : Nat) (f : ReaderTask → ReaderTask) (l : List ReaderTask) : (setReader tid f l).length = l.length := by
  induction l <;> first | grind [setReader] | grind (splits := 20) [setReader, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getReader_gs (tid : Nat) (l : List ReaderTask) (x : ReaderTask) (h : getReader tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [getReader] | grind (splits := 20) [getReader, Option.isSome]
theorem getReader_gn (tid : Nat) (l : List ReaderTask) (h : getReader tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [getReader] | grind (splits := 20) [getReader, Option.isSome]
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
theorem NoDupNat_tid_ap_id (a : ReaderTask) (l : List ReaderTask) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setReader_tid_s_hh (tid : Nat) (f : ReaderTask → ReaderTask) (l : List ReaderTask) (hf_f : ∀ x, (f x).tid = x.tid) : ((setReader tid f l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [setReader]
  | cons a0 t ih =>
    simp only [setReader, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_setReader_id (tid : Nat) (f : ReaderTask → ReaderTask) (l : List ReaderTask) (hf_f : ∀ x, (f x).tid = x.tid) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((setReader tid f l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setReader_tid_s_hh tid f l hf_f)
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
theorem NoDupNat_ReaderTask_tid_uq_hh (l : List ReaderTask) (hn : NoDupNat (l.map (·.tid))) (x y : ReaderTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_ReaderTask_tid_ax_hh (l : List ReaderTask) (a : ReaderTask) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setReader_yw (tid0 : Nat) (f0 : ReaderTask → ReaderTask) (l : List ReaderTask) (x : ReaderTask) (h : x ∈ setReader tid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setReader] at h
  | cons a0 t ih => simp only [setReader] at h; grind
theorem setReader_yz_hh (tid0 : Nat) (f0 : ReaderTask → ReaderTask) (l : List ReaderTask) (h : ∀ y ∈ l, y.tid ≠ tid0) : setReader tid0 f0 l = l := by
  induction l with
  | nil => simp [setReader]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setReader, *]
theorem setReader_tid_yk_hh (tid0 : Nat) (f0 : ReaderTask → ReaderTask) (l : List ReaderTask) (hf : ∀ y, (f0 y).tid = y.tid) (hn : (l.map (·.tid)).Nodup) (x : ReaderTask) (h : x ∈ setReader tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setReader] at h
  | cons a0 t ih => have hz := setReader_yz_hh tid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setReader] at h; grind
theorem setReader_getReader_fs (tid0 : Nat) (f0 : ReaderTask → ReaderTask) (l : List ReaderTask) (hf : ∀ y, (f0 y).tid = y.tid) : getReader tid0 (setReader tid0 f0 l) = (getReader tid0 l).map f0 := by
  induction l with
  | nil => simp [setReader, getReader]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> simp [setReader, getReader, c, hf, ih]
theorem setReader_getReader_fo (tid0 : Nat) (f0 : ReaderTask → ReaderTask) (l : List ReaderTask) (j : Nat) (hf : ∀ y, (f0 y).tid = y.tid) (hj : j ≠ tid0) : getReader j (setReader tid0 f0 l) = getReader j l := by
  induction l with
  | nil => simp [setReader, getReader]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> by_cases c2 : a0.tid = j <;> first | (simp [setReader, getReader, c, c2, hf, ih]; done) | (simp [setReader, getReader, c, c2, hf, ih] <;> simp_all; done) | grind [setReader, getReader]
theorem setReader_NoDupNat_yi_hh (tid0 : Nat) (f0 : ReaderTask → ReaderTask) (l : List ReaderTask) (y : ReaderTask) (hn : NoDupNat (l.map (·.tid))) (h : y ∈ l) : (y ∈ setReader tid0 f0 l ∧ y.tid ≠ tid0) ∨ (f0 y ∈ setReader tid0 f0 l ∧ y.tid = tid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setReader_yz_hh tid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.tid = tid0
      · exact Or.inr ⟨by simp [setReader, c], c⟩
      · exact Or.inl ⟨by simp [setReader, c], c⟩
    · by_cases c : a0.tid = tid0
      · have e : y.tid ≠ tid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setReader, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setReader, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setReader, c, q.1], q.2⟩
grind_pattern setReader_NoDupNat_yi_hh => setReader tid0 f0 l, y ∈ l
theorem setReader_NoDupNat_ye_hh (tid0 : Nat) (f0 : ReaderTask → ReaderTask) (l : List ReaderTask) (e x : ReaderTask) (hf : ∀ y, (f0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) (h : x ∈ setReader tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setReader_tid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_ReaderTask_tid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setReader_NoDupNat_ye_hh => x ∈ setReader tid0 f0 l, e ∈ l
theorem setReader_NoDupNat_yk (tid0 : Nat) (f0 : ReaderTask → ReaderTask) (l : List ReaderTask) (hf : ∀ y, (f0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (x : ReaderTask) (h : x ∈ setReader tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setReader_tid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getReader_pk_hh (tid0 : Nat) (l : List ReaderTask) (e : ReaderTask) (h : getReader tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [getReader] at h
  | cons a0 t ih => first | grind [getReader] | (simp only [getReader] at h; (repeat' split at h) <;> grind)
grind_pattern getReader_pk_hh => getReader tid0 l, some e
theorem getReader_pk (tid0 : Nat) (l : List ReaderTask) (e : ReaderTask) (h : getReader tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getReader] at h
  | cons a0 t ih => first | grind [getReader] | (simp only [getReader] at h; (repeat' split at h) <;> grind)
theorem setReader_mp_hh (tid0 : Nat) (f0 : ReaderTask → ReaderTask) (l : List ReaderTask) : setReader tid0 f0 l = l.map (fun y => (if y.tid == tid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setReader, List.map_cons, ih]
theorem setReader_mp_e_hh (tid0 : Nat) (f0 : ReaderTask → ReaderTask) (l : List ReaderTask) (x : ReaderTask) (h : x ∈ setReader tid0 f0 l) : ∃ y ∈ l, x = (if y.tid == tid0 then f0 y else y) := by
  rw [setReader_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setReader_mp_e_hh => x ∈ setReader tid0 f0 l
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
def cn (g : ReaderTask → Nat) : List ReaderTask → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : ReaderTask → Nat) (l : List ReaderTask) (x : ReaderTask) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : ReaderTask → ReaderTask) (l : List ReaderTask) (h : i ∉ l.map (·.tid)) : setReader i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setReader]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : ReaderTask → ReaderTask) (l : List ReaderTask) (p : ReaderTask) (h : getReader i l = some p) (n : NoDupNat (l.map (·.tid))) (hk : (f p).tid = p.tid) : (p ∈ l ∧ p.tid = i) ∧ (setReader i f l).map (·.tid) = l.map (·.tid) ∧ (∀ x ∈ setReader i f l, x = f p ∨ (x ∈ l ∧ x.tid ≠ i)) ∧ (∀ g : ReaderTask → Nat, cn g (setReader i f l) + g p = cn g l + g (f p)) ∧ getReader i (setReader i f l) = some (f p) ∧ f p ∈ setReader i f l ∧ ∀ y ∈ l, y.tid ≠ i → y ∈ setReader i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getReader] at h; simp only [setReader]; split at h
    · rename_i z; cases h; have z' : p.tid = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getReader]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.tid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getReader]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List ReaderTask) (h : getReader i l = none) : ∀ r ∈ l, r.tid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getReader] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List ReaderTask) (h : getReader i l = none) : i ∉ l.map (·.tid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem s1 (l : List ReaderTask) : sumNest l = cn (fun r => r.nestDepth) l := by
  have : ∀ (l : List ReaderTask) a, l.foldl (fun acc r => acc + r.nestDepth) a = a + cn (fun r => r.nestDepth) l := fun l => by
    induction l with
    | nil => intro a; rfl
    | cons x t ih => intro a; simp only [List.foldl_cons, ih, cn]; omega
  exact (this l 0).trans (Nat.zero_add _)
theorem s2 (l : List ReaderTask) : sumLoops l = cn (fun r => r.completedLoops) l := by
  have : ∀ (l : List ReaderTask) a, l.foldl (fun acc r => acc + r.completedLoops) a = a + cn (fun r => r.completedLoops) l := fun l => by
    induction l with
    | nil => intro a; rfl
    | cons x t ih => intro a; simp only [List.foldl_cons, ih, cn]; omega
  exact (this l 0).trans (Nat.zero_add _)
theorem s3 (l : List ReaderTask) : sumTotalNs l = cn (fun r => r.totalNs) l := by
  have : ∀ (l : List ReaderTask) a, l.foldl (fun acc r => acc + r.totalNs) a = a + cn (fun r => r.totalNs) l := fun l => by
    induction l with
    | nil => intro a; rfl
    | cons x t ih => intro a; simp only [List.foldl_cons, ih, cn]; omega
  exact (this l 0).trans (Nat.zero_add _)
def B (n m b : Nat) (r : ReaderTask) : Prop := r.nestDepth ≤ m ∧ r.inSection = decide (0 < r.nestDepth) ∧ r.enterCount = r.exitCount + r.nestDepth ∧ r.completedLoops ≤ n ∧ r.completedLoops * b ≤ r.totalNs ∧ (r.finished = true → r.nestDepth = 0 ∧ r.completedLoops = n ∧ r.enterCount = r.exitCount)
def K (s : RefScaleState) : Prop := ValidRefScale s ∧ ∀ r ∈ s.readers, 0 < r.nestDepth → r.completedLoops < s.nloops
theorem up (s : RefScaleState) (h : K s) (i : Nat) (p : ReaderTask) (e : getReader i s.readers = some p) (f : ReaderTask → ReaderTask) (hk : (f p).tid = p.tid) (v : B s.nloops s.maxNest s.baseOverheadNs (f p)) (G L T j : Nat) (hG : p.nestDepth ≤ s.globalActiveNest → G + p.nestDepth = s.globalActiveNest + (f p).nestDepth) (hL : L + p.completedLoops = s.totalCompletedLoops + (f p).completedLoops) (hT : T + p.totalNs = s.totalAccumNs + (f p).totalNs) (hB : L * s.baseOverheadNs ≤ T) (hx : 0 < (f p).nestDepth → (f p).completedLoops < s.nloops) :
    K ⟨s.prim, s.nloops, s.maxNest, s.baseOverheadNs, setReader i f s.readers, G, L, T, j⟩ := by
  obtain ⟨h, hX⟩ := h; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := ku i f _ p e h4 hk
  have cl : p.nestDepth ≤ cn (fun r => r.nestDepth) s.readers := by
    have m := a1; revert m; generalize s.readers = l; intro m; induction l with
    | nil => cases m
    | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                     · rw [m]; omega
                     · have := ih m; omega
  rw [s1] at h5; rw [s2] at h6; rw [s3] at h7
  have x1 := a4 (fun r => r.nestDepth); have x2 := a4 (fun r => r.completedLoops); have x3 := a4 (fun r => r.totalNs); (try dsimp only at x1 x2 x3); have hG := hG (by omega)
  refine ⟨⟨h1, h2, h3, by rw [a2]; exact h4, by rw [s1]; (try dsimp only); omega, by rw [s2]; (try dsimp only); omega, by rw [s3]; (try dsimp only); omega, hB, fun x m => ?_⟩, fun x m => ?_⟩
  · rcases a3 x m with q | q
    · rw [q]; exact v
    · exact h9 x q.1
  · rcases a3 x m with q | q
    · rw [q]; exact hx
    · exact hX x q.1
theorem step_ok' (s : RefScaleState) (o : RefScaleOp) (h : K s) : K (stepRefScale s o) := by
  have ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hX⟩ := h
  have W : ∀ i p, getReader i s.readers = some p → B s.nloops s.maxNest s.baseOverheadNs p ∧ (0 < p.nestDepth → p.completedLoops < s.nloops) := fun i p e => ⟨h9 p (ku i id _ p e h4 rfl).1.1, hX p (ku i id _ p e h4 rfl).1.1⟩
  cases o with
  | spawnReader i =>
    simp only [stepRefScale]; split
    · exact h
    · rename_i z; rw [s1] at h5; rw [s2] at h6; rw [s3] at h7
      refine ⟨⟨h1, h2, h3, by (try dsimp only); rw [List.map_append]; exact na _ _ h4 (gk _ _ (oi _ (Bool.eq_false_iff.2 z))), by rw [s1, ca]; exact h5, by rw [s2, ca]; exact h6, by rw [s3, ca]; exact h7, h8, fun x m => ?_⟩, fun x m => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact h9 x m
        · rw [List.mem_singleton.1 m]; exact ⟨Nat.zero_le _, rfl, rfl, Nat.zero_le _, by simp, fun k => (by cases k)⟩
      · rcases List.mem_append.1 m with m | m
        · exact hX x m
        · rw [List.mem_singleton.1 m]; exact fun k => absurd k (Nat.lt_irrefl 0)
  | readEnter i =>
    simp only [stepRefScale]; split
    · exact h
    · rename_i p e; obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, b7⟩ := W i p e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z
        exact up s h i p e _ (by rfl) ⟨by (try dsimp only); omega, by simp, by (try dsimp only); omega, b4, b5, fun k => absurd k z.1.1⟩ _ _ _ _ (fun _ => by (try dsimp only); omega) rfl rfl h8 (fun _ => by (try dsimp only); omega)
  | readExit i d =>
    simp only [stepRefScale]; split
    · exact h
    · rename_i p e; obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, b7⟩ := W i p e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; have b7 := b7 (by omega)
        by_cases c : p.nestDepth - 1 = 0
        · simp only [c, beq_self_eq_true, if_true]
          exact up s h i p e _ (by rfl) ⟨Nat.zero_le _, rfl, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); rw [Nat.succ_mul]; omega, fun k => absurd k z.1⟩ _ _ _ _ (fun _ => by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by rw [Nat.succ_mul]; omega) (fun k => absurd k (Nat.lt_irrefl 0))
        · have c' : (p.nestDepth - 1 == 0) = false := by simpa using c
          simp only [c', if_false, Bool.false_eq_true]
          exact up s h i p e _ (by rfl) ⟨by (try dsimp only); omega, rfl, by (try dsimp only); omega, by (try dsimp only); omega, by simp only [Nat.add_zero]; omega, fun k => absurd k z.1⟩ _ _ _ _ (fun _ => by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by simp only [Nat.add_zero]; omega) (fun _ => by (try dsimp only); omega)
  | finishReader i =>
    simp only [stepRefScale]; split
    · exact h
    · rename_i p e; obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, b7⟩ := W i p e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at z
        exact up s h i p e _ (by rfl) ⟨b1, b2, b3, b4, b5, fun _ => ⟨z.1.2, z.2, by (try dsimp only); omega⟩⟩ _ _ _ _ (fun _ => rfl) rfl rfl h8 b7
theorem V (l : List RefScaleOp) (s : RefScaleState) (h : K s) : ValidRefScale (runRefScale s l) := by
  induction l generalizing s with
  | nil => exact h.1
  | cons o t ih => exact ih _ (step_ok' s o h)
theorem en (s : RefScaleState) (i : Nat) (p : ReaderTask) (n : NoDupNat (s.readers.map (·.tid))) (e : getReader i s.readers = some p) (a : p.finished = false) (b : p.completedLoops < s.nloops) (c : p.nestDepth < s.maxNest) : ∃ s', stepRefScale s (.readEnter i) = s' ∧ s'.nloops = s.nloops ∧ s'.maxNest = s.maxNest ∧ s'.baseOverheadNs = s.baseOverheadNs ∧ NoDupNat (s'.readers.map (·.tid)) ∧ getReader i s'.readers = some { p with nestDepth := p.nestDepth + 1, inSection := true, enterCount := p.enterCount + 1 } := by
  have k := ku i (fun x => { x with nestDepth := x.nestDepth + 1, inSection := true, enterCount := x.enterCount + 1 }) _ p e n rfl
  refine ⟨_, rfl, ?_⟩; simp only [stepRefScale, e]; rw [if_neg (by simp [a]; omega)]; exact ⟨rfl, rfl, rfl, by rw [k.2.1]; exact n, k.2.2.2.2.1⟩
theorem xt (s : RefScaleState) (i d : Nat) (p : ReaderTask) (n : NoDupNat (s.readers.map (·.tid))) (e : getReader i s.readers = some p) (a : p.finished = false) (c : p.nestDepth ≠ 0) : ∃ s', stepRefScale s (.readExit i d) = s' ∧ s'.baseOverheadNs = s.baseOverheadNs ∧ NoDupNat (s'.readers.map (·.tid)) ∧ getReader i s'.readers = some { p with nestDepth := p.nestDepth - 1, inSection := decide (0 < p.nestDepth - 1), exitCount := p.exitCount + 1, completedLoops := p.completedLoops + (if p.nestDepth - 1 == 0 then 1 else 0), totalNs := p.totalNs + ((if p.nestDepth - 1 == 0 then s.baseOverheadNs else 0) + d) } := by
  have k := ku i (fun x => { x with nestDepth := p.nestDepth - 1, inSection := decide (0 < p.nestDepth - 1), exitCount := x.exitCount + 1, completedLoops := x.completedLoops + (if p.nestDepth - 1 == 0 then 1 else 0), totalNs := x.totalNs + ((if p.nestDepth - 1 == 0 then s.baseOverheadNs else 0) + d) }) _ p e n rfl
  refine ⟨_, rfl, ?_⟩; simp only [stepRefScale, e]; rw [if_neg (by simp [a, c])]; exact ⟨rfl, by rw [k.2.1]; exact n, k.2.2.2.2.1⟩
theorem c7 (s : RefScaleState) (i : Nat) (r : ReaderTask) (d1 d2 : Nat) (h : ValidRefScale s) (m : s.maxNest ≥ 2) (e : getReader i s.readers = some r) (a : r.finished = false) (z : r.nestDepth = 0) (c : r.completedLoops < s.nloops) :
    (getReader i (runRefScale s [.readEnter i, .readEnter i, .readExit i d1, .readExit i d2]).readers).map (fun x => (x.nestDepth, x.completedLoops, x.totalNs, x.enterCount, x.exitCount)) = some (0, r.completedLoops + 1, r.totalNs + s.baseOverheadNs + d1 + d2, r.enterCount + 2, r.exitCount + 2) := by
  obtain ⟨u1, q1, l1, m1, b1, n1, g1⟩ := en s i r h.2.2.2.1 e a c (by omega)
  obtain ⟨u2, q2, l2, m2, b2, n2, g2⟩ := en u1 i _ n1 g1 a (by rw [l1]; exact c) (by rw [m1]; (try dsimp only); omega)
  obtain ⟨u3, q3, b3, n3, g3⟩ := xt u2 i d1 _ n2 g2 a (by simp)
  obtain ⟨u4, q4, b4, n4, g4⟩ := xt u3 i d2 _ n3 g3 a (by simp)
  simp only [runRefScale]; rw [q1, q2, q3, q4, g4]; simp [z, b3, b2, b1]; omega
theorem ini (p : ScalePrim) (a b c : Nat) (h1 : a > 0) (h2 : b > 0) (h3 : c > 0) : K (initRefScale p a b c) := ⟨⟨h1, h2, h3, trivial, rfl, rfl, rfl, by simp [initRefScale], fun x m => (by cases m)⟩, fun x m => (by cases m)⟩
--nostep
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
--nohint s1
--nohint s2
--nohint s3
--nohint B
--nohint K
--nohint up
--nohint V
--nohint en
--nohint xt
--nohint c7
--nohint ini



theorem run_ok (ops : List RefScaleOp) (s : RefScaleState) (h : ValidRefScale s) (hf : False) : ValidRefScale (runRefScale s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b c; exact V _ _ (ini _ _ _ _ a b c)
  · (simp_all [NoDupNat, getReader, setReader, sumNest, sumLoops, sumTotalNs, initRefScale, rejScale, stepRefScale, runRefScale, ValidRefScale, refScaleWitness, getReader_mem, getReader_none, getReader_isNone, NoDupNat_append, setReader_len_le, setReader_len_eq, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setReader_id, setReader_yw, setReader_getReader_fs, setReader_getReader_fo, setReader_NoDupNat_yk, getReader_pk]; done)
  · (simp_all [NoDupNat, getReader, setReader, sumNest, sumLoops, sumTotalNs, initRefScale, rejScale, stepRefScale, runRefScale, ValidRefScale, refScaleWitness, getReader_mem, getReader_none, getReader_isNone, NoDupNat_append, setReader_len_le, setReader_len_eq, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setReader_id, setReader_yw, setReader_getReader_fs, setReader_getReader_fo, setReader_NoDupNat_yk, getReader_pk]; done)
  · (simp_all [NoDupNat, getReader, setReader, sumNest, sumLoops, sumTotalNs, initRefScale, rejScale, stepRefScale, runRefScale, ValidRefScale, refScaleWitness, getReader_mem, getReader_none, getReader_isNone, NoDupNat_append, setReader_len_le, setReader_len_eq, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setReader_id, setReader_yw, setReader_getReader_fs, setReader_getReader_fo, setReader_NoDupNat_yk, getReader_pk]; done)
  · (simp_all [NoDupNat, getReader, setReader, sumNest, sumLoops, sumTotalNs, initRefScale, rejScale, stepRefScale, runRefScale, ValidRefScale, refScaleWitness, getReader_mem, getReader_none, getReader_isNone, NoDupNat_append, setReader_len_le, setReader_len_eq, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setReader_id, setReader_yw, setReader_getReader_fs, setReader_getReader_fo, setReader_NoDupNat_yk, getReader_pk]; done)
  · grind [ValidRefScale, stepRefScale, NoDupNat, getReader, setReader, sumNest, sumLoops, sumTotalNs, rejScale, getReader_mem, getReader_none, getReader_isNone, NoDupNat_append, setReader_len_le, setReader_len_eq, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setReader_id, setReader_yw, setReader_getReader_fs, setReader_getReader_fo, setReader_NoDupNat_yk, getReader_pk]
  · grind [ValidRefScale, stepRefScale, NoDupNat, getReader, setReader, sumNest, sumLoops, sumTotalNs, rejScale, getReader_mem, getReader_none, getReader_isNone, NoDupNat_append, setReader_len_le, setReader_len_eq, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_setReader_id, setReader_yw, setReader_getReader_fs, setReader_getReader_fo, setReader_NoDupNat_yk, getReader_pk]
  · first | (rename_i h m e a z c; exact c7 _ _ _ _ _ h m e a z c) | (rename_i h m e a z c q; exact c7 _ _ _ _ _ h m e a z c)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
