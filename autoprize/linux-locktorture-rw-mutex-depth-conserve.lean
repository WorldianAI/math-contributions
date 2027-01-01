/-
  AutoPrize (autoprize.org), problem linux-locktorture-rw-mutex-depth-conserve
  Accepted 2026-12-31, proof id 61265, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getWorker_mem (k : Nat) (l : List WorkerCtx) (e : WorkerCtx) (h : getWorker k l = some e) : e ∈ l ∧ e.wid = k := by
  induction l <;> first | grind [getWorker] | grind (splits := 20) [getWorker, Option.isSome]
theorem getWorker_none (k : Nat) (l : List WorkerCtx) (h : getWorker k l = none) : ∀ e ∈ l, e.wid ≠ k := by
  induction l <;> first | grind [getWorker] | grind (splits := 20) [getWorker, Option.isSome]
theorem getWorker_isNone (k : Nat) (l : List WorkerCtx) (h : (getWorker k l).isSome = false) : getWorker k l = none := by
  induction l <;> first | grind [getWorker, Option.isSome] | grind (splits := 20) [getWorker, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setWorker_len_le (wid : Nat) (f : WorkerCtx → WorkerCtx) (l : List WorkerCtx) : (setWorker wid f l).length ≤ l.length := by
  induction l <;> first | grind [setWorker] | grind (splits := 20) [setWorker, Option.isSome]
theorem setWorker_len_eq (wid : Nat) (f : WorkerCtx → WorkerCtx) (l : List WorkerCtx) : (setWorker wid f l).length = l.length := by
  induction l <;> first | grind [setWorker] | grind (splits := 20) [setWorker, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getWorker_gs (wid : Nat) (l : List WorkerCtx) (x : WorkerCtx) (h : getWorker wid l = some x) : x ∈ l ∧ (x.wid == wid) := by
  induction l <;> first | grind [getWorker] | grind (splits := 20) [getWorker, Option.isSome]
theorem getWorker_gn (wid : Nat) (l : List WorkerCtx) (h : getWorker wid l = none) : ∀ x ∈ l, ¬(x.wid == wid) := by
  induction l <;> first | grind [getWorker] | grind (splits := 20) [getWorker, Option.isSome]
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
theorem NoDupNat_wid_ap_id (a : WorkerCtx) (l : List WorkerCtx) (h : NoDupNat (l.map (·.wid))) (h2 : ∀ x ∈ l, x.wid ≠ a.wid) : NoDupNat ((l ++ [a]).map (·.wid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setWorker_wid_s_hh (wid : Nat) (f : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (hf_f : ∀ x, (f x).wid = x.wid) : ((setWorker wid f l).map (·.wid)).Sublist (l.map (·.wid)) := by
  induction l with
  | nil => simp [setWorker]
  | cons a0 t ih =>
    simp only [setWorker, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_wid_setWorker_id (wid : Nat) (f : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (hf_f : ∀ x, (f x).wid = x.wid) (h : NoDupNat (l.map (·.wid))) : NoDupNat ((setWorker wid f l).map (·.wid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setWorker_wid_s_hh wid f l hf_f)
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
theorem NoDupNat_WorkerCtx_wid_uq_hh (l : List WorkerCtx) (hn : NoDupNat (l.map (·.wid))) (x y : WorkerCtx) (hx : x ∈ l) (hy : y ∈ l) (e : x.wid = y.wid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_WorkerCtx_wid_ax_hh (l : List WorkerCtx) (a : WorkerCtx) (hn : NoDupNat (l.map (·.wid))) (h : ∀ y ∈ l, y.wid ≠ a.wid) : NoDupNat ((l ++ [a]).map (·.wid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setWorker_yw (wid0 : Nat) (f0 : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (x : WorkerCtx) (h : x ∈ setWorker wid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.wid = wid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setWorker] at h
  | cons a0 t ih => simp only [setWorker] at h; grind
theorem setWorker_yz_hh (wid0 : Nat) (f0 : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (h : ∀ y ∈ l, y.wid ≠ wid0) : setWorker wid0 f0 l = l := by
  induction l with
  | nil => simp [setWorker]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setWorker, *]
theorem setWorker_wid_yk_hh (wid0 : Nat) (f0 : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (hf : ∀ y, (f0 y).wid = y.wid) (hn : (l.map (·.wid)).Nodup) (x : WorkerCtx) (h : x ∈ setWorker wid0 f0 l) : (x ∈ l ∧ x.wid ≠ wid0) ∨ ∃ y ∈ l, y.wid = wid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setWorker] at h
  | cons a0 t ih => have hz := setWorker_yz_hh wid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setWorker] at h; grind
theorem setWorker_getWorker_fs (wid0 : Nat) (f0 : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (hf : ∀ y, (f0 y).wid = y.wid) : getWorker wid0 (setWorker wid0 f0 l) = (getWorker wid0 l).map f0 := by
  induction l with
  | nil => simp [setWorker, getWorker]
  | cons a0 t ih => by_cases c : a0.wid = wid0 <;> simp [setWorker, getWorker, c, hf, ih]
theorem setWorker_getWorker_fo (wid0 : Nat) (f0 : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (j : Nat) (hf : ∀ y, (f0 y).wid = y.wid) (hj : j ≠ wid0) : getWorker j (setWorker wid0 f0 l) = getWorker j l := by
  induction l with
  | nil => simp [setWorker, getWorker]
  | cons a0 t ih => by_cases c : a0.wid = wid0 <;> by_cases c2 : a0.wid = j <;> first | (simp [setWorker, getWorker, c, c2, hf, ih]; done) | (simp [setWorker, getWorker, c, c2, hf, ih] <;> simp_all; done) | grind [setWorker, getWorker]
theorem setWorker_NoDupNat_yi_hh (wid0 : Nat) (f0 : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (y : WorkerCtx) (hn : NoDupNat (l.map (·.wid))) (h : y ∈ l) : (y ∈ setWorker wid0 f0 l ∧ y.wid ≠ wid0) ∨ (f0 y ∈ setWorker wid0 f0 l ∧ y.wid = wid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setWorker_yz_hh wid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.wid = wid0
      · exact Or.inr ⟨by simp [setWorker, c], c⟩
      · exact Or.inl ⟨by simp [setWorker, c], c⟩
    · by_cases c : a0.wid = wid0
      · have e : y.wid ≠ wid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setWorker, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setWorker, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setWorker, c, q.1], q.2⟩
grind_pattern setWorker_NoDupNat_yi_hh => setWorker wid0 f0 l, y ∈ l
theorem setWorker_NoDupNat_ye_hh (wid0 : Nat) (f0 : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (e x : WorkerCtx) (hf : ∀ y, (f0 y).wid = y.wid) (hn : NoDupNat (l.map (·.wid))) (hm : e ∈ l) (hk : e.wid = wid0) (h : x ∈ setWorker wid0 f0 l) : (x ∈ l ∧ x.wid ≠ wid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setWorker_wid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_WorkerCtx_wid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setWorker_NoDupNat_ye_hh => x ∈ setWorker wid0 f0 l, e ∈ l
theorem setWorker_NoDupNat_yk (wid0 : Nat) (f0 : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (hf : ∀ y, (f0 y).wid = y.wid) (hn : NoDupNat (l.map (·.wid))) (x : WorkerCtx) (h : x ∈ setWorker wid0 f0 l) : (x ∈ l ∧ x.wid ≠ wid0) ∨ ∃ y ∈ l, y.wid = wid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setWorker_wid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getWorker_pk_hh (wid0 : Nat) (l : List WorkerCtx) (e : WorkerCtx) (h : getWorker wid0 l = some e) : e ∈ l ∧ (e.wid == wid0) := by
  induction l generalizing e with
  | nil => simp [getWorker] at h
  | cons a0 t ih => first | grind [getWorker] | (simp only [getWorker] at h; (repeat' split at h) <;> grind)
grind_pattern getWorker_pk_hh => getWorker wid0 l, some e
theorem getWorker_pk (wid0 : Nat) (l : List WorkerCtx) (e : WorkerCtx) (h : getWorker wid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getWorker] at h
  | cons a0 t ih => first | grind [getWorker] | (simp only [getWorker] at h; (repeat' split at h) <;> grind)
theorem setWorker_mp_hh (wid0 : Nat) (f0 : WorkerCtx → WorkerCtx) (l : List WorkerCtx) : setWorker wid0 f0 l = l.map (fun y => (if y.wid == wid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setWorker, List.map_cons, ih]
theorem setWorker_mp_e_hh (wid0 : Nat) (f0 : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (x : WorkerCtx) (h : x ∈ setWorker wid0 f0 l) : ∃ y ∈ l, x = (if y.wid == wid0 then f0 y else y) := by
  rw [setWorker_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setWorker_mp_e_hh => x ∈ setWorker wid0 f0 l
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
def cn (g : WorkerCtx → Nat) : List WorkerCtx → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : WorkerCtx → Nat) (l : List WorkerCtx) (x : WorkerCtx) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (h : i ∉ l.map (·.wid)) : setWorker i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setWorker]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (p : WorkerCtx) (h : getWorker i l = some p) (n : NoDupNat (l.map (·.wid))) (hk : (f p).wid = p.wid) : (p ∈ l ∧ p.wid = i) ∧ (setWorker i f l).map (·.wid) = l.map (·.wid) ∧ (∀ x ∈ setWorker i f l, x = f p ∨ (x ∈ l ∧ x.wid ≠ i)) ∧ (∀ g : WorkerCtx → Nat, cn g (setWorker i f l) + g p = cn g l + g (f p)) ∧ getWorker i (setWorker i f l) = some (f p) ∧ f p ∈ setWorker i f l ∧ ∀ y ∈ l, y.wid ≠ i → y ∈ setWorker i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getWorker] at h; simp only [setWorker]; split at h
    · rename_i z; cases h; have z' : p.wid = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getWorker]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.wid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getWorker]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List WorkerCtx) (h : getWorker i l = none) : ∀ r ∈ l, r.wid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getWorker] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List WorkerCtx) (h : getWorker i l = none) : i ∉ l.map (·.wid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem rb (a b : TortureRole) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
def RD (w : WorkerCtx) : Nat := if w.role == .reader then w.nestDepth else 0
def WD (w : WorkerCtx) : Nat := if w.role == .writer then w.nestDepth else 0
def AR (w : WorkerCtx) : Nat := if w.role == .reader && 0 < w.nestDepth then 1 else 0
theorem fo (g : WorkerCtx → Nat) (l : List WorkerCtx) (a : Nat) : l.foldl (fun c w => c + g w) a = a + cn g l := by
  induction l generalizing a with
  | nil => rfl
  | cons x t ih => simp only [List.foldl_cons, ih, cn]; omega
theorem s1 (l : List WorkerCtx) : sumReaderDepths l = cn RD l := (fo RD l 0).trans (Nat.zero_add _)
theorem s2 (l : List WorkerCtx) : sumWriterDepths l = cn WD l := (fo WD l 0).trans (Nat.zero_add _)
theorem s3 (l : List WorkerCtx) : countActiveReaders l = cn AR l := by
  unfold countActiveReaders; induction l with
  | nil => rfl
  | cons x t ih => simp only [List.filter_cons, cn, AR]; split
                   · simp only [List.length_cons, ih]; omega
                   · rw [ih]; omega
theorem cl (g : WorkerCtx → Nat) (l : List WorkerCtx) (p : WorkerCtx) (m : p ∈ l) : g p ≤ cn g l := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; omega
                   · have := ih m; omega
theorem cz (g : WorkerCtx → Nat) (l : List WorkerCtx) (h : ∀ x ∈ l, g x = 0) : cn g l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [cn, h a (by simp), ih fun x m => h x (List.mem_cons_of_mem _ m)]
theorem ra (l : List WorkerCtx) : (cn RD l > 0 → cn AR l > 0) ∧ cn AR l ≤ cn RD l := by
  induction l with
  | nil => exact ⟨id, Nat.le_refl _⟩
  | cons a t ih => obtain ⟨i1, i2⟩ := ih; simp only [cn, RD, AR, rb]; by_cases z : a.role = .reader <;> by_cases y : 0 < a.nestDepth <;> simp [z, y] <;> constructor <;> omega
theorem up (s : LockTortureState) (h : ValidLockTorture s) (i : Nat) (w : WorkerCtx) (e : getWorker i s.workers = some w) (f : WorkerCtx → WorkerCtx) (hk : (f w).wid = w.wid) (H : Option Nat) (N R A : Nat) (T1 T2 : Nat)
    (v : (f w).nestDepth ≤ s.maxNest ∧ (f w).nestDepth ≤ (f w).maxObservedDepth ∧ (f w).maxObservedDepth ≤ s.maxNest ∧ (f w).nLocksAcquired = (f w).nLocksReleased + (f w).nestDepth ∧ ((f w).role = .writer → (f w).nestDepth > 0 → H = some (f w).wid))
    (Q : RD w ≤ s.readTotalDepth → WD w ≤ s.writeNestDepth → AR w ≤ s.activeReaderCount → R + RD w = s.readTotalDepth + RD (f w) ∧ N + WD w = s.writeNestDepth + WD (f w) ∧ A + AR w = s.activeReaderCount + AR (f w) ∧ T1 = T2 + R + N)
    (o : ∀ x ∈ s.workers, x.wid ≠ i → x.role = .writer → x.nestDepth > 0 → H = some x.wid) (c1 : H.isSome = true → R = 0 ∧ N > 0) (c2 : H = none → N = 0) (a : Nat) : ValidLockTorture ⟨s.maxNest, setWorker i f s.workers, H, N, R, A, T1, T2, a⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := ku i f _ w e h2 hk; rw [s1] at h3; rw [s2] at h4; rw [s3] at h5
  have k1 := a4 RD; have k2 := a4 WD; have k3 := a4 AR
  obtain ⟨o1, o2, o3, o4⟩ := Q (by rw [h3]; exact cl _ _ _ a1) (by rw [h4]; exact cl _ _ _ a1) (by rw [h5]; exact cl _ _ _ a1)
  have t1 : R = cn RD (setWorker i f s.workers) := by omega
  have t2 : N = cn WD (setWorker i f s.workers) := by omega
  have t3 : A = cn AR (setWorker i f s.workers) := by omega
  have r := ra (setWorker i f s.workers)
  refine ⟨h1, by (try dsimp only); rw [a2]; exact h2, t1.trans (s1 _).symm, t2.trans (s2 _).symm, t3.trans (s3 _).symm, o4, fun k => ⟨(c1 k).1, by have := (c1 k).1; (try dsimp only); omega, (c1 k).2⟩, c2, fun k => ?_, fun x m => ?_⟩
  · have k : R > 0 := k; have j : H = none := by
      cases H with
      | none => rfl
      | some q => have := (c1 rfl).1; omega
    exact ⟨j, c2 j, by have := r.1 (by omega); (try dsimp only); omega⟩
  · rcases a3 x m with q | q
    · rw [q]; exact v
    · obtain ⟨b1, b2, b3, b4, -⟩ := h10 x q.1; exact ⟨b1, b2, b3, b4, o x q.1 q.2⟩
theorem f1 (i : Nat) (f : WorkerCtx → WorkerCtx) (l : List WorkerCtx) (p : WorkerCtx) (h : getWorker i l = some p) (k : ∀ x, (f x).wid = x.wid) : getWorker i (setWorker i f l) = some (f p) := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getWorker] at h; simp only [setWorker]; split at h
    · rename_i z; cases h; rw [if_pos z, getWorker, k, if_pos z]
    · rename_i z; rw [if_neg z, getWorker, if_neg z]; exact ih h
def P (i d : Nat) (H : Option Nat) (N A R M : Nat) (s : LockTortureState) : Prop := ∃ w, getWorker i s.workers = some w ∧ w.role = .writer ∧ w.nestDepth = d ∧ s.maxNest = M ∧ s.readTotalDepth = 0 ∧ s.writeHolder = H ∧ s.writeNestDepth = N ∧ s.totalAcquires = A ∧ s.totalReleases = R
theorem aw (i d : Nat) (H : Option Nat) (N A R M : Nat) (s : LockTortureState) (h : P i d H N A R M s) (l : d < M) (o : H = none ∨ H = some i) : P i (d+1) (some i) (N+1) (A+1) R M (stepTorture s (.acquireWrite i)) := by
  obtain ⟨w, e, r, n, m, t, hh, x1, x2, x3⟩ := h
  rcases o with o | o <;> (rw [o] at hh; simp only [stepTorture, e, hh]; rw [if_neg (by simp [r, rb, bne, t, n, m]; omega)]; exact ⟨_, f1 _ _ _ _ e (fun _ => rfl), r, congrArg (· + 1) n, m, t, rfl, congrArg (· + 1) x1, congrArg (· + 1) x2, x3⟩)
theorem rl (i d N A R M : Nat) (s : LockTortureState) (h : P i (d+1) (some i) N A R M s) : P i d (if d = 0 then none else some i) (N-1) A (R+1) M (stepTorture s (.releaseWrite i)) := by
  obtain ⟨w, e, r, n, m, t, hh, x1, x2, x3⟩ := h
  generalize hq : (if d = 0 then none else some i) = H; simp only [stepTorture, e, hh]; rw [if_neg (by simp [r, rb, bne, n])]
  exact ⟨_, f1 _ _ _ _ e (fun _ => rfl), r, congrArg (· - 1) n, m, t, by (try dsimp only); rw [n, ← hq]; by_cases u : d = 0 <;> simp [u], congrArg (· - 1) x1, x2, congrArg (· + 1) x3⟩
theorem c10 (s : LockTortureState) (i : Nat) (w : WorkerCtx) (h : ValidLockTorture s) (m : s.maxNest ≥ 2) (e : getWorker i s.workers = some w) (r : w.role = .writer) (d : w.nestDepth = 0) (t : s.readTotalDepth = 0) (o : s.writeHolder = none) :
    (runTorture s [.acquireWrite i, .acquireWrite i, .releaseWrite i, .releaseWrite i]).writeHolder = none ∧ (runTorture s [.acquireWrite i, .acquireWrite i, .releaseWrite i, .releaseWrite i]).writeNestDepth = 0 ∧ (runTorture s [.acquireWrite i, .acquireWrite i, .releaseWrite i, .releaseWrite i]).totalAcquires = s.totalAcquires + 2 ∧ (runTorture s [.acquireWrite i, .acquireWrite i, .releaseWrite i, .releaseWrite i]).totalReleases = s.totalReleases + 2 := by
  have p : P i 0 none 0 s.totalAcquires s.totalReleases s.maxNest s := ⟨w, e, r, d, rfl, t, o, h.2.2.2.2.2.2.2.1 o, rfl, rfl⟩
  obtain ⟨w, -, -, -, -, -, q1, q2, q3, q4⟩ := rl _ _ _ _ _ _ _ (rl _ _ _ _ _ _ _ (aw _ _ _ _ _ _ _ _ (aw _ _ _ _ _ _ _ _ p (by omega) (Or.inl rfl)) (by omega) (Or.inr rfl)))
  exact ⟨q1, q2, q3, q4⟩
theorem step_ok (s : LockTortureState) (o : TortureOp) (h : ValidLockTorture s) : ValidLockTorture (stepTorture s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have W : ∀ i p, getWorker i s.workers = some p → p ∈ s.workers ∧ p.wid = i := fun i p e => (ku i id _ p e h2 rfl).1
  cases o with
  | spawnWorker i r =>
    simp only [stepTorture]; split
    · exact h
    · rename_i z; refine ⟨h1, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 (gk _ _ (oi _ (Bool.eq_false_iff.2 z))), ?_, ?_, ?_, h6, h7, h8, h9, fun x m => ?_⟩
      · rw [s1] at h3 ⊢; (try dsimp only); rw [ca, ← h3]; simp only [RD]; split <;> rfl
      · rw [s2] at h4 ⊢; (try dsimp only); rw [ca, ← h4]; simp only [WD]; split <;> rfl
      · rw [s3] at h5 ⊢; (try dsimp only); rw [ca, ← h5]; simp [AR]
      · rcases List.mem_append.1 m with m | m
        · exact h10 x m
        · rw [List.mem_singleton.1 m]; exact ⟨Nat.zero_le _, Nat.le_refl _, Nat.zero_le _, rfl, fun _ k => absurd k (Nat.lt_irrefl 0)⟩
  | acquireRead i =>
    simp only [stepTorture]; split
    · exact h
    · rename_i w e; obtain ⟨m, a0⟩ := W i w e; obtain ⟨b1, b2, b3, b4, b5⟩ := h10 w m; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, bne, rb] at z; have z1 : w.role = .reader := by simpa using z.1.1
        have H : s.writeHolder = none := oi _ (Bool.eq_false_iff.2 z.2); have N := h8 H
        refine up s h i w e _ (by rfl) s.writeHolder s.writeNestDepth _ _ _ _ ⟨by (try dsimp only); omega, by (try dsimp only); split <;> omega, by (try dsimp only); split <;> omega, by (try dsimp only); omega, fun k => by have k : w.role = .writer := k; rw [z1] at k; cases k⟩ (fun u1 u2 u3 => ?_) (fun x m _ k1 k2 => (h10 x m).2.2.2.2 k1 k2) (fun k => absurd k z.2) h8 _
        by_cases z2 : w.nestDepth = 0 <;> simp [RD, WD, AR, rb, z1, z2] <;> omega
  | releaseRead i =>
    simp only [stepTorture]; split
    · exact h
    · rename_i w e; obtain ⟨m, a0⟩ := W i w e; obtain ⟨b1, b2, b3, b4, b5⟩ := h10 w m; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, bne, rb, beq_iff_eq] at z; have z1 : w.role = .reader := by simpa using z.1
        have y := z.2; have R : s.readTotalDepth > 0 := by have := cl RD _ w m; rw [← s1, ← h3] at this; simp [RD, rb, z1] at this; omega
        obtain ⟨H, N, -⟩ := h9 R
        refine up s h i w e _ (by rfl) s.writeHolder s.writeNestDepth _ _ _ _ ⟨by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, fun k => by have k : w.role = .writer := k; rw [z1] at k; cases k⟩ (fun u1 u2 u3 => ?_) (fun x m _ k1 k2 => (h10 x m).2.2.2.2 k1 k2) (fun k => by rw [H] at k; cases k) h8 _
        by_cases z2 : w.nestDepth = 1
        · simp [RD, WD, AR, rb, z1, z2] at u1 u2 u3 ⊢; omega
        · have z3 : 0 < w.nestDepth := by omega
          have z4 : 0 < w.nestDepth - 1 := by omega
          simp [RD, WD, AR, rb, z1, z2, z3, z4] at u1 u2 u3 ⊢; omega
  | acquireWrite i =>
    simp only [stepTorture]; split
    · exact h
    · rename_i w e; obtain ⟨m, a0⟩ := W i w e; obtain ⟨b1, b2, b3, b4, b5⟩ := h10 w m
      have O1 : s.writeHolder = none → ∀ x ∈ s.workers, x.wid ≠ i → x.role = .writer → x.nestDepth > 0 → False := fun q x x1 x2 x3 x4 => by
        have := (h10 x x1).2.2.2.2 x3 x4; rw [q] at this; cases this
      have O2 : ∀ k, s.writeHolder = some k → k = i → ∀ x ∈ s.workers, x.wid ≠ i → x.role = .writer → x.nestDepth > 0 → False := fun k q z x x1 x2 x3 x4 => by
        have := (h10 x x1).2.2.2.2 x3 x4; rw [q] at this; cases this; exact x2 z
      split
      · rename_i q; have O := O1 q; split
        · exact h
        · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, bne, rb] at z; have z1 : w.role = .writer := by simpa using z.1.1.1
          have y : s.readTotalDepth = 0 := by simpa using z.1.2
          refine up s h i w e _ (by rfl) _ _ s.readTotalDepth s.activeReaderCount _ _ ⟨by (try dsimp only); omega, by (try dsimp only); split <;> omega, by (try dsimp only); split <;> omega, by (try dsimp only); omega, fun _ _ => by (try dsimp only); rw [a0]⟩ (fun u1 u2 u3 => ?_) (fun x x1 x2 x3 x4 => (O x x1 x2 x3 x4).elim) (fun _ => ⟨y, Nat.succ_pos _⟩) (fun k => (by cases k)) _
          simp [RD, WD, AR, rb, z1]; omega
      · rename_i k q; split
        · exact h
        · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, bne, rb] at z; have O := O2 k q (by simpa using z.2); have z1 : w.role = .writer := by simpa using z.1.1.1
          have y : s.readTotalDepth = 0 := by simpa using z.1.2
          refine up s h i w e _ (by rfl) _ _ s.readTotalDepth s.activeReaderCount _ _ ⟨by (try dsimp only); omega, by (try dsimp only); split <;> omega, by (try dsimp only); split <;> omega, by (try dsimp only); omega, fun _ _ => by (try dsimp only); rw [a0]⟩ (fun u1 u2 u3 => ?_) (fun x x1 x2 x3 x4 => (O x x1 x2 x3 x4).elim) (fun _ => ⟨y, Nat.succ_pos _⟩) (fun k => (by cases k)) _
          simp [RD, WD, AR, rb, z1]; omega
  | releaseWrite i =>
    simp only [stepTorture]; split
    · exact h
    · rename_i w e; obtain ⟨m, a0⟩ := W i w e; obtain ⟨b1, b2, b3, b4, b5⟩ := h10 w m; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, bne, rb, beq_iff_eq] at z; have z1 : w.role = .writer := by simpa using z.1.1
        have y := z.2; have H : s.writeHolder = some i := by simpa using z.1.2
        have R := (h7 (by rw [H]; rfl)).1; have c := cl WD _ w m; rw [← s2, ← h4] at c; simp [WD, rb, z1] at c
        have O : ∀ x ∈ s.workers, x.wid ≠ i → x.role = .writer → x.nestDepth > 0 → False := fun x x1 x2 x3 x4 => by
          have := (h10 x x1).2.2.2.2 x3 x4; rw [H] at this; cases this; exact x2 rfl
        have S : w.nestDepth = 1 → s.writeNestDepth = 1 := fun q => by
          have k := (ku i (fun x => { x with nestDepth := 0 }) _ w e h2 rfl); have a := k.2.2.2.1 WD
          rw [cz WD (setWorker i (fun x => { x with nestDepth := 0 }) s.workers) fun x x1 => ?_, ← s2, ← h4] at a
          · simp [WD, rb, z1] at a; omega
          · rcases k.2.2.1 x x1 with r | r
            · rw [r]; simp [WD]
            · simp only [WD, rb]; split
              · rename_i t; exact Nat.eq_zero_of_not_pos fun j => O x r.1 r.2 (by simpa using t) j
              · rfl
        refine up s h i w e _ (by rfl) _ _ s.readTotalDepth s.activeReaderCount _ _ ⟨by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, fun _ k => ?_⟩ (fun u1 u2 u3 => ?_) (fun x x1 x2 x3 x4 => (O x x1 x2 x3 x4).elim) (fun k => ?_) (fun k => ?_) _
        · have k : w.nestDepth - 1 > 0 := k; rw [if_neg (by simp only [beq_iff_eq]; omega)]; exact congrArg some a0.symm
        · simp [RD, WD, AR, rb, z1]; omega
        · refine ⟨R, ?_⟩; split at k
          · cases k
          · rename_i t; simp only [beq_iff_eq] at t; omega
        · split at k
          · rename_i t; simp only [beq_iff_eq] at t; have := S t; omega
          · cases k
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
--nohint rb
--nohint RD
--nohint WD
--nohint AR
--nohint fo
--nohint s1
--nohint s2
--nohint s3
--nohint cl
--nohint cz
--nohint ra
--nohint up



theorem run_ok (ops : List TortureOp) : ∀ s, ValidLockTorture s → ValidLockTorture (runTorture s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLockTorture, initTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10]; done) | grind [ValidLockTorture, initTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10] | (simp [ValidLockTorture, initTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10]; omega))
  · grind [ValidLockTorture, stepTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10]
  · grind [ValidLockTorture, stepTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10]
  · grind [ValidLockTorture, stepTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10]
  · grind [ValidLockTorture, stepTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10]
  · grind [ValidLockTorture, stepTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10]
  · grind [ValidLockTorture, stepTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10]
  · ((try simp only [stepTorture]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidLockTorture, stepTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10])
  · ((try simp only [stepTorture]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidLockTorture, stepTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10])
  · ((try simp only [stepTorture]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidLockTorture, stepTorture, NoDupNat, getWorker, setWorker, sumReaderDepths, sumWriterDepths, countActiveReaders, rejTorture, getWorker_mem, getWorker_none, getWorker_isNone, NoDupNat_append, setWorker_len_le, setWorker_len_eq, NoDupNat_app, NoDupNat_cat, getWorker_gs, getWorker_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_wid_ap_id, NoDupNat_wid_setWorker_id, setWorker_yw, setWorker_getWorker_fs, setWorker_getWorker_fo, setWorker_NoDupNat_yk, getWorker_pk, f1, aw, rl, c10])
  · rename_i h m e r d t o; exact (c10 _ _ _ h m e r d t o).1
  · rename_i h m e r d t o; exact (c10 _ _ _ h m e r d t o).2.1
  · rename_i h m e r d t o; exact (c10 _ _ _ h m e r d t o).2.2.1
  · rename_i h m e r d t o; exact (c10 _ _ _ h m e r d t o).2.2.2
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
