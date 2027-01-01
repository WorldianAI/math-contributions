/-
  AutoPrize (autoprize.org), problem linux-futex-waitwake-bitset-requeue-eagain
  Accepted 2026-12-31, proof id 60156, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getBucket_mem (k : Nat) (l : List FutexBucket) (e : FutexBucket) (h : getBucket k l = some e) : e ∈ l ∧ e.uaddr = k := by
  induction l <;> first | grind [getBucket] | grind (splits := 20) [getBucket, Option.isSome]
theorem getBucket_none (k : Nat) (l : List FutexBucket) (h : getBucket k l = none) : ∀ e ∈ l, e.uaddr ≠ k := by
  induction l <;> first | grind [getBucket] | grind (splits := 20) [getBucket, Option.isSome]
theorem getBucket_isNone (k : Nat) (l : List FutexBucket) (h : (getBucket k l).isSome = false) : getBucket k l = none := by
  induction l <;> first | grind [getBucket, Option.isSome] | grind (splits := 20) [getBucket, Option.isSome, Option.isSome]
theorem mapBucket_mem (k : Nat) (fn : FutexBucket → FutexBucket) (l : List FutexBucket) (x : FutexBucket) (h : x ∈ mapBucket k fn l) : x ∈ l ∨ ∃ e, getBucket k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getBucket, mapBucket] | grind (splits := 20) [getBucket, mapBucket, Option.isSome]
theorem mapBucket_same (k : Nat) (fn : FutexBucket → FutexBucket) (l : List FutexBucket) (hf : ∀ e, (fn e).uaddr = e.uaddr) : getBucket k (mapBucket k fn l) = (getBucket k l).map fn := by
  induction l <;> first | grind [getBucket, mapBucket] | grind (splits := 20) [getBucket, mapBucket, Option.isSome]
theorem mapBucket_other (k j : Nat) (fn : FutexBucket → FutexBucket) (l : List FutexBucket) (hf : ∀ e, (fn e).uaddr = e.uaddr) (h : j ≠ k) : getBucket j (mapBucket k fn l) = getBucket j l := by
  induction l <;> first | grind [getBucket, mapBucket] | grind (splits := 20) [getBucket, mapBucket, Option.isSome]
theorem totalWaiters_mapBucket (k : Nat) (fn : FutexBucket → FutexBucket) (l : List FutexBucket) (e : FutexBucket) (h : getBucket k l = some e) : totalWaiters (mapBucket k fn l) + (e.waiters.length) = totalWaiters l + ((fn e).waiters.length) := by
  induction l <;> first | grind [getBucket, mapBucket, totalWaiters] | grind (splits := 20) [getBucket, mapBucket, totalWaiters, Option.isSome]
theorem totalWaiters_getBucket_le (k : Nat) (l : List FutexBucket) (e : FutexBucket) (h : getBucket k l = some e) : (e.waiters.length) ≤ totalWaiters l := by
  induction l <;> first | grind [getBucket, totalWaiters] | grind (splits := 20) [getBucket, totalWaiters, Option.isSome]
theorem mapBucket_length (k : Nat) (fn : FutexBucket → FutexBucket) (l : List FutexBucket) : (mapBucket k fn l).length = l.length := by
  induction l <;> first | grind [mapBucket] | grind (splits := 20) [mapBucket, Option.isSome]
theorem totalWaiters_append (l m : List FutexBucket) : totalWaiters (l ++ m) = totalWaiters l + totalWaiters m := by
  induction l <;> first | grind [totalWaiters] | grind (splits := 20) [totalWaiters, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getBucket_gs (uaddr : Nat) (l : List FutexBucket) (x : FutexBucket) (h : getBucket uaddr l = some x) : x ∈ l ∧ (x.uaddr == uaddr) := by
  induction l <;> first | grind [getBucket] | grind (splits := 20) [getBucket, Option.isSome]
theorem getBucket_gn (uaddr : Nat) (l : List FutexBucket) (h : getBucket uaddr l = none) : ∀ x ∈ l, ¬(x.uaddr == uaddr) := by
  induction l <;> first | grind [getBucket] | grind (splits := 20) [getBucket, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem totalWaiters_app_add  (l m : List FutexBucket) : totalWaiters  (l ++ m) = totalWaiters  l + totalWaiters  m := by
  induction l <;> first | grind [totalWaiters] | grind (splits := 20) [totalWaiters, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_uaddr_ap_id (a : FutexBucket) (l : List FutexBucket) (h : NoDupNat (l.map (·.uaddr))) (h2 : ∀ x ∈ l, x.uaddr ≠ a.uaddr) : NoDupNat ((l ++ [a]).map (·.uaddr)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapBucket_uaddr_s_hh (uaddr : Nat) (f : FutexBucket → FutexBucket) (l : List FutexBucket) (hf_f : ∀ x, (f x).uaddr = x.uaddr) : ((mapBucket uaddr f l).map (·.uaddr)).Sublist (l.map (·.uaddr)) := by
  induction l with
  | nil => simp [mapBucket]
  | cons a0 t ih =>
    simp only [mapBucket, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_uaddr_mapBucket_id (uaddr : Nat) (f : FutexBucket → FutexBucket) (l : List FutexBucket) (hf_f : ∀ x, (f x).uaddr = x.uaddr) (h : NoDupNat (l.map (·.uaddr))) : NoDupNat ((mapBucket uaddr f l).map (·.uaddr)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapBucket_uaddr_s_hh uaddr f l hf_f)
theorem totalWaiters_getBucket_fle  (k0 : Nat) (l0 : List FutexBucket) (e0 : FutexBucket) (h : getBucket k0 l0 = some e0) : e0.waiters.length ≤ totalWaiters l0 := by
  induction l0 with
  | nil => simp [getBucket] at h
  | cons a0 t0 ih =>
    simp only [getBucket] at h; split at h
    · cases h; simp only [totalWaiters]; omega
    · have := ih h; simp only [totalWaiters]; omega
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
theorem NoDupNat_FutexWaiter_tid_uq_hh (l : List FutexWaiter) (hn : NoDupNat (l.map (·.tid))) (x y : FutexWaiter) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_FutexWaiter_tid_ax_hh (l : List FutexWaiter) (a : FutexWaiter) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_FutexBucket_uaddr_uq_hh (l : List FutexBucket) (hn : NoDupNat (l.map (·.uaddr))) (x y : FutexBucket) (hx : x ∈ l) (hy : y ∈ l) (e : x.uaddr = y.uaddr) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_FutexBucket_uaddr_ax_hh (l : List FutexBucket) (a : FutexBucket) (hn : NoDupNat (l.map (·.uaddr))) (h : ∀ y ∈ l, y.uaddr ≠ a.uaddr) : NoDupNat ((l ++ [a]).map (·.uaddr)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem mapBucket_yw (uaddr0 : Nat) (f0 : FutexBucket → FutexBucket) (l : List FutexBucket) (x : FutexBucket) (h : x ∈ mapBucket uaddr0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.uaddr = uaddr0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapBucket] at h
  | cons a0 t ih => simp only [mapBucket] at h; grind
theorem mapBucket_yz_hh (uaddr0 : Nat) (f0 : FutexBucket → FutexBucket) (l : List FutexBucket) (h : ∀ y ∈ l, y.uaddr ≠ uaddr0) : mapBucket uaddr0 f0 l = l := by
  induction l with
  | nil => simp [mapBucket]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapBucket, *]
theorem mapBucket_uaddr_yk_hh (uaddr0 : Nat) (f0 : FutexBucket → FutexBucket) (l : List FutexBucket) (hf : ∀ y, (f0 y).uaddr = y.uaddr) (hn : (l.map (·.uaddr)).Nodup) (x : FutexBucket) (h : x ∈ mapBucket uaddr0 f0 l) : (x ∈ l ∧ x.uaddr ≠ uaddr0) ∨ ∃ y ∈ l, y.uaddr = uaddr0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapBucket] at h
  | cons a0 t ih => have hz := mapBucket_yz_hh uaddr0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapBucket] at h; grind
theorem totalWaiters_mapBucket_ym_hh  (uaddr0 : Nat) (f0 : FutexBucket → FutexBucket) (l : List FutexBucket) (e : FutexBucket) (hn : (l.map (·.uaddr)).Nodup) (hm : e ∈ l) (hk : e.uaddr = uaddr0) : totalWaiters  (mapBucket uaddr0 f0 l) + totalWaiters  [e] = totalWaiters  l + totalWaiters  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := mapBucket_yz_hh uaddr0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [mapBucket, totalWaiters, w, hk]; try omega
    · have := i g; have c : ¬ (a0.uaddr = uaddr0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [mapBucket, totalWaiters, c] at *; omega
theorem totalWaiters_mapBucket_NoDupNat_yp_hh  (uaddr0 : Nat) (f0 : FutexBucket → FutexBucket) (l : List FutexBucket) (e : FutexBucket) (hn : NoDupNat (l.map (·.uaddr))) (hm : e ∈ l) (hk : e.uaddr = uaddr0) : totalWaiters  (mapBucket uaddr0 f0 l) + totalWaiters  [e] = totalWaiters  l + totalWaiters  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact totalWaiters_mapBucket_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern totalWaiters_mapBucket_NoDupNat_yp_hh => totalWaiters  (mapBucket uaddr0 f0 l), e ∈ l
theorem mapBucket_getBucket_fs (uaddr0 : Nat) (f0 : FutexBucket → FutexBucket) (l : List FutexBucket) (hf : ∀ y, (f0 y).uaddr = y.uaddr) : getBucket uaddr0 (mapBucket uaddr0 f0 l) = (getBucket uaddr0 l).map f0 := by
  induction l with
  | nil => simp [mapBucket, getBucket]
  | cons a0 t ih => by_cases c : a0.uaddr = uaddr0 <;> simp [mapBucket, getBucket, c, hf, ih]
theorem mapBucket_getBucket_fo (uaddr0 : Nat) (f0 : FutexBucket → FutexBucket) (l : List FutexBucket) (j : Nat) (hf : ∀ y, (f0 y).uaddr = y.uaddr) (hj : j ≠ uaddr0) : getBucket j (mapBucket uaddr0 f0 l) = getBucket j l := by
  induction l with
  | nil => simp [mapBucket, getBucket]
  | cons a0 t ih => by_cases c : a0.uaddr = uaddr0 <;> by_cases c2 : a0.uaddr = j <;> first | (simp [mapBucket, getBucket, c, c2, hf, ih]; done) | (simp [mapBucket, getBucket, c, c2, hf, ih] <;> simp_all; done) | grind [mapBucket, getBucket]
theorem mapBucket_NoDupNat_yi_hh (uaddr0 : Nat) (f0 : FutexBucket → FutexBucket) (l : List FutexBucket) (y : FutexBucket) (hn : NoDupNat (l.map (·.uaddr))) (h : y ∈ l) : (y ∈ mapBucket uaddr0 f0 l ∧ y.uaddr ≠ uaddr0) ∨ (f0 y ∈ mapBucket uaddr0 f0 l ∧ y.uaddr = uaddr0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapBucket_yz_hh uaddr0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.uaddr = uaddr0
      · exact Or.inr ⟨by simp [mapBucket, c], c⟩
      · exact Or.inl ⟨by simp [mapBucket, c], c⟩
    · by_cases c : a0.uaddr = uaddr0
      · have e : y.uaddr ≠ uaddr0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapBucket, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapBucket, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapBucket, c, q.1], q.2⟩
grind_pattern mapBucket_NoDupNat_yi_hh => mapBucket uaddr0 f0 l, y ∈ l
theorem mapBucket_NoDupNat_ye_hh (uaddr0 : Nat) (f0 : FutexBucket → FutexBucket) (l : List FutexBucket) (e x : FutexBucket) (hf : ∀ y, (f0 y).uaddr = y.uaddr) (hn : NoDupNat (l.map (·.uaddr))) (hm : e ∈ l) (hk : e.uaddr = uaddr0) (h : x ∈ mapBucket uaddr0 f0 l) : (x ∈ l ∧ x.uaddr ≠ uaddr0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapBucket_uaddr_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_FutexBucket_uaddr_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapBucket_NoDupNat_ye_hh => x ∈ mapBucket uaddr0 f0 l, e ∈ l
theorem mapBucket_NoDupNat_yk (uaddr0 : Nat) (f0 : FutexBucket → FutexBucket) (l : List FutexBucket) (hf : ∀ y, (f0 y).uaddr = y.uaddr) (hn : NoDupNat (l.map (·.uaddr))) (x : FutexBucket) (h : x ∈ mapBucket uaddr0 f0 l) : (x ∈ l ∧ x.uaddr ≠ uaddr0) ∨ ∃ y ∈ l, y.uaddr = uaddr0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapBucket_uaddr_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getBucket_pk_hh (uaddr0 : Nat) (l : List FutexBucket) (e : FutexBucket) (h : getBucket uaddr0 l = some e) : e ∈ l ∧ (e.uaddr == uaddr0) := by
  induction l generalizing e with
  | nil => simp [getBucket] at h
  | cons a0 t ih => first | grind [getBucket] | (simp only [getBucket] at h; (repeat' split at h) <;> grind)
grind_pattern getBucket_pk_hh => getBucket uaddr0 l, some e
theorem getBucket_pk (uaddr0 : Nat) (l : List FutexBucket) (e : FutexBucket) (h : getBucket uaddr0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getBucket] at h
  | cons a0 t ih => first | grind [getBucket] | (simp only [getBucket] at h; (repeat' split at h) <;> grind)
theorem totalWaiters_ml_hh  (l : List FutexBucket) (e : FutexBucket) (h : e ∈ l) : totalWaiters  [e] ≤ totalWaiters  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalWaiters]; omega
                    · have := ih g; simp only [totalWaiters] at *; omega
grind_pattern totalWaiters_ml_hh => totalWaiters  l, e ∈ l
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ ∀ a, l.count a ≤ 1 := by
  have : NoDupNat l ↔ l.Nodup := by
    induction l with
    | nil => simp [NoDupNat]
    | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
  rw [this, List.nodup_iff_count]
theorem mu (k : Nat) (f : FutexBucket → FutexBucket) (hf : ∀ x, (f x).uaddr = x.uaddr) (l : List FutexBucket) : (mapBucket k f l).map (fun b => b.uaddr) = l.map (fun b => b.uaddr) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapBucket]; split
                   · simp only [List.map_cons, hf]
                   · simp only [List.map_cons, ih]
theorem ct (k : Nat) (f : FutexBucket → FutexBucket) (l : List FutexBucket) (b : FutexBucket) (h : getBucket k l = some b) (a : Nat) : (allWaiterTids (mapBucket k f l)).count a + (b.waiters.map (fun w => w.tid)).count a = (allWaiterTids l).count a + ((f b).waiters.map (fun w => w.tid)).count a := by
  induction l with
  | nil => simp [getBucket] at h
  | cons c t ih => simp only [getBucket] at h; simp only [mapBucket]; split at h
                   · rename_i e; cases h; rw [if_pos e]; simp only [allWaiterTids, List.count_append]; omega
                   · rename_i e; rw [if_neg e]; have := ih h; simp only [allWaiterTids, List.count_append]; omega
theorem tw (k : Nat) (f : FutexBucket → FutexBucket) (l : List FutexBucket) (b : FutexBucket) (h : getBucket k l = some b) : totalWaiters (mapBucket k f l) + b.waiters.length = totalWaiters l + (f b).waiters.length := by
  induction l with
  | nil => simp [getBucket] at h
  | cons c t ih => simp only [getBucket] at h; simp only [mapBucket]; split at h
                   · rename_i e; cases h; rw [if_pos e]; simp only [totalWaiters]; omega
                   · rename_i e; rw [if_neg e]; have := ih h; simp only [totalWaiters]; omega
theorem mb (k : Nat) (f : FutexBucket → FutexBucket) (l : List FutexBucket) (b : FutexBucket) (h : getBucket k l = some b) : b ∈ l ∧ ∀ y ∈ mapBucket k f l, y ∈ l ∨ y = f b := by
  induction l with
  | nil => simp [getBucket] at h
  | cons c t ih => simp only [getBucket] at h; simp only [mapBucket]; split at h
                   · rename_i e; cases h; rw [if_pos e]; exact ⟨by simp, fun y hy => by
                       rcases List.mem_cons.1 hy with g | g
                       · exact Or.inr g
                       · exact Or.inl (List.mem_cons_of_mem _ g)⟩
                   · rename_i e; rw [if_neg e]; have i := ih h; exact ⟨List.mem_cons_of_mem _ i.1, fun y hy => by
                       rcases List.mem_cons.1 hy with g | g
                       · exact Or.inl (by rw [g]; simp)
                       · exact (i.2 y g).imp (List.mem_cons_of_mem _) id⟩
theorem gm (j k : Nat) (f : FutexBucket → FutexBucket) (hf : ∀ x, (f x).uaddr = x.uaddr) (n : ¬ j = k) (l : List FutexBucket) : getBucket k (mapBucket j f l) = getBucket k l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapBucket]; split
                   · rename_i c; have c' : ¬ a.uaddr = k := by simp at c; rw [c]; exact n
                     simp only [getBucket, hf]; rw [if_neg (by simpa using c'), if_neg (by simpa using c')]
                   · simp only [getBucket, ih]
theorem wk (m : Nat) (l : List FutexWaiter) : ∀ n, (wakeMatching n m l).2.length ≤ n ∧ (wakeMatching n m l).1.length + (wakeMatching n m l).2.length = l.length ∧ (∀ x ∈ (wakeMatching n m l).2, x.bitset &&& m ≠ 0) ∧ (∀ x ∈ l, x.bitset &&& m = 0 → x ∈ (wakeMatching n m l).1) ∧ (wakeMatching n m l).1.Sublist l := by
  induction l with
  | nil => intro n; cases n <;> simp [wakeMatching]
  | cons a t ih =>
    intro n; cases n with
    | zero => simp only [wakeMatching]; exact ⟨Nat.le_refl _, rfl, by simp, fun x hx _ => hx, List.Sublist.refl _⟩
    | succ n =>
      simp only [wakeMatching]; split
      · rename_i c; obtain ⟨i1, i2, i3, i4, i5⟩ := ih n; refine ⟨Nat.succ_le_succ i1, by simp only [List.length_cons]; omega, List.forall_mem_cons.2 ⟨by simpa using c, i3⟩, fun x hx e => ?_, i5.cons _⟩
        rcases List.mem_cons.1 hx with g | g
        · rw [g] at e; simp [e] at c
        · exact i4 x g e
      · obtain ⟨i1, i2, i3, i4, i5⟩ := ih (n + 1); refine ⟨i1, by simp only [List.length_cons]; omega, i3, fun x hx e => ?_, i5.cons_cons _⟩
        rcases List.mem_cons.1 hx with g | g
        · rw [g]; simp
        · exact List.mem_cons_of_mem _ (i4 x g e)
def st1 (r : List FutexWaiter) (x : FutexBucket) : FutexBucket := { x with waiters := r }
def st2 (r : List FutexWaiter) (x : FutexBucket) : FutexBucket := { x with waiters := x.waiters ++ r }
theorem g2 (u1 u2 : Nat) (n : ¬ u1 = u2) (r : List FutexWaiter) (l : List FutexBucket) (b : FutexBucket) (h : getBucket u2 l = some b) : getBucket u2 (mapBucket u1 (st1 r) l) = some b := by rw [gm u1 u2 (st1 r) (fun _ => rfl) n]; exact h
theorem rqc (u1 u2 a p q : Nat) (n : ¬ u1 = u2) (l : List FutexBucket) (b1 b2 : FutexBucket) (h1 : getBucket u1 l = some b1) (h2 : getBucket u2 l = some b2) : (allWaiterTids (mapBucket u2 (st2 ((b1.waiters.drop p).take q)) (mapBucket u1 (st1 ((b1.waiters.drop p).drop q)) l))).count a ≤ (allWaiterTids l).count a := by
  have x := ct u1 (st1 ((b1.waiters.drop p).drop q)) l b1 h1 a; have y := ct u2 (st2 ((b1.waiters.drop p).take q)) _ b2 (g2 u1 u2 n ((b1.waiters.drop p).drop q) l b2 h2) a
  have z : (b1.waiters.map (fun w => w.tid)).count a = ((b1.waiters.take p).map (fun w => w.tid)).count a + ((((b1.waiters.drop p).take q).map (fun w => w.tid)).count a + (((b1.waiters.drop p).drop q).map (fun w => w.tid)).count a) := by
    rw [← List.count_append, ← List.map_append, List.take_append_drop, ← List.count_append, ← List.map_append, List.take_append_drop]
  simp only [st2, List.map_append, List.count_append] at y; (try simp only [st1] at x); (try simp only [st1] at y); omega
theorem rqt (u1 u2 p q : Nat) (n : ¬ u1 = u2) (l : List FutexBucket) (b1 b2 : FutexBucket) (h1 : getBucket u1 l = some b1) (h2 : getBucket u2 l = some b2) : totalWaiters (mapBucket u2 (st2 ((b1.waiters.drop p).take q)) (mapBucket u1 (st1 ((b1.waiters.drop p).drop q)) l)) + (b1.waiters.take p).length = totalWaiters l := by
  have x := tw u1 (st1 ((b1.waiters.drop p).drop q)) l b1 h1; have y := tw u2 (st2 ((b1.waiters.drop p).take q)) _ b2 (g2 u1 u2 n ((b1.waiters.drop p).drop q) l b2 h2)
  simp only [st2, st1, List.length_append, List.length_take, List.length_drop] at x y ⊢; omega
theorem ini (l : List Nat) : (∀ b ∈ (initFutex l).buckets, b.waiters = []) ∧ allWaiterTids (initFutex l).buckets = [] ∧ totalWaiters (initFutex l).buckets = 0 ∧ (initFutex l).buckets.map (fun b => b.uaddr) = l := by
  induction l with
  | nil => simp [initFutex, allWaiterTids, totalWaiters]
  | cons a t ih => simp only [initFutex] at ih; simp only [initFutex, List.map_cons, List.forall_mem_cons, allWaiterTids, totalWaiters, ih.2.1, ih.2.2.1, ih.2.2.2]; exact ⟨⟨trivial, ih.1⟩, rfl, rfl, trivial⟩
--nohint nn
--nohint mu
--nohint ct
--nohint tw
--nohint mb
--nohint gm
--nohint wk
--nohint st1
--nohint st2
--nohint g2
--nohint rqc
--nohint rqt
--nohint ini

set_option maxHeartbeats 0 in
theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  simp only [ValidFutex] at h
  cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutex]); (repeat' apply And.intro)))
  · grind [NoDupNat, getBucket, mapBucket, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, mapBucket_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]
  · have q := h.2.1; rw [nn] at q ⊢; intro a
    rename_i u v _ b e; have w := q a; have z := ct u (fun b => { b with uval := v }) _ _ e a; dsimp only at z; omega
  · grind [futexBitsetMatchAny, getBucket, mapBucket, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, mapBucket_length, getBucket_gs, getBucket_gn, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, getBucket_pk]
  · grind [getBucket, mapBucket, totalWaiters, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, getBucket_gs, getBucket_gn, totalWaiters_app_add, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, getBucket_pk]
  · omega
  · grind [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, mapBucket_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]
  · rename_i u t x m c _ b e _; have q := h.2.1; rw [nn] at q ⊢; intro a; have z := ct u (fun x => { x with waiters := x.waiters ++ [{ tid := t, bitset := m }] }) _ _ e a
    simp at c; have c1 := List.count_eq_zero.2 c.2; have w := q a
    simp only [List.map_append, List.count_append, List.map_cons, List.map_nil] at z; by_cases j : t = a
    · rw [j] at c1; rw [j, List.count_singleton_self] at z; rw [j]; omega
    · have k : [t].count a = 0 := List.count_eq_zero.2 (by simpa using fun g : a = t => j g.symm)
      rw [k] at z; omega
  · (simp_all [Option.isSome] <;> grind [futexBitsetMatchAny, getBucket, mapBucket, allWaiterTids, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, mapBucket_length, getBucket_gs, getBucket_gn, NoDupNat_uaddr_mapBucket_id, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk])
  · (simp_all [Option.isSome] <;> grind [futexBitsetMatchAny, getBucket, mapBucket, allWaiterTids, totalWaiters, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, getBucket_gs, getBucket_gn, totalWaiters_app_add, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk])
  · omega
  · grind [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, mapBucket_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]
  · rename_i u n m _ _ b e; have q := h.2.1; rw [nn] at q ⊢; intro a; have z := ct u (fun x => { x with waiters := (wakeMatching n m b.waiters).1 }) _ _ e a
    have k := ((wk m b.waiters n).2.2.2.2.map (fun w => w.tid)).count_le a; have w := q a; dsimp only at z; omega
  · rename_i u n m _ _ b e; have k := mb u (fun x => { x with waiters := (wakeMatching n m b.waiters).1 }) _ _ e; intro y hy w hw; rcases k.2 y hy with g | g
    · exact h.2.2.1 y g w hw
    · rw [g] at hw; exact h.2.2.1 b k.1 w ((wk m b.waiters n).2.2.2.2.subset hw)
  · rename_i u n m _ _ b e; have k := tw u (fun x => { x with waiters := (wakeMatching n m b.waiters).1 }) _ _ e; have w := (wk m b.waiters n).2.1; have z := h.2.2.2.1; dsimp only at k; omega
  · grind [futexBitsetMatchAny, getBucket, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, getBucket_gs, getBucket_gn, getBucket_pk]
  · grind [NoDupNat, getBucket, mapBucket, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, mapBucket_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]
  · rename_i u1 u2 p q n _ _ b1 b2 e1 e2; have k := h.2.1; rw [nn] at k ⊢; intro a; exact Nat.le_trans (rqc u1 u2 a p q (by simpa using n) _ b1 b2 e1 e2) (k a)
  · rename_i u1 u2 p q n _ _ b1 b2 e1 e2; have n' : ¬ u1 = u2 := by simpa using n
    have g := g2 u1 u2 n' ((b1.waiters.drop p).drop q) _ b2 e2
    have k1 := mb u1 (st1 ((b1.waiters.drop p).drop q)) _ _ e1; have k2 := mb u2 (st2 ((b1.waiters.drop p).take q)) _ _ g
    have k3 := (mb u2 id _ _ e2).1
    intro y hy w hw; rcases k2.2 y hy with z | z
    · rcases k1.2 y z with z | z
      · exact h.2.2.1 y z w hw
      · rw [z] at hw; exact h.2.2.1 b1 k1.1 w (List.mem_of_mem_drop (List.mem_of_mem_drop hw))
    · rw [z] at hw; rcases List.mem_append.1 hw with v | v
      · exact h.2.2.1 b2 k3 w v
      · exact h.2.2.1 b1 k1.1 w (List.mem_of_mem_drop (List.mem_of_mem_take v))
  · grind [getBucket, mapBucket, totalWaiters, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, getBucket_gs, getBucket_gn, totalWaiters_app_add, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, getBucket_pk]
  · grind [getBucket, getBucket_mem, getBucket_none, getBucket_isNone, getBucket_gs, getBucket_gn, getBucket_pk]
theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i l ops d; have i := ini l; refine run_ok ops _ ⟨by rw [i.2.2.2]; exact d, by rw [i.2.1]; trivial, fun b hb w hw => ?_, by rw [i.2.2.1]; rfl, rfl⟩; rw [i.1 b hb] at hw; cases hw
  · exact (wk _ _ _).1
  · exact (wk _ _ _).2.1
  · exact (wk _ _ _).2.2.1 _ (by assumption) (by assumption)
  · exact (wk _ _ _).2.2.2.1 _ (by assumption) (by assumption)
  · grind [ValidFutex, stepFutex, futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]
  · grind [ValidFutex, stepFutex, futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]
  · grind [ValidFutex, stepFutex, futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]
  · grind [ValidFutex, stepFutex, futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]
  · (simp_all [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [futexBitsetMatchAny, NoDupNat, getBucket, mapBucket, allWaiterTids, totalWaiters, wakeMatching, getBucket_mem, getBucket_none, getBucket_isNone, mapBucket_mem, mapBucket_same, mapBucket_other, totalWaiters_mapBucket, totalWaiters_getBucket_le, mapBucket_length, totalWaiters_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBucket_gs, getBucket_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWaiters_app_add, NoDupNat_uaddr_ap_id, NoDupNat_uaddr_mapBucket_id, totalWaiters_getBucket_fle, mapBucket_yw, mapBucket_getBucket_fs, mapBucket_getBucket_fo, mapBucket_NoDupNat_yk, getBucket_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
