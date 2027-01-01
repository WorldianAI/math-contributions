/-
  AutoPrize (autoprize.org), problem linux-tick-bcast-oneshot-earliest-wakeup
  Accepted 2026-12-31, proof id 61232, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCpu_mem (k : Nat) (l : List BcastCpu) (e : BcastCpu) (h : getCpu k l = some e) : e ∈ l ∧ e.cpuId = k := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem getCpu_none (k : Nat) (l : List BcastCpu) (h : getCpu k l = none) : ∀ e ∈ l, e.cpuId ≠ k := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem getCpu_isNone (k : Nat) (l : List BcastCpu) (h : (getCpu k l).isSome = false) : getCpu k l = none := by
  induction l <;> first | grind [getCpu, Option.isSome] | grind (splits := 20) [getCpu, Option.isSome, Option.isSome]
theorem removeCid_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeCid k l) : x ∈ l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem removeCid_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeCid k l).length + 1 = l.length := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem removeCid_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeCid k l = l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem removeCid_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeCid k l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem NoDupNat_removeCid (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeCid k l) := by
  induction l <;> first | grind [removeCid, NoDupNat, removeCid_mem] | grind (splits := 20) [removeCid, NoDupNat, removeCid_mem, Option.isSome]
theorem removeCid_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeCid k l := by
  induction l <;> first | grind [removeCid, NoDupNat, removeCid_mem] | grind (splits := 20) [removeCid, NoDupNat, removeCid_mem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setCpu_len_le (cid : Nat) (f : BcastCpu → BcastCpu) (l : List BcastCpu) : (setCpu cid f l).length ≤ l.length := by
  induction l <;> first | grind [setCpu] | grind (splits := 20) [setCpu, Option.isSome]
theorem setCpu_len_eq (cid : Nat) (f : BcastCpu → BcastCpu) (l : List BcastCpu) : (setCpu cid f l).length = l.length := by
  induction l <;> first | grind [setCpu] | grind (splits := 20) [setCpu, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem memCid_iff (k : Nat) (l : List Nat) : memCid k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memCid] | grind (splits := 20) [memCid, Option.isSome]
theorem getCpu_gs (cid : Nat) (l : List BcastCpu) (x : BcastCpu) (h : getCpu cid l = some x) : x ∈ l ∧ (x.cpuId == cid) := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem getCpu_gn (cid : Nat) (l : List BcastCpu) (h : getCpu cid l = none) : ∀ x ∈ l, ¬(x.cpuId == cid) := by
  induction l <;> first | grind [getCpu] | grind (splits := 20) [getCpu, Option.isSome]
theorem memCid_gx (cid : Nat) (l : List Nat) : memCid cid l = true ↔ ∃ x ∈ l, ((x == cid)) := by
  induction l <;> first | grind [memCid] | grind (splits := 20) [memCid, Option.isSome]
theorem removeCid_gm (cid : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeCid cid l) : x ∈ l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem removeCid_gk (cid : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hc : ¬(x == cid)) : x ∈ removeCid cid l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memCid_app_or (cid : Nat) (l m : List Nat) : memCid cid (l ++ m) = (memCid cid l || memCid cid m) := by
  induction l <;> first | grind [memCid] | grind (splits := 20) [memCid, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_cpuId_ap_id (a : BcastCpu) (l : List BcastCpu) (h : NoDupNat (l.map (·.cpuId))) (h2 : ∀ x ∈ l, x.cpuId ≠ a.cpuId) : NoDupNat ((l ++ [a]).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setCpu_cpuId_s_hh (cid : Nat) (f : BcastCpu → BcastCpu) (l : List BcastCpu) (hf_f : ∀ x, (f x).cpuId = x.cpuId) : ((setCpu cid f l).map (·.cpuId)).Sublist (l.map (·.cpuId)) := by
  induction l with
  | nil => simp [setCpu]
  | cons a0 t ih =>
    simp only [setCpu, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpuId_setCpu_id (cid : Nat) (f : BcastCpu → BcastCpu) (l : List BcastCpu) (hf_f : ∀ x, (f x).cpuId = x.cpuId) (h : NoDupNat (l.map (·.cpuId))) : NoDupNat ((setCpu cid f l).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setCpu_cpuId_s_hh cid f l hf_f)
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
theorem NoDupNat_BcastCpu_cpuId_uq_hh (l : List BcastCpu) (hn : NoDupNat (l.map (·.cpuId))) (x y : BcastCpu) (hx : x ∈ l) (hy : y ∈ l) (e : x.cpuId = y.cpuId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BcastCpu_cpuId_ax_hh (l : List BcastCpu) (a : BcastCpu) (hn : NoDupNat (l.map (·.cpuId))) (h : ∀ y ∈ l, y.cpuId ≠ a.cpuId) : NoDupNat ((l ++ [a]).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setCpu_yw (cid0 : Nat) (f0 : BcastCpu → BcastCpu) (l : List BcastCpu) (x : BcastCpu) (h : x ∈ setCpu cid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.cpuId = cid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setCpu] at h
  | cons a0 t ih => simp only [setCpu] at h; grind
theorem setCpu_yz_hh (cid0 : Nat) (f0 : BcastCpu → BcastCpu) (l : List BcastCpu) (h : ∀ y ∈ l, y.cpuId ≠ cid0) : setCpu cid0 f0 l = l := by
  induction l with
  | nil => simp [setCpu]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setCpu, *]
theorem setCpu_cpuId_yk_hh (cid0 : Nat) (f0 : BcastCpu → BcastCpu) (l : List BcastCpu) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hn : (l.map (·.cpuId)).Nodup) (x : BcastCpu) (h : x ∈ setCpu cid0 f0 l) : (x ∈ l ∧ x.cpuId ≠ cid0) ∨ ∃ y ∈ l, y.cpuId = cid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setCpu] at h
  | cons a0 t ih => have hz := setCpu_yz_hh cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setCpu] at h; grind
theorem setCpu_getCpu_fs (cid0 : Nat) (f0 : BcastCpu → BcastCpu) (l : List BcastCpu) (hf : ∀ y, (f0 y).cpuId = y.cpuId) : getCpu cid0 (setCpu cid0 f0 l) = (getCpu cid0 l).map f0 := by
  induction l with
  | nil => simp [setCpu, getCpu]
  | cons a0 t ih => by_cases c : a0.cpuId = cid0 <;> simp [setCpu, getCpu, c, hf, ih]
theorem setCpu_getCpu_fo (cid0 : Nat) (f0 : BcastCpu → BcastCpu) (l : List BcastCpu) (j : Nat) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hj : j ≠ cid0) : getCpu j (setCpu cid0 f0 l) = getCpu j l := by
  induction l with
  | nil => simp [setCpu, getCpu]
  | cons a0 t ih => by_cases c : a0.cpuId = cid0 <;> by_cases c2 : a0.cpuId = j <;> first | (simp [setCpu, getCpu, c, c2, hf, ih]; done) | (simp [setCpu, getCpu, c, c2, hf, ih] <;> simp_all; done) | grind [setCpu, getCpu]
theorem setCpu_NoDupNat_yi_hh (cid0 : Nat) (f0 : BcastCpu → BcastCpu) (l : List BcastCpu) (y : BcastCpu) (hn : NoDupNat (l.map (·.cpuId))) (h : y ∈ l) : (y ∈ setCpu cid0 f0 l ∧ y.cpuId ≠ cid0) ∨ (f0 y ∈ setCpu cid0 f0 l ∧ y.cpuId = cid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setCpu_yz_hh cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cpuId = cid0
      · exact Or.inr ⟨by simp [setCpu, c], c⟩
      · exact Or.inl ⟨by simp [setCpu, c], c⟩
    · by_cases c : a0.cpuId = cid0
      · have e : y.cpuId ≠ cid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setCpu, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setCpu, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setCpu, c, q.1], q.2⟩
grind_pattern setCpu_NoDupNat_yi_hh => setCpu cid0 f0 l, y ∈ l
theorem setCpu_NoDupNat_ye_hh (cid0 : Nat) (f0 : BcastCpu → BcastCpu) (l : List BcastCpu) (e x : BcastCpu) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hn : NoDupNat (l.map (·.cpuId))) (hm : e ∈ l) (hk : e.cpuId = cid0) (h : x ∈ setCpu cid0 f0 l) : (x ∈ l ∧ x.cpuId ≠ cid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setCpu_cpuId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_BcastCpu_cpuId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setCpu_NoDupNat_ye_hh => x ∈ setCpu cid0 f0 l, e ∈ l
theorem setCpu_NoDupNat_yk (cid0 : Nat) (f0 : BcastCpu → BcastCpu) (l : List BcastCpu) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hn : NoDupNat (l.map (·.cpuId))) (x : BcastCpu) (h : x ∈ setCpu cid0 f0 l) : (x ∈ l ∧ x.cpuId ≠ cid0) ∨ ∃ y ∈ l, y.cpuId = cid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setCpu_cpuId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getCpu_pk_hh (cid0 : Nat) (l : List BcastCpu) (e : BcastCpu) (h : getCpu cid0 l = some e) : e ∈ l ∧ (e.cpuId == cid0) := by
  induction l generalizing e with
  | nil => simp [getCpu] at h
  | cons a0 t ih => first | grind [getCpu] | (simp only [getCpu] at h; (repeat' split at h) <;> grind)
grind_pattern getCpu_pk_hh => getCpu cid0 l, some e
theorem getCpu_pk (cid0 : Nat) (l : List BcastCpu) (e : BcastCpu) (h : getCpu cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getCpu] at h
  | cons a0 t ih => first | grind [getCpu] | (simp only [getCpu] at h; (repeat' split at h) <;> grind)
theorem setCpu_mp_hh (cid0 : Nat) (f0 : BcastCpu → BcastCpu) (l : List BcastCpu) : setCpu cid0 f0 l = l.map (fun y => (if y.cpuId == cid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setCpu, List.map_cons, ih]
theorem setCpu_mp_e_hh (cid0 : Nat) (f0 : BcastCpu → BcastCpu) (l : List BcastCpu) (x : BcastCpu) (h : x ∈ setCpu cid0 f0 l) : ∃ y ∈ l, x = (if y.cpuId == cid0 then f0 y else y) := by
  rw [setCpu_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setCpu_mp_e_hh => x ∈ setCpu cid0 f0 l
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
def cn (g : BcastCpu → Nat) : List BcastCpu → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : BcastCpu → Nat) (l : List BcastCpu) (x : BcastCpu) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : BcastCpu → BcastCpu) (l : List BcastCpu) (h : i ∉ l.map (·.cpuId)) : setCpu i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setCpu]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : BcastCpu → BcastCpu) (l : List BcastCpu) (p : BcastCpu) (h : getCpu i l = some p) (n : NoDupNat (l.map (·.cpuId))) (hk : (f p).cpuId = p.cpuId) : (p ∈ l ∧ p.cpuId = i) ∧ (setCpu i f l).map (·.cpuId) = l.map (·.cpuId) ∧ (∀ x ∈ setCpu i f l, x = f p ∨ (x ∈ l ∧ x.cpuId ≠ i)) ∧ (∀ g : BcastCpu → Nat, cn g (setCpu i f l) + g p = cn g l + g (f p)) ∧ getCpu i (setCpu i f l) = some (f p) ∧ f p ∈ setCpu i f l ∧ ∀ y ∈ l, y.cpuId ≠ i → y ∈ setCpu i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getCpu] at h; simp only [setCpu]; split at h
    · rename_i z; cases h; have z' : p.cpuId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getCpu]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.cpuId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getCpu]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List BcastCpu) (h : getCpu i l = none) : ∀ r ∈ l, r.cpuId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getCpu] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List BcastCpu) (h : getCpu i l = none) : i ∉ l.map (·.cpuId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List BcastCpu) (h : NoDupNat (l.map (·.cpuId))) (d : BcastCpu) (m : d ∈ l) : getCpu d.cpuId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getCpu]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem un (l : List BcastCpu) (h : NoDupNat (l.map (·.cpuId))) (a b : BcastCpu) (ha : a ∈ l) (hb : b ∈ l) (e : a.cpuId = b.cpuId) : a = b := by
  have p := mf l h a ha; rw [e, mf l h b hb] at p; cases p; rfl
def F (cs : List BcastCpu) (acc cid : Nat) : Nat := match getCpu cid cs with
    | some c => Nat.min acc c.nextEvent
    | none => acc
theorem mE (l : List Nat) (cs : List BcastCpu) : minExpiry l cs = l.foldl (F cs) ktimeMax := rfl
theorem mx (cs : List BcastCpu) (l : List Nat) (a : Nat) : l.foldl (F cs) a ≤ a ∧ (∀ i ∈ l, ∀ c, getCpu i cs = some c → l.foldl (F cs) a ≤ c.nextEvent) ∧ (l.foldl (F cs) a = a ∨ ∃ i ∈ l, ∃ c, getCpu i cs = some c ∧ c.nextEvent = l.foldl (F cs) a) := by
  induction l generalizing a with
  | nil => exact ⟨Nat.le_refl _, fun i m => (by cases m), Or.inl rfl⟩
  | cons x t ih =>
    obtain ⟨p1, p2, p3⟩ := ih (F cs a x); simp only [List.foldl_cons]
    have k : F cs a x ≤ a ∧ (∀ c, getCpu x cs = some c → F cs a x ≤ c.nextEvent) ∧ (F cs a x = a ∨ ∃ c, getCpu x cs = some c ∧ c.nextEvent = F cs a x) := by
      unfold F; cases e : getCpu x cs with
      | none => exact ⟨Nat.le_refl _, fun c k => (by cases k), Or.inl rfl⟩
      | some c => refine ⟨Nat.min_le_left _ _, fun d k => by cases k; exact Nat.min_le_right _ _, ?_⟩
                  rcases Nat.le_total a c.nextEvent with z | z
                  · exact Or.inl (Nat.min_eq_left z)
                  · exact Or.inr ⟨c, rfl, (Nat.min_eq_right z).symm⟩
    refine ⟨Nat.le_trans p1 k.1, fun i m c e => ?_, ?_⟩
    · rcases List.mem_cons.1 m with m | m
      · rw [m] at e; exact Nat.le_trans p1 (k.2.1 c e)
      · exact p2 i m c e
    · rcases p3 with q | ⟨i, m, q⟩
      · rcases k.2.2 with r | ⟨c, r1, r2⟩
        · exact Or.inl (q.trans r)
        · exact Or.inr ⟨x, by simp, c, r1, r2.trans q.symm⟩
      · exact Or.inr ⟨i, List.mem_cons_of_mem _ m, q⟩
theorem lt (cs : List BcastCpu) (l : List Nat) (b : Nat) (h : b < ktimeMax) (g : ∀ i ∈ l, ∀ c, getCpu i cs = some c → b < c.nextEvent) : b < minExpiry l cs := by
  rw [mE]; rcases (mx cs l ktimeMax).2.2 with q | ⟨i, m, c, e, q⟩
  · rw [q]; exact h
  · rw [← q]; exact g i m c e
theorem mc (cs ds : List BcastCpu) (l : List Nat) (h : ∀ i ∈ l, getCpu i cs = getCpu i ds) (a : Nat) : l.foldl (F cs) a = l.foldl (F ds) a := by
  induction l generalizing a with
  | nil => rfl
  | cons x t ih => simp only [List.foldl_cons]; rw [show F cs a x = F ds a x by unfold F; rw [h x (by simp)]]; exact ih (fun i m => h i (List.mem_cons_of_mem _ m)) _
theorem fin (cs : List BcastCpu) (o p : List Nat) (a w r : Nat) (h1 : NoDupNat (cs.map (·.cpuId))) (h2 : NoDupNat o) (h3 : NoDupNat p) (h4 : ∀ i ∈ o, i ∉ p) (h5 : ∀ i ∈ o, ∃ c ∈ cs, c.cpuId = i ∧ c.online = true ∧ c.inDeepIdle = true ∧ c.nextEvent < ktimeMax) (h6 : ∀ i ∈ p, ∃ c ∈ cs, c.cpuId = i ∧ c.online = true ∧ c.inDeepIdle = true) (h7 : ∀ c ∈ cs, c.online = false → c.inDeepIdle = false ∧ c.cpuId ∉ o ∧ c.cpuId ∉ p) : ValidTickBcast ⟨cs, o, p, a, minExpiry o cs, w, r⟩ := by
  obtain ⟨m1, m2, m3⟩ := mx cs o ktimeMax; rw [← mE] at m1 m2 m3
  refine ⟨h1, h2, h3, h4, h5, h6, h7, rfl, fun e => by (try dsimp only at e ⊢); rw [e]; rfl, fun i m c k e => m2 i m c (by rw [← e]; exact mf _ h1 c k), fun n => ?_⟩
  rcases m3 with q | ⟨i, m, c, e, q⟩
  · obtain ⟨i, t, e⟩ := List.exists_cons_of_ne_nil n; have m : i ∈ o := by (try dsimp only at e); rw [e]; simp
    obtain ⟨c, c1, c2, -, -, c5⟩ := h5 i m; have := m2 i m c (by rw [← c2]; exact mf _ h1 c c1); omega
  · have k := (ku i id _ c e h1 rfl).1; exact ⟨i, m, c, k.1, k.2, q⟩
theorem rl (x : Nat) (l : List Nat) : (removeCid x l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeCid]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem rx (x : Nat) (l : List Nat) (h : NoDupNat l) : x ∉ removeCid x l := by
  induction l with
  | nil => intro m; cases m
  | cons a t ih => simp only [removeCid]; split
                   · rename_i z; have z : a = x := by simpa using z
                     rw [← z]; exact h.1
                   · rename_i z; intro m; rcases List.mem_cons.1 m with m | m
                     · exact z (by simp [m])
                     · exact ih h.2 m
theorem mm (x : Nat) (l : List Nat) : memCid x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memCid]
  | cons a t ih => simp only [memCid, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]; exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
theorem ga (i : Nat) (l r : List BcastCpu) (c : BcastCpu) (h : getCpu i l = some c) : getCpu i (l ++ r) = some c := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [getCpu] at h; simp only [List.cons_append, getCpu]; split at h
                   · rename_i z; rw [if_pos z]; exact h
                   · rename_i z; rw [if_neg z]; exact ih h
theorem rmv (s : TickBcastState) (h : ValidTickBcast s) (i : Nat) (c : BcastCpu) (e : getCpu i s.cpus = some c) (f : BcastCpu → BcastCpu) (hk : (f c).cpuId = c.cpuId) (hd : (f c).inDeepIdle = false) (a w r : Nat) : ValidTickBcast ⟨setCpu i f s.cpus, removeCid i s.oneshotMask, removeCid i s.pendingMask, a, minExpiry (removeCid i s.oneshotMask) (setCpu i f s.cpus), w, r⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ c e h1 hk
  have r1 := rx i _ h2; have r2 := rx i _ h3; have o1 := (rl i s.oneshotMask).subset; have o2 := (rl i s.pendingMask).subset
  refine fin _ _ _ _ _ _ (by rw [a2]; exact h1) (ns _ _ h2 (rl _ _)) (ns _ _ h3 (rl _ _)) (fun x m k => h4 x (o1 m) (o2 k)) (fun x m => ?_) (fun x m => ?_) fun x m k => ?_
  · obtain ⟨d, d1, d2, d3⟩ := h5 x (o1 m); exact ⟨d, a7 d d1 (by rw [d2]; intro q; rw [q] at m; exact r1 m), d2, d3⟩
  · obtain ⟨d, d1, d2, d3⟩ := h6 x (o2 m); exact ⟨d, a7 d d1 (by rw [d2]; intro q; rw [q] at m; exact r2 m), d2, d3⟩
  · rcases a3 x m with q | q
    · rw [q, hk, a0]; exact ⟨hd, r1, r2⟩
    · have w := h7 x q.1 k; exact ⟨w.1, fun m => w.2.1 (o1 m), fun m => w.2.2 (o2 m)⟩
theorem step_ok (s : TickBcastState) (o : TickBcastOp) (h : ValidTickBcast s) : ValidTickBcast (stepTickBcast s o) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := id h
  have M : ∀ i ∈ s.oneshotMask, ∃ c, getCpu i s.cpus = some c ∧ c ∈ s.cpus ∧ c.cpuId = i ∧ c.online = true ∧ c.inDeepIdle = true ∧ c.nextEvent < ktimeMax := fun i m => by
    obtain ⟨c, c1, c2, c3⟩ := h5 i m; exact ⟨c, by rw [← c2]; exact mf _ h1 c c1, c1, c2, c3⟩
  cases o with
  | addCpu i =>
    simp only [stepTickBcast]; split
    · exact h
    · rename_i z; have g := gk _ _ (oi _ (Bool.eq_false_iff.2 z))
      have q : s.bcNextEvent = minExpiry s.oneshotMask (s.cpus ++ [⟨i, true, false, ktimeMax⟩]) := by
        rw [h8, mE, mE]; exact mc _ _ _ (fun j m => by obtain ⟨c, c1, -⟩ := M j m; rw [c1, ga _ _ _ _ c1]) _
      show ValidTickBcast ⟨s.cpus ++ [⟨i, true, false, ktimeMax⟩], s.oneshotMask, s.pendingMask, s.now, s.bcNextEvent, s.wakeupCount, s.rejectCount⟩; rw [q]
      refine fin _ _ _ _ _ _ (by rw [List.map_append]; exact na _ _ h1 g) h2 h3 h4 (fun x m => ?_) (fun x m => ?_) fun x m k => ?_
      · obtain ⟨d, d1, d2⟩ := h5 x m; exact ⟨d, List.mem_append_left _ d1, d2⟩
      · obtain ⟨d, d1, d2⟩ := h6 x m; exact ⟨d, List.mem_append_left _ d1, d2⟩
      · rcases List.mem_append.1 m with m | m
        · exact h7 x m k
        · rw [List.mem_singleton.1 m] at k; cases k
  | enterBroadcast i x =>
    simp only [stepTickBcast]; split
    · exact h
    · rename_i c e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, mm, decide_eq_true_eq] at z; obtain ⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩ := z
        obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun c => { c with inDeepIdle := true, nextEvent := x }) _ c e h1 rfl
        refine fin _ _ _ _ _ _ (by rw [a2]; exact h1) (na _ _ h2 z2) h3 (fun y m k => ?_) (fun y m => ?_) (fun y m => ?_) fun y m k => ?_
        · rcases List.mem_append.1 m with m | m
          · exact h4 y m k
          · rw [List.mem_singleton.1 m] at k; exact z3 k
        · rcases List.mem_append.1 m with m | m
          · obtain ⟨d, d1, d2, d3⟩ := h5 y m; exact ⟨d, a7 d d1 (by rw [d2]; intro q; rw [q] at m; exact z2 m), d2, d3⟩
          · rw [List.mem_singleton.1 m]; exact ⟨_, a6, a0, z1, rfl, Nat.lt_of_not_le z5⟩
        · obtain ⟨d, d1, d2, d3⟩ := h6 y m; exact ⟨d, a7 d d1 (by rw [d2]; intro q; rw [q] at m; exact z3 m), d2, d3⟩
        · rcases a3 y m with q | q
          · rw [q] at k; have k : c.online = false := k; rw [z1] at k; cases k
          · have w := h7 y q.1 k; exact ⟨w.1, fun m => (List.mem_append.1 m).elim w.2.1 fun m => q.2 (List.mem_singleton.1 m), w.2.2⟩
  | exitBroadcast i =>
    simp only [stepTickBcast]; split
    · exact h
    · rename_i c e; split
      · exact h
      · exact rmv s h i c e (fun x => { x with inDeepIdle := false, nextEvent := ktimeMax }) rfl rfl _ _ _
  | offlineCpu i =>
    simp only [stepTickBcast]; split
    · exact h
    · rename_i c e; split
      · exact h
      · exact rmv s h i c e (fun x => { x with online := false, inDeepIdle := false, nextEvent := ktimeMax }) rfl rfl _ _ _
  | handleBroadcast t =>
    simp only [stepTickBcast]; split
    · exact h
    · refine fin _ _ _ _ _ _ h1 (ns _ _ h2 List.filter_sublist) ?_ (fun x m k => ?_) (fun x m => h5 x (List.mem_filter.1 m).1) (fun x m => ?_) fun x m k => ?_
      · exact (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h3, (nd _).1 (ns _ _ h2 List.filter_sublist), fun a m b n q => h4 b (List.mem_filter.1 n).1 (by rw [← q]; exact m)⟩)
      · obtain ⟨m1, m2⟩ := List.mem_filter.1 m; rcases List.mem_append.1 k with k | k
        · exact h4 x m1 k
        · have k2 := (List.mem_filter.1 k).2; obtain ⟨c, c1, -⟩ := M x m1; simp only [c1, decide_eq_true_eq] at m2 k2; omega
      · rcases List.mem_append.1 m with m | m
        · exact h6 x m
        · obtain ⟨c, c1, c2, c3, c4, -⟩ := h5 x (List.mem_filter.1 m).1; exact ⟨c, c1, c2, c3, c4⟩
      · have w := h7 x m k; exact ⟨w.1, fun m => w.2.1 (List.mem_filter.1 m).1, fun m => (List.mem_append.1 m).elim w.2.2 fun m => w.2.1 (List.mem_filter.1 m).1⟩
theorem cA (s : TickBcastState) (h : ValidTickBcast s) (n : s.oneshotMask ≠ []) (l : s.now ≤ s.bcNextEvent) : (∀ i ∈ s.oneshotMask, ∀ c ∈ s.cpus, c.cpuId = i → (c.nextEvent = s.bcNextEvent → i ∉ (stepTickBcast s (.handleBroadcast s.bcNextEvent)).oneshotMask ∧ i ∈ (stepTickBcast s (.handleBroadcast s.bcNextEvent)).pendingMask) ∧ (s.bcNextEvent < c.nextEvent → i ∈ (stepTickBcast s (.handleBroadcast s.bcNextEvent)).oneshotMask)) ∧ s.bcNextEvent < (stepTickBcast s (.handleBroadcast s.bcNextEvent)).bcNextEvent := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only [stepTickBcast]; rw [if_neg (Nat.not_lt.2 l)]; refine ⟨fun i m c k e => ?_, ?_⟩
  · have g : getCpu i s.cpus = some c := by rw [← e]; exact mf _ h1 c k
    refine ⟨fun q => ⟨fun r => ?_, List.mem_append_right _ (List.mem_filter.2 ⟨m, ?_⟩)⟩, fun q => List.mem_filter.2 ⟨m, ?_⟩⟩
    · have r := (List.mem_filter.1 r).2; simp only [g, decide_eq_true_eq] at r; omega
    · simp only [g, decide_eq_true_eq]; omega
    · simp only [g, decide_eq_true_eq]; exact q
  · obtain ⟨i, m, -⟩ := h11 n; obtain ⟨c, c1, c2, -, -, c5⟩ := h5 i m
    refine lt _ _ _ (Nat.lt_of_le_of_lt (h10 i m c c1 c2) c5) fun j k d e => ?_
    have r := (List.mem_filter.1 k).2; simp only [e, decide_eq_true_eq] at r; exact r
theorem cB (s : TickBcastState) (t : Nat) (h : ValidTickBcast s) (l : s.now ≤ t) (g : t < s.bcNextEvent) : (stepTickBcast s (.handleBroadcast t)).oneshotMask = s.oneshotMask ∧ (stepTickBcast s (.handleBroadcast t)).pendingMask = s.pendingMask ∧ (stepTickBcast s (.handleBroadcast t)).wakeupCount = s.wakeupCount := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have M : ∀ i ∈ s.oneshotMask, ∃ c, getCpu i s.cpus = some c ∧ t < c.nextEvent := fun i m => by
    obtain ⟨c, c1, c2, c3⟩ := h5 i m; exact ⟨c, by rw [← c2]; exact mf _ h1 c c1, Nat.lt_of_lt_of_le g (h10 i m c c1 c2)⟩
  have e : s.oneshotMask.filter (fun cid => match getCpu cid s.cpus with | some c => decide (c.nextEvent ≤ t) | none => false) = [] := List.filter_eq_nil_iff.2 fun i m => by
    obtain ⟨c, c1, c2⟩ := M i m; simp only [c1, decide_eq_true_eq]; omega
  simp only [stepTickBcast]; rw [if_neg (Nat.not_lt.2 l)]; refine ⟨List.filter_eq_self.2 fun i m => ?_, (congrArg (fun l => s.pendingMask ++ l) e).trans (List.append_nil _), congrArg (fun l => s.wakeupCount + List.length l) e⟩
  obtain ⟨c, c1, c2⟩ := M i m; simp only [c1, decide_eq_true_eq]; exact c2
theorem cC (s : TickBcastState) (i : Nat) (h : ValidTickBcast s) : i ∉ (stepTickBcast s (.offlineCpu i)).oneshotMask ∧ i ∉ (stepTickBcast s (.offlineCpu i)).pendingMask ∧ (stepTickBcast s (.offlineCpu i)).bcNextEvent = minExpiry (stepTickBcast s (.offlineCpu i)).oneshotMask (stepTickBcast s (.offlineCpu i)).cpus := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := id h; simp only [stepTickBcast]; split
  · rename_i e; have g := gn _ _ e; exact ⟨fun m => by obtain ⟨c, c1, c2, -⟩ := h5 i m; exact g c c1 c2, fun m => by obtain ⟨c, c1, c2, -⟩ := h6 i m; exact g c c1 c2, h8⟩
  · rename_i c e; split
    · rename_i z; obtain ⟨m, k⟩ := (ku i id _ c e h1 rfl).1; have w := h7 c m (by simpa using z); rw [k] at w; exact ⟨w.2.1, w.2.2, h8⟩
    · exact ⟨rx _ _ h2, rx _ _ h3, rfl⟩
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
--nohint mf
--nohint un
--nohint F
--nohint mE
--nohint mx
--nohint lt
--nohint mc
--nohint fin
--nohint rl
--nohint rx
--nohint mm
--nohint ga
--nohint rmv
--nohint cA
--nohint cB
--nohint cC



theorem run_ok (ops : List TickBcastOp) : ∀ s, ValidTickBcast s → ValidTickBcast (runTickBcast s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTickBcast (initTickBcast ) := by
  first | (simp [ValidTickBcast, initTickBcast, ktimeMax, NoDupNat, getCpu, setCpu, memCid, removeCid, minExpiry, rejBcast, getCpu_mem, getCpu_none, getCpu_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setCpu_len_le, setCpu_len_eq, NoDupNat_app, NoDupNat_cat, memCid_iff, getCpu_gs, getCpu_gn, memCid_gx, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memCid_app_or, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpu_id, setCpu_yw, setCpu_getCpu_fs, setCpu_getCpu_fo, setCpu_NoDupNat_yk, getCpu_pk]; done) | grind [ValidTickBcast, initTickBcast, ktimeMax, NoDupNat, getCpu, setCpu, memCid, removeCid, minExpiry, rejBcast, getCpu_mem, getCpu_none, getCpu_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setCpu_len_le, setCpu_len_eq, NoDupNat_app, NoDupNat_cat, memCid_iff, getCpu_gs, getCpu_gn, memCid_gx, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memCid_app_or, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpu_id, setCpu_yw, setCpu_getCpu_fs, setCpu_getCpu_fo, setCpu_NoDupNat_yk, getCpu_pk] | (simp [ValidTickBcast, initTickBcast, ktimeMax, NoDupNat, getCpu, setCpu, memCid, removeCid, minExpiry, rejBcast, getCpu_mem, getCpu_none, getCpu_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setCpu_len_le, setCpu_len_eq, NoDupNat_app, NoDupNat_cat, memCid_iff, getCpu_gs, getCpu_gn, memCid_gx, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memCid_app_or, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpu_id, setCpu_yw, setCpu_getCpu_fs, setCpu_getCpu_fo, setCpu_NoDupNat_yk, getCpu_pk]; omega)
theorem reach_ok  (ops : List TickBcastOp) : ValidTickBcast (runTickBcast (initTickBcast ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTickBcast (initTickBcast ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTickBcast, initTickBcast, ktimeMax, NoDupNat, getCpu, setCpu, memCid, removeCid, minExpiry, rejBcast, getCpu_mem, getCpu_none, getCpu_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setCpu_len_le, setCpu_len_eq, NoDupNat_app, NoDupNat_cat, memCid_iff, getCpu_gs, getCpu_gn, memCid_gx, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memCid_app_or, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpu_id, setCpu_yw, setCpu_getCpu_fs, setCpu_getCpu_fo, setCpu_NoDupNat_yk, getCpu_pk]; done) | grind [ValidTickBcast, initTickBcast, ktimeMax, NoDupNat, getCpu, setCpu, memCid, removeCid, minExpiry, rejBcast, getCpu_mem, getCpu_none, getCpu_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setCpu_len_le, setCpu_len_eq, NoDupNat_app, NoDupNat_cat, memCid_iff, getCpu_gs, getCpu_gn, memCid_gx, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memCid_app_or, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpu_id, setCpu_yw, setCpu_getCpu_fs, setCpu_getCpu_fo, setCpu_NoDupNat_yk, getCpu_pk] | (simp [ValidTickBcast, initTickBcast, ktimeMax, NoDupNat, getCpu, setCpu, memCid, removeCid, minExpiry, rejBcast, getCpu_mem, getCpu_none, getCpu_isNone, removeCid_mem, removeCid_len, removeCid_len0, removeCid_memne, NoDupNat_removeCid, removeCid_not, NoDupNat_append, setCpu_len_le, setCpu_len_eq, NoDupNat_app, NoDupNat_cat, memCid_iff, getCpu_gs, getCpu_gn, memCid_gx, removeCid_gm, removeCid_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memCid_app_or, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpu_id, setCpu_yw, setCpu_getCpu_fs, setCpu_getCpu_fo, setCpu_NoDupNat_yk, getCpu_pk]; omega))
  · first | (rename_i h n l i m c k e q; exact (((cA _ h n l).1 _ m _ k e).1 q).1) | (rename_i h n l i m c k e q qq; exact (((cA _ h n l).1 _ m _ k e).1 q).1 qq)
  · first | (rename_i h n l i m c k e q; exact (((cA _ h n l).1 _ m _ k e).1 q).2) | (rename_i h n l i m c k e q qq; exact (((cA _ h n l).1 _ m _ k e).1 q).2 qq)
  · first | (rename_i h n l i m c k e q; exact ((cA _ h n l).1 _ m _ k e).2 q) | (rename_i h n l i m c k e q qq; exact ((cA _ h n l).1 _ m _ k e).2 q qq)
  · first | (rename_i h n l; exact (cA _ h n l).2) | (rename_i h n l qq; exact (cA _ h n l).2 qq)
  · first | (rename_i h a b; exact (cB _ _ h a b).1) | (rename_i h a b qq; exact (cB _ _ h a b).1 qq)
  · first | (rename_i h a b; exact (cB _ _ h a b).2.1) | (rename_i h a b qq; exact (cB _ _ h a b).2.1 qq)
  · first | (rename_i h a b; exact (cB _ _ h a b).2.2) | (rename_i h a b qq; exact (cB _ _ h a b).2.2 qq)
  · first | (rename_i h; exact (cC _ _ h).1) | (rename_i h qq; exact (cC _ _ h).1 qq)
  · first | (rename_i h; exact (cC _ _ h).2.1) | (rename_i h qq; exact (cC _ _ h).2.1 qq)
  · first | (rename_i h; exact (cC _ _ h).2.2) | (rename_i h qq; exact (cC _ _ h).2.2 qq)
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
  · decide +kernel
