/-
  AutoPrize (autoprize.org), problem linux-cgroupv2-no-internal-procs-subtree
  Accepted 2026-12-31, proof id 61206, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCg_mem (k : Nat) (l : List CgroupNode) (e : CgroupNode) (h : getCg k l = some e) : e ∈ l ∧ e.cgId = k := by
  induction l <;> first | grind [getCg] | grind (splits := 20) [getCg, Option.isSome]
theorem getCg_none (k : Nat) (l : List CgroupNode) (h : getCg k l = none) : ∀ e ∈ l, e.cgId ≠ k := by
  induction l <;> first | grind [getCg] | grind (splits := 20) [getCg, Option.isSome]
theorem getCg_isNone (k : Nat) (l : List CgroupNode) (h : (getCg k l).isSome = false) : getCg k l = none := by
  induction l <;> first | grind [getCg, Option.isSome] | grind (splits := 20) [getCg, Option.isSome, Option.isSome]
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNat_removeNat (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setCg_len_le (cgId : Nat) (f : CgroupNode → CgroupNode) (l : List CgroupNode) : (setCg cgId f l).length ≤ l.length := by
  induction l <;> first | grind [setCg] | grind (splits := 20) [setCg, Option.isSome]
theorem setCg_len_eq (cgId : Nat) (f : CgroupNode → CgroupNode) (l : List CgroupNode) : (setCg cgId f l).length = l.length := by
  induction l <;> first | grind [setCg] | grind (splits := 20) [setCg, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getCg_gs (cgId : Nat) (l : List CgroupNode) (x : CgroupNode) (h : getCg cgId l = some x) : x ∈ l ∧ (x.cgId == cgId) := by
  induction l <;> first | grind [getCg] | grind (splits := 20) [getCg, Option.isSome]
theorem getCg_gn (cgId : Nat) (l : List CgroupNode) (h : getCg cgId l = none) : ∀ x ∈ l, ¬(x.cgId == cgId) := by
  induction l <;> first | grind [getCg] | grind (splits := 20) [getCg, Option.isSome]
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
theorem NoDupNat_cgId_ap_id (a : CgroupNode) (l : List CgroupNode) (h : NoDupNat (l.map (·.cgId))) (h2 : ∀ x ∈ l, x.cgId ≠ a.cgId) : NoDupNat ((l ++ [a]).map (·.cgId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setCg_cgId_s_hh (cgId : Nat) (f : CgroupNode → CgroupNode) (l : List CgroupNode) (hf_f : ∀ x, (f x).cgId = x.cgId) : ((setCg cgId f l).map (·.cgId)).Sublist (l.map (·.cgId)) := by
  induction l with
  | nil => simp [setCg]
  | cons a0 t ih =>
    simp only [setCg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cgId_setCg_id (cgId : Nat) (f : CgroupNode → CgroupNode) (l : List CgroupNode) (hf_f : ∀ x, (f x).cgId = x.cgId) (h : NoDupNat (l.map (·.cgId))) : NoDupNat ((setCg cgId f l).map (·.cgId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setCg_cgId_s_hh cgId f l hf_f)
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
theorem NoDupNat_CgroupNode_cgId_uq_hh (l : List CgroupNode) (hn : NoDupNat (l.map (·.cgId))) (x y : CgroupNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.cgId = y.cgId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CgroupNode_cgId_ax_hh (l : List CgroupNode) (a : CgroupNode) (hn : NoDupNat (l.map (·.cgId))) (h : ∀ y ∈ l, y.cgId ≠ a.cgId) : NoDupNat ((l ++ [a]).map (·.cgId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setCg_yw (cgId0 : Nat) (f0 : CgroupNode → CgroupNode) (l : List CgroupNode) (x : CgroupNode) (h : x ∈ setCg cgId0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.cgId = cgId0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setCg] at h
  | cons a0 t ih => simp only [setCg] at h; grind
theorem setCg_yz_hh (cgId0 : Nat) (f0 : CgroupNode → CgroupNode) (l : List CgroupNode) (h : ∀ y ∈ l, y.cgId ≠ cgId0) : setCg cgId0 f0 l = l := by
  induction l with
  | nil => simp [setCg]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setCg, *]
theorem setCg_cgId_yk_hh (cgId0 : Nat) (f0 : CgroupNode → CgroupNode) (l : List CgroupNode) (hf : ∀ y, (f0 y).cgId = y.cgId) (hn : (l.map (·.cgId)).Nodup) (x : CgroupNode) (h : x ∈ setCg cgId0 f0 l) : (x ∈ l ∧ x.cgId ≠ cgId0) ∨ ∃ y ∈ l, y.cgId = cgId0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setCg] at h
  | cons a0 t ih => have hz := setCg_yz_hh cgId0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setCg] at h; grind
theorem setCg_getCg_fs (cgId0 : Nat) (f0 : CgroupNode → CgroupNode) (l : List CgroupNode) (hf : ∀ y, (f0 y).cgId = y.cgId) : getCg cgId0 (setCg cgId0 f0 l) = (getCg cgId0 l).map f0 := by
  induction l with
  | nil => simp [setCg, getCg]
  | cons a0 t ih => by_cases c : a0.cgId = cgId0 <;> simp [setCg, getCg, c, hf, ih]
theorem setCg_getCg_fo (cgId0 : Nat) (f0 : CgroupNode → CgroupNode) (l : List CgroupNode) (j : Nat) (hf : ∀ y, (f0 y).cgId = y.cgId) (hj : j ≠ cgId0) : getCg j (setCg cgId0 f0 l) = getCg j l := by
  induction l with
  | nil => simp [setCg, getCg]
  | cons a0 t ih => by_cases c : a0.cgId = cgId0 <;> by_cases c2 : a0.cgId = j <;> first | (simp [setCg, getCg, c, c2, hf, ih]; done) | (simp [setCg, getCg, c, c2, hf, ih] <;> simp_all; done) | grind [setCg, getCg]
theorem setCg_NoDupNat_yi_hh (cgId0 : Nat) (f0 : CgroupNode → CgroupNode) (l : List CgroupNode) (y : CgroupNode) (hn : NoDupNat (l.map (·.cgId))) (h : y ∈ l) : (y ∈ setCg cgId0 f0 l ∧ y.cgId ≠ cgId0) ∨ (f0 y ∈ setCg cgId0 f0 l ∧ y.cgId = cgId0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setCg_yz_hh cgId0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cgId = cgId0
      · exact Or.inr ⟨by simp [setCg, c], c⟩
      · exact Or.inl ⟨by simp [setCg, c], c⟩
    · by_cases c : a0.cgId = cgId0
      · have e : y.cgId ≠ cgId0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setCg, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setCg, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setCg, c, q.1], q.2⟩
grind_pattern setCg_NoDupNat_yi_hh => setCg cgId0 f0 l, y ∈ l
theorem setCg_NoDupNat_ye_hh (cgId0 : Nat) (f0 : CgroupNode → CgroupNode) (l : List CgroupNode) (e x : CgroupNode) (hf : ∀ y, (f0 y).cgId = y.cgId) (hn : NoDupNat (l.map (·.cgId))) (hm : e ∈ l) (hk : e.cgId = cgId0) (h : x ∈ setCg cgId0 f0 l) : (x ∈ l ∧ x.cgId ≠ cgId0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setCg_cgId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CgroupNode_cgId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setCg_NoDupNat_ye_hh => x ∈ setCg cgId0 f0 l, e ∈ l
theorem setCg_NoDupNat_yk (cgId0 : Nat) (f0 : CgroupNode → CgroupNode) (l : List CgroupNode) (hf : ∀ y, (f0 y).cgId = y.cgId) (hn : NoDupNat (l.map (·.cgId))) (x : CgroupNode) (h : x ∈ setCg cgId0 f0 l) : (x ∈ l ∧ x.cgId ≠ cgId0) ∨ ∃ y ∈ l, y.cgId = cgId0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setCg_cgId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getCg_pk_hh (cgId0 : Nat) (l : List CgroupNode) (e : CgroupNode) (h : getCg cgId0 l = some e) : e ∈ l ∧ (e.cgId == cgId0) := by
  induction l generalizing e with
  | nil => simp [getCg] at h
  | cons a0 t ih => first | grind [getCg] | (simp only [getCg] at h; (repeat' split at h) <;> grind)
grind_pattern getCg_pk_hh => getCg cgId0 l, some e
theorem getCg_pk (cgId0 : Nat) (l : List CgroupNode) (e : CgroupNode) (h : getCg cgId0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getCg] at h
  | cons a0 t ih => first | grind [getCg] | (simp only [getCg] at h; (repeat' split at h) <;> grind)
theorem setCg_mp_hh (cgId0 : Nat) (f0 : CgroupNode → CgroupNode) (l : List CgroupNode) : setCg cgId0 f0 l = l.map (fun y => (if y.cgId == cgId0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setCg, List.map_cons, ih]
theorem setCg_mp_e_hh (cgId0 : Nat) (f0 : CgroupNode → CgroupNode) (l : List CgroupNode) (x : CgroupNode) (h : x ∈ setCg cgId0 f0 l) : ∃ y ∈ l, x = (if y.cgId == cgId0 then f0 y else y) := by
  rw [setCg_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setCg_mp_e_hh => x ∈ setCg cgId0 f0 l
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
def cn (g : CgroupNode → Nat) : List CgroupNode → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : CgroupNode → Nat) (l : List CgroupNode) (x : CgroupNode) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : CgroupNode → CgroupNode) (l : List CgroupNode) (h : i ∉ l.map (·.cgId)) : setCg i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setCg]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : CgroupNode → CgroupNode) (l : List CgroupNode) (p : CgroupNode) (h : getCg i l = some p) (n : NoDupNat (l.map (·.cgId))) (hk : (f p).cgId = p.cgId) : (p ∈ l ∧ p.cgId = i) ∧ (setCg i f l).map (·.cgId) = l.map (·.cgId) ∧ (∀ x ∈ setCg i f l, x = f p ∨ (x ∈ l ∧ x.cgId ≠ i)) ∧ (∀ g : CgroupNode → Nat, cn g (setCg i f l) + g p = cn g l + g (f p)) ∧ getCg i (setCg i f l) = some (f p) ∧ f p ∈ setCg i f l ∧ ∀ y ∈ l, y.cgId ≠ i → y ∈ setCg i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getCg] at h; simp only [setCg]; split at h
    · rename_i z; cases h; have z' : p.cgId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getCg]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.cgId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getCg]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List CgroupNode) (h : getCg i l = none) : ∀ r ∈ l, r.cgId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getCg] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List CgroupNode) (h : getCg i l = none) : i ∉ l.map (·.cgId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List CgroupNode) (h : NoDupNat (l.map (·.cgId))) (d : CgroupNode) (m : d ∈ l) : getCg d.cgId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getCg]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem bq (a b : CgroupMode) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem rn (i : Nat) (l : List Nat) : (removeNat i l).Sublist l ∧ ∀ x ∈ l, x ≠ i → x ∈ removeNat i l := by
  induction l with
  | nil => exact ⟨List.Sublist.refl _, fun x m => (by cases m)⟩
  | cons a t ih => simp only [removeNat]; split
                   · rename_i z; have z : a = i := by simpa using z
                     exact ⟨List.sublist_cons_self _ _, fun x m n => (List.mem_cons.1 m).resolve_left fun q => n (q.trans z)⟩
                   · exact ⟨ih.1.cons₂ _, fun x m n => (List.mem_cons.1 m).elim (fun q => by rw [q]; simp) fun q => List.mem_cons_of_mem _ (ih.2 x q n)⟩
theorem un (l : List CgroupNode) (h : NoDupNat (l.map (·.cgId))) (a b : CgroupNode) (ha : a ∈ l) (hb : b ∈ l) (e : a.cgId = b.cgId) : a = b := by
  have p := mf l h a ha; rw [e, mf l h b hb] at p; cases p; rfl
theorem W (s : CgroupState) (h : ValidCgroup s) (c p : CgroupNode) (hc : c ∈ s.nodes) (hp : p ∈ s.nodes) (e : c.parentId = some p.cgId) : (∀ k ∈ c.subtreeCtrl, k ∈ p.subtreeCtrl) ∧ (p.mode = .threaded → c.mode = .threaded) := by
  obtain ⟨q, q1, q2, q3⟩ := (h.2.2 c hc).2.2.2.2.2 _ e; rw [un _ h.1 p q hp q1 q2.symm]; exact q3
theorem up (s : CgroupState) (h : ValidCgroup s) (i : Nat) (c : CgroupNode) (e : getCg i s.nodes = some c) (f : CgroupNode → CgroupNode) (hk : (f c).cgId = c.cgId) (hp : (f c).parentId = c.parentId)
    (A : NoDupNat (f c).subtreeCtrl) (B : NoDupNat (f c).procs) (C : i = 0 → (f c).mode = .domain)
    (D : i ≠ 0 → (f c).mode = .domain → (f c).subtreeCtrl ≠ [] → (f c).procs = [])
    (E : (f c).mode = .threaded → i ≠ 0 ∧ (f c).subtreeCtrl = [])
    (R : i = 0 → ∀ k ∈ (f c).subtreeCtrl, k ∈ s.rootCtrls)
    (U1 : ∀ p ∈ s.nodes, c.parentId = some p.cgId → (∀ k ∈ (f c).subtreeCtrl, k ∈ p.subtreeCtrl) ∧ (p.mode = .threaded → (f c).mode = .threaded))
    (U2 : ∀ x ∈ s.nodes, x.cgId ≠ i → x.parentId = some i → (∀ k ∈ x.subtreeCtrl, k ∈ (f c).subtreeCtrl) ∧ ((f c).mode = .threaded → x.mode = .threaded)) (r : Nat) : ValidCgroup ⟨s.rootCtrls, setCg i f s.nodes, r⟩ := by
  obtain ⟨h1, ⟨r0, r1, r2, r3, r4, r5⟩, h3⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ c e h1 hk
  have hc := h3 c a1
  refine ⟨by (try dsimp only); rw [a2]; exact h1, ?_, fun x m => ?_⟩
  · by_cases z : i = 0
    · exact ⟨f c, a6, by rw [hk, a0, z], by rw [hp]; exact (hc.2.2.1 (a0.trans z)).1, C z, R z⟩
    · exact ⟨r0, a7 r0 r1 (by rw [r2]; exact Ne.symm z), r2, r3, r4, r5⟩
  · rcases a3 x m with q | ⟨q1, q2⟩
    · rw [q]; refine ⟨A, B, fun k => ?_, fun k => D (by rw [← a0, ← hk]; exact k), fun k => ⟨by rw [hk, a0]; exact (E k).1, (E k).2⟩, fun p k => ?_⟩
      · rw [hk, a0] at k; exact ⟨by rw [hp]; exact (hc.2.2.1 (a0.trans k)).1, C k⟩
      · rw [hp] at k; obtain ⟨g, g1, g2, -⟩ := hc.2.2.2.2.2 p k; by_cases z : p = i
        · exact ⟨f c, a6, by rw [hk, a0, z], fun k m => m, fun k => k⟩
        · exact ⟨g, a7 g g1 (by rw [g2]; exact z), g2, U1 g g1 (by rw [g2]; exact k)⟩
    · have w := h3 x q1; refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, fun p k => ?_⟩
      obtain ⟨g, g1, g2, g3⟩ := w.2.2.2.2.2 p k; by_cases z : p = i
      · exact ⟨f c, a6, by rw [hk, a0, z], U2 x q1 q2 (by rw [← z]; exact k)⟩
      · exact ⟨g, a7 g g1 (by rw [g2]; exact z), g2, g3⟩
theorem step_ok (s : CgroupState) (o : CgroupOp) (h : ValidCgroup s) : ValidCgroup (stepCgroup s o) := by
  have ⟨h1, ⟨r0, r1, r2, r3, r4, r5⟩, h3⟩ := h
  have M : ∀ i c, getCg i s.nodes = some c → c ∈ s.nodes ∧ c.cgId = i := fun i c e => (ku i id _ c e h1 rfl).1
  cases o with
  | createCgroup i j =>
    simp only [stepCgroup]; split
    · exact h
    · rename_i z; have g := gk _ _ (oi _ (Bool.eq_false_iff.2 z)); split
      · exact h
      · rename_i p e; have n0 : i ≠ 0 := fun q => g (List.mem_map.2 ⟨r0, r1, r2.trans q.symm⟩)
        refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 g, ⟨r0, List.mem_append_left _ r1, r2, r3, r4, r5⟩, fun x m => ?_⟩
        rcases List.mem_append.1 m with m | m
        · have w := h3 x m; refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, fun p k => ?_⟩
          obtain ⟨g, g1, g2, g3⟩ := w.2.2.2.2.2 p k; exact ⟨g, List.mem_append_left _ g1, g2, g3⟩
        · rw [List.mem_singleton.1 m]; refine ⟨trivial, trivial, fun k => absurd k n0, fun _ _ _ => rfl, fun _ => ⟨n0, rfl⟩, fun q k => ?_⟩
          cases k; exact ⟨p, List.mem_append_left _ (M _ _ e).1, (M _ _ e).2, fun k m => (by cases m), fun k => k⟩
  | enableCtrl i k =>
    simp only [stepCgroup]; split
    · exact h
    · rename_i c e; obtain ⟨m, m0⟩ := M _ _ e; have w := h3 c m; split
      · exact h
      · rename_i z; have z : k ∉ c.subtreeCtrl := by simpa using z
        have U2 : ∀ x ∈ s.nodes, x.cgId ≠ i → x.parentId = some i → (∀ j ∈ x.subtreeCtrl, j ∈ c.subtreeCtrl ++ [k]) ∧ (c.mode = .threaded → x.mode = .threaded) := fun x m1 _ q => by
          have := W s h x c m1 m (by rw [m0]; exact q); exact ⟨fun j n => List.mem_append_left _ (this.1 j n), this.2⟩
        split
        · rename_i y; have y : i = 0 := by simpa using y
          have w0 := w.2.2.1 (m0.trans y); split
          · exact h
          · rename_i u; have u : k ∈ s.rootCtrls := by simpa using u
            refine up s h i c e _ (by rfl) (by rfl) (na _ _ w.1 z) w.2.1 (fun _ => w0.2) (fun n => absurd y n) (fun q => ?_) (fun _ j n => ?_) (fun p _ q => ?_) U2 _
            · exact absurd (w0.2.symm.trans q) (by decide)
            · rcases List.mem_append.1 n with n | n
              · rw [un _ h1 c r0 m r1 (by rw [m0, y, r2])] at n; exact r5 j n
              · rw [List.mem_singleton.1 n]; exact u
            · rw [w0.1] at q; cases q
        · rename_i y; have y : i ≠ 0 := by simpa using y
          split
          · exact h
          · rename_i u; simp only [bne, bq, Bool.or_eq_true, not_or, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not, Bool.not_eq_false, List.isEmpty_iff] at u
            split
            · exact h
            · rename_i p g; split
              · exact h
              · rename_i v; have v : k ∈ p.subtreeCtrl := by simpa using v
                refine up s h i c e _ (by rfl) (by rfl) (na _ _ w.1 z) w.2.1 (fun q => absurd q y) (fun _ _ _ => u.2) (fun q => ?_) (fun q => absurd q y) (fun q n t => ?_) U2 _
                · exact absurd (u.1.symm.trans q) (by decide)
                · rw [t, Option.bind_some] at g; have := M _ _ g; have T := W s h c q m n t; rw [un _ h1 p q this.1 n this.2] at v
                  exact ⟨fun j r => (List.mem_append.1 r).elim (T.1 j) fun r => by rw [List.mem_singleton.1 r]; exact v, T.2⟩
  | disableCtrl i k =>
    simp only [stepCgroup]; split
    · exact h
    · rename_i c e; obtain ⟨m, m0⟩ := M _ _ e; have w := h3 c m; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or] at z; have R := rn k c.subtreeCtrl
        refine up s h i c e _ (by rfl) (by rfl) (ns _ _ w.1 R.1) w.2.1 (fun q => (w.2.2.1 (m0.trans q)).2) (fun n q t => w.2.2.2.1 (by rw [m0]; exact n) q fun u => t (by (try dsimp only); rw [u]; rfl)) (fun q => ?_) (fun q j n => ?_) (fun p n t => ?_) (fun x n _ t => ?_) _
        · have := w.2.2.2.2.1 q; rw [m0] at this; exact ⟨this.1, by (try dsimp only); rw [this.2]; rfl⟩
        · have n := R.1.subset n; rw [un _ h1 c r0 m r1 (by rw [m0, q, r2])] at n; exact r5 j n
        · have T := W s h c p m n t; exact ⟨fun j r => T.1 j (R.1.subset r), T.2⟩
        · have T := W s h x c n m (by rw [m0]; exact t); refine ⟨fun j r => R.2 j (T.1 j r) fun q => z.2 ?_, T.2⟩
          exact List.any_eq_true.2 ⟨x, n, by rw [t]; simp only [beq_self_eq_true, Bool.true_and]; exact List.any_eq_true.2 ⟨j, r, by simp [q]⟩⟩
  | attachProc i k =>
    simp only [stepCgroup]; split
    · exact h
    · rename_i z; split
      · exact h
      · rename_i c e; obtain ⟨m, m0⟩ := M _ _ e; have w := h3 c m; split
        · exact h
        · rename_i y; have K : k ∉ c.procs := fun q => z (List.any_eq_true.2 ⟨c, m, List.any_eq_true.2 ⟨k, q, by simp⟩⟩)
          refine up s h i c e _ (by rfl) (by rfl) w.1 (na _ _ w.2.1 K) (fun q => (w.2.2.1 (m0.trans q)).2) (fun n q t => ?_) (fun q => by rw [← m0]; exact w.2.2.2.2.1 q) (fun q j n => ?_) (fun p n t => W s h c p m n t) (fun x n _ t => W s h x c n m (by rw [m0]; exact t)) _
          · exact absurd (by simp only [Bool.and_eq_true]; exact ⟨⟨by simpa using n, by rw [bq]; simpa using q⟩, by simpa using t⟩) y
          · have n : j ∈ c.subtreeCtrl := n; rw [un _ h1 c r0 m r1 (by rw [m0, q, r2])] at n; exact r5 j n
  | detachProc i k =>
    simp only [stepCgroup]; split
    · exact h
    · rename_i c e; obtain ⟨m, m0⟩ := M _ _ e; have w := h3 c m; split
      · exact h
      · refine up s h i c e _ (by rfl) (by rfl) w.1 (ns _ _ w.2.1 (rn k _).1) (fun q => (w.2.2.1 (m0.trans q)).2) (fun n q t => ?_) (fun q => by rw [← m0]; exact w.2.2.2.2.1 q) (fun q j n => ?_) (fun p n t => W s h c p m n t) (fun x n _ t => W s h x c n m (by rw [m0]; exact t)) _
        · (try dsimp only); rw [w.2.2.2.1 (by rw [m0]; exact n) q t]; rfl
        · have n : j ∈ c.subtreeCtrl := n; rw [un _ h1 c r0 m r1 (by rw [m0, q, r2])] at n; exact r5 j n
  | setThreaded i =>
    simp only [stepCgroup]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; split
      · exact h
      · rename_i c e; obtain ⟨m, m0⟩ := M _ _ e; have w := h3 c m; split
        · exact h
        · rename_i u; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff] at u
          refine up s h i c e _ (by rfl) (by rfl) w.1 w.2.1 (fun q => absurd q z.1) (fun _ q => (by cases q)) (fun _ => ⟨z.1, u.2⟩) (fun q => absurd q z.1) (fun p n t => ⟨(W s h c p m n t).1, fun _ => rfl⟩) (fun x n _ t => absurd (List.any_eq_true.2 ⟨x, n, by rw [t]; simp⟩) z.2) _
theorem ini (l : List Nat) : ValidCgroup (initCgroup l) := ⟨⟨by simp, trivial⟩, ⟨_, List.mem_singleton.2 rfl, rfl, rfl, rfl, fun k m => (by cases m)⟩, fun c m => by rw [List.mem_singleton.1 m]; exact ⟨trivial, trivial, fun _ => ⟨rfl, rfl⟩, fun k => absurd rfl k, fun k => (by cases k), fun p k => (by cases k)⟩⟩
theorem cB (s : CgroupState) (c : CgroupNode) (p : Nat) (h : ValidCgroup s) (a : c ∈ s.nodes) (b : c.cgId ≠ 0) (d : c.mode = .domain) (e : c.subtreeCtrl ≠ []) : c.procs = [] ∧ (stepCgroup s (.attachProc c.cgId p)).nodes = s.nodes ∧ (stepCgroup s (.attachProc c.cgId p)).rejectCount = s.rejectCount + 1 := by
  refine ⟨(h.2.2 c a).2.2.2.1 b d e, ?_⟩; simp only [stepCgroup]; split
  · exact ⟨rfl, rfl⟩
  · rw [mf _ h.1 c a]; (try dsimp only); rw [if_pos (by simp only [Bool.and_eq_true]; exact ⟨⟨by simpa using b, by rw [bq]; simpa using d⟩, by simpa using e⟩)]; exact ⟨rfl, rfl⟩
theorem cC (s : CgroupState) (c p g : CgroupNode) (h : ValidCgroup s) (a : c ∈ s.nodes) (b : p ∈ s.nodes) (d : g ∈ s.nodes) (e : c.parentId = some p.cgId) (f : p.parentId = some g.cgId) : ∀ k ∈ c.subtreeCtrl, k ∈ g.subtreeCtrl := fun k m => (W s h p g b d f).1 k ((W s h c p a b e).1 k m)
theorem cD (s : CgroupState) (p c : CgroupNode) (k : Nat) (h : ValidCgroup s) (a : p ∈ s.nodes) (b : c ∈ s.nodes) (d : c.parentId = some p.cgId) (e : k ∈ c.subtreeCtrl) : (stepCgroup s (.disableCtrl p.cgId k)).nodes = s.nodes ∧ (stepCgroup s (.disableCtrl p.cgId k)).rejectCount = s.rejectCount + 1 := by
  simp only [stepCgroup]; rw [mf _ h.1 p a]; (try dsimp only); rw [if_pos]
  · exact ⟨rfl, rfl⟩
  · rw [Bool.or_eq_true]; right; exact List.any_eq_true.2 ⟨c, b, by rw [d]; simpa using e⟩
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
--nohint bq
--nohint rn
--nohint un
--nohint W
--nohint up
--nohint ini
--nohint cB
--nohint cC
--nohint cD



theorem run_ok (ops : List CgroupOp) : ∀ s, ValidCgroup s → ValidCgroup (runCgroup s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rootCtrls : List Nat) : ValidCgroup (initCgroup rootCtrls) := by
  first | (simp [ValidCgroup, initCgroup, NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, rejCg, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk]; done) | grind [ValidCgroup, initCgroup, NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, rejCg, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk] | (simp [ValidCgroup, initCgroup, NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, rejCg, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk]; omega)
theorem reach_ok (rootCtrls : List Nat) (ops : List CgroupOp) : ValidCgroup (runCgroup (initCgroup rootCtrls) ops) := run_ok ops _ (init_ok rootCtrls)
grind_pattern reach_ok => runCgroup (initCgroup rootCtrls) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCgroup, initCgroup, NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, rejCg, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk]; done) | grind [ValidCgroup, initCgroup, NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, rejCg, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk] | (simp [ValidCgroup, initCgroup, NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, rejCg, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk]; omega))
  · (simp_all [NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, initCgroup, rejCg, stepCgroup, runCgroup, ValidCgroup, cgroupWitness, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk]; done)
  · grind [ValidCgroup, stepCgroup, NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, rejCg, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk]
  · grind [ValidCgroup, stepCgroup, NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, rejCg, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk]
  · rename_i h a b d e f k m; exact cC _ _ _ _ h a b d e f k m
  · grind [ValidCgroup, stepCgroup, NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, rejCg, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk]
  · grind [ValidCgroup, stepCgroup, NoDupNat, removeNat, getCg, setCg, isProcAttached, hasChildWithCtrl, hasChildren, rejCg, getCg_mem, getCg_none, getCg_isNone, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, setCg_len_le, setCg_len_eq, NoDupNat_app, NoDupNat_cat, getCg_gs, getCg_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cgId_ap_id, NoDupNat_cgId_setCg_id, setCg_yw, setCg_getCg_fs, setCg_getCg_fo, setCg_NoDupNat_yk, getCg_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
