/-
  AutoPrize (autoprize.org), problem linux-block-blk-mq-tag-reserved-shared-fsm
  Accepted 2026-12-31, proof id 60234, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findTagSlot_mem (k : Nat) (l : List TagSlot) (e : TagSlot) (h : findTagSlot k l = some e) : e ∈ l ∧ e.tag = k := by
  induction l <;> first | grind [findTagSlot] | grind (splits := 20) [findTagSlot, Option.isSome]
theorem findTagSlot_none (k : Nat) (l : List TagSlot) (h : findTagSlot k l = none) : ∀ e ∈ l, e.tag ≠ k := by
  induction l <;> first | grind [findTagSlot] | grind (splits := 20) [findTagSlot, Option.isSome]
theorem findTagSlot_isNone (k : Nat) (l : List TagSlot) (h : (findTagSlot k l).isSome = false) : findTagSlot k l = none := by
  induction l <;> first | grind [findTagSlot, Option.isSome] | grind (splits := 20) [findTagSlot, Option.isSome, Option.isSome]
theorem findTagSlot_uniq (l : List TagSlot) (e : TagSlot) (hn : NoDupTag l) (h : e ∈ l) : findTagSlot e.tag l = some e := by
  induction l <;> first | grind [findTagSlot, NoDupTag] | grind (splits := 20) [findTagSlot, NoDupTag, Option.isSome]
theorem countReserved_findTagSlot_le (k : Nat) (l : List TagSlot) (e : TagSlot) (h : findTagSlot k l = some e) : ((if e.reserved then 1 else 0)) ≤ countReserved l := by
  induction l <;> first | grind [findTagSlot, countReserved] | grind (splits := 20) [findTagSlot, countReserved, Option.isSome]
theorem countReserved_append (l m : List TagSlot) : countReserved (l ++ m) = countReserved l + countReserved m := by
  induction l <;> first | grind [countReserved] | grind (splits := 20) [countReserved, Option.isSome]
theorem NoDupTag_append (l : List TagSlot) (a : TagSlot) (h : NoDupTag l) (h2 : ∀ x ∈ l, x.tag ≠ a.tag) : NoDupTag (l ++ [a]) := by
  induction l <;> first | grind [NoDupTag] | grind (splits := 20) [NoDupTag, Option.isSome]
theorem setTagBusy_len_le (tag : Nat) (b : Bool) (l : List TagSlot) : (setTagBusy tag b l).length ≤ l.length := by
  induction l <;> first | grind [setTagBusy] | grind (splits := 20) [setTagBusy, Option.isSome]
theorem setTagBusy_len_eq (tag : Nat) (b : Bool) (l : List TagSlot) : (setTagBusy tag b l).length = l.length := by
  induction l <;> first | grind [setTagBusy] | grind (splits := 20) [setTagBusy, Option.isSome]
theorem countReserved_setTagBusy_eq (tag : Nat) (b : Bool) (l : List TagSlot) : countReserved (setTagBusy tag b l) = countReserved l := by
  induction l <;> first | grind [setTagBusy, countReserved] | grind (splits := 20) [setTagBusy, countReserved, Option.isSome]
theorem countReserved_setTagBusy_le (tag : Nat) (b : Bool) (l : List TagSlot) : countReserved (setTagBusy tag b l) ≤ countReserved l := by
  induction l <;> first | grind [setTagBusy, countReserved] | grind (splits := 20) [setTagBusy, countReserved, Option.isSome]
theorem setTagBusy_key (tag : Nat) (b : Bool) (l : List TagSlot) (x : TagSlot) (h : x ∈ setTagBusy tag b l) : ∃ y ∈ l, y.tag = x.tag := by
  induction l <;> first | grind [setTagBusy] | grind (splits := 20) [setTagBusy, Option.isSome]
theorem NoDupTag_setTagBusy_p (tag : Nat) (b : Bool) (l : List TagSlot) (h : NoDupTag l) : NoDupTag (setTagBusy tag b l) := by
  induction l <;> first | grind [setTagBusy, NoDupTag, setTagBusy_key] | grind (splits := 20) [setTagBusy, NoDupTag, setTagBusy_key, Option.isSome]
theorem NoDupTag_cat_tag (l m : List TagSlot) : NoDupTag (l ++ m) ↔ NoDupTag l ∧ NoDupTag m ∧ ∀ x ∈ l, ∀ y ∈ m, x.tag ≠ y.tag := by
  induction l <;> first | grind [NoDupTag] | grind (splits := 20) [NoDupTag, Option.isSome]
theorem findTagSlot_gs (tag : Nat) (l : List TagSlot) (x : TagSlot) (h : findTagSlot tag l = some x) : x ∈ l ∧ (x.tag == tag) := by
  induction l <;> first | grind [findTagSlot] | grind (splits := 20) [findTagSlot, Option.isSome]
theorem findTagSlot_gn (tag : Nat) (l : List TagSlot) (h : findTagSlot tag l = none) : ∀ x ∈ l, ¬(x.tag == tag) := by
  induction l <;> first | grind [findTagSlot] | grind (splits := 20) [findTagSlot, Option.isSome]
theorem countBusy_app_add (wantReserved : Bool) (l m : List TagSlot) : countBusy wantReserved (l ++ m) = countBusy wantReserved l + countBusy wantReserved m := by
  induction l <;> first | grind [countBusy] | grind (splits := 20) [countBusy, Option.isSome]
theorem countReserved_app_add  (l m : List TagSlot) : countReserved  (l ++ m) = countReserved  l + countReserved  m := by
  induction l <;> first | grind [countReserved] | grind (splits := 20) [countReserved, Option.isSome]
theorem countBusy_findTagSlot_ge (wantReserved : Bool) (k : Nat) (l : List TagSlot) (e : TagSlot) (h : findTagSlot k l = some e) : ((if e.reserved == wantReserved && e.busy then 1 else 0)) ≤ countBusy wantReserved l := by
  induction l <;> first | grind [findTagSlot, countBusy] | grind (splits := 20) [findTagSlot, countBusy, Option.isSome]
theorem NoDupTag_n_hh (l : List TagSlot) : (NoDupTag l) ↔ (l.map (·.tag)).Nodup := by
  induction l with
  | nil => simp [NoDupTag]
  | cons a0 t ih => simp only [NoDupTag, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupTag_ap_id (a : TagSlot) (l : List TagSlot) (h : NoDupTag l) (h2 : ∀ x ∈ l, x.tag ≠ a.tag) : NoDupTag (l ++ [a]) := by
  rw [NoDupTag_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setTagBusy_tag_s_hh (tag : Nat) (b : Bool) (l : List TagSlot) : ((setTagBusy tag b l).map (·.tag)).Sublist (l.map (·.tag)) := by
  induction l with
  | nil => simp [setTagBusy]
  | cons a0 t ih =>
    simp only [setTagBusy, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupTag_setTagBusy_id (tag : Nat) (b : Bool) (l : List TagSlot) (h : NoDupTag l) : NoDupTag (setTagBusy tag b l) := by
  rw [NoDupTag_n_hh] at h ⊢; exact h.sublist (setTagBusy_tag_s_hh tag b l)
theorem countBusy_findTagSlot_fle (wantReserved : Bool) (k0 : Nat) (l0 : List TagSlot) (e0 : TagSlot) (h : findTagSlot k0 l0 = some e0) : (if e0.reserved == wantReserved && e0.busy then 1 else 0) ≤ countBusy wantReserved l0 := by
  induction l0 with
  | nil => simp [findTagSlot] at h
  | cons a0 t0 ih =>
    simp only [findTagSlot] at h; split at h
    · cases h; simp only [countBusy]; omega
    · have := ih h; simp only [countBusy]; omega
theorem countReserved_findTagSlot_fle  (k0 : Nat) (l0 : List TagSlot) (e0 : TagSlot) (h : findTagSlot k0 l0 = some e0) : (if e0.reserved then 1 else 0) ≤ countReserved l0 := by
  induction l0 with
  | nil => simp [findTagSlot] at h
  | cons a0 t0 ih =>
    simp only [findTagSlot] at h; split at h
    · cases h; simp only [countReserved]; omega
    · have := ih h; simp only [countReserved]; omega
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
theorem NoDupTag_TagSlot_tag_uq_hh (l : List TagSlot) (hn : NoDupTag l) (x y : TagSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.tag = y.tag) : x = y := by
  rw [NoDupTag_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem setTagBusy_yw (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (x : TagSlot) (h : x ∈ setTagBusy tag0 b0 l) : x ∈ l ∨ ∃ y ∈ l, y.tag = tag0 ∧ x = (fun w1 : TagSlot => { w1 with busy := b0 }) y := by
  induction l with
  | nil => simp [setTagBusy] at h
  | cons a0 t ih => simp only [setTagBusy] at h; grind
theorem setTagBusy_yz_hh (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (h : ∀ y ∈ l, y.tag ≠ tag0) : setTagBusy tag0 b0 l = l := by
  induction l with
  | nil => simp [setTagBusy]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setTagBusy, *]
theorem setTagBusy_tag_yk_hh (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (hf : ∀ y, ((fun w1 : TagSlot => { w1 with busy := b0 }) y).tag = y.tag) (hn : (l.map (·.tag)).Nodup) (x : TagSlot) (h : x ∈ setTagBusy tag0 b0 l) : (x ∈ l ∧ x.tag ≠ tag0) ∨ ∃ y ∈ l, y.tag = tag0 ∧ x = (fun w1 : TagSlot => { w1 with busy := b0 }) y := by
  induction l with
  | nil => simp [setTagBusy] at h
  | cons a0 t ih => have hz := setTagBusy_yz_hh tag0 b0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setTagBusy] at h; grind
theorem countBusy_setTagBusy_ym_hh (wantReserved0 : Bool) (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (e : TagSlot) (hn : (l.map (·.tag)).Nodup) (hm : e ∈ l) (hk : e.tag = tag0) : countBusy wantReserved0 (setTagBusy tag0 b0 l) + countBusy wantReserved0 [e] = countBusy wantReserved0 l + countBusy wantReserved0 [(fun w1 : TagSlot => { w1 with busy := b0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := setTagBusy_yz_hh tag0 b0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [setTagBusy, countBusy, w, hk]; try omega
    · have := i g; have c : ¬ (a0.tag = tag0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [setTagBusy, countBusy, c] at *; omega
theorem countBusy_setTagBusy_NoDupTag_yp_hh (wantReserved0 : Bool) (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (e : TagSlot) (hn : NoDupTag l) (hm : e ∈ l) (hk : e.tag = tag0) : countBusy wantReserved0 (setTagBusy tag0 b0 l) + countBusy wantReserved0 [e] = countBusy wantReserved0 l + countBusy wantReserved0 [(fun w1 : TagSlot => { w1 with busy := b0 }) e] := by
  rw [NoDupTag_n_hh] at hn; exact countBusy_setTagBusy_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countBusy_setTagBusy_NoDupTag_yp_hh => countBusy wantReserved0 (setTagBusy tag0 b0 l), e ∈ l
theorem countReserved_setTagBusy_ym_hh  (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (e : TagSlot) (hn : (l.map (·.tag)).Nodup) (hm : e ∈ l) (hk : e.tag = tag0) : countReserved  (setTagBusy tag0 b0 l) + countReserved  [e] = countReserved  l + countReserved  [(fun w1 : TagSlot => { w1 with busy := b0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := setTagBusy_yz_hh tag0 b0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [setTagBusy, countReserved, w, hk]; try omega
    · have := i g; have c : ¬ (a0.tag = tag0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [setTagBusy, countReserved, c] at *; omega
theorem countReserved_setTagBusy_NoDupTag_yp_hh  (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (e : TagSlot) (hn : NoDupTag l) (hm : e ∈ l) (hk : e.tag = tag0) : countReserved  (setTagBusy tag0 b0 l) + countReserved  [e] = countReserved  l + countReserved  [(fun w1 : TagSlot => { w1 with busy := b0 }) e] := by
  rw [NoDupTag_n_hh] at hn; exact countReserved_setTagBusy_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countReserved_setTagBusy_NoDupTag_yp_hh => countReserved  (setTagBusy tag0 b0 l), e ∈ l
theorem setTagBusy_findTagSlot_fs (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (hf : ∀ y, ((fun w1 : TagSlot => { w1 with busy := b0 }) y).tag = y.tag) : findTagSlot tag0 (setTagBusy tag0 b0 l) = (findTagSlot tag0 l).map (fun w1 : TagSlot => { w1 with busy := b0 }) := by
  induction l with
  | nil => simp [setTagBusy, findTagSlot]
  | cons a0 t ih => by_cases c : a0.tag = tag0 <;> simp [setTagBusy, findTagSlot, c, hf, ih]
theorem setTagBusy_findTagSlot_fo (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (j : Nat) (hf : ∀ y, ((fun w1 : TagSlot => { w1 with busy := b0 }) y).tag = y.tag) (hj : j ≠ tag0) : findTagSlot j (setTagBusy tag0 b0 l) = findTagSlot j l := by
  induction l with
  | nil => simp [setTagBusy, findTagSlot]
  | cons a0 t ih => by_cases c : a0.tag = tag0 <;> by_cases c2 : a0.tag = j <;> first | (simp [setTagBusy, findTagSlot, c, c2, hf, ih]; done) | (simp [setTagBusy, findTagSlot, c, c2, hf, ih] <;> simp_all; done) | grind [setTagBusy, findTagSlot]
theorem setTagBusy_NoDupTag_yi_hh (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (y : TagSlot) (hn : NoDupTag l) (h : y ∈ l) : (y ∈ setTagBusy tag0 b0 l ∧ y.tag ≠ tag0) ∨ ((fun w1 : TagSlot => { w1 with busy := b0 }) y ∈ setTagBusy tag0 b0 l ∧ y.tag = tag0) := by
  rw [NoDupTag_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setTagBusy_yz_hh tag0 b0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.tag = tag0
      · exact Or.inr ⟨by simp [setTagBusy, c], c⟩
      · exact Or.inl ⟨by simp [setTagBusy, c], c⟩
    · by_cases c : a0.tag = tag0
      · have e : y.tag ≠ tag0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setTagBusy, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setTagBusy, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setTagBusy, c, q.1], q.2⟩
grind_pattern setTagBusy_NoDupTag_yi_hh => setTagBusy tag0 b0 l, y ∈ l
theorem setTagBusy_NoDupTag_ye_hh (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (e x : TagSlot) (hf : ∀ y, ((fun w1 : TagSlot => { w1 with busy := b0 }) y).tag = y.tag) (hn : NoDupTag l) (hm : e ∈ l) (hk : e.tag = tag0) (h : x ∈ setTagBusy tag0 b0 l) : (x ∈ l ∧ x.tag ≠ tag0) ∨ x = (fun w1 : TagSlot => { w1 with busy := b0 }) e := by
  have q := hn; rw [NoDupTag_n_hh] at q
  rcases setTagBusy_tag_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupTag_TagSlot_tag_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setTagBusy_NoDupTag_ye_hh => x ∈ setTagBusy tag0 b0 l, e ∈ l
theorem setTagBusy_NoDupTag_yk (tag0 : Nat) (b0 : Bool) (l : List TagSlot) (hf : ∀ y, ((fun w1 : TagSlot => { w1 with busy := b0 }) y).tag = y.tag) (hn : NoDupTag l) (x : TagSlot) (h : x ∈ setTagBusy tag0 b0 l) : (x ∈ l ∧ x.tag ≠ tag0) ∨ ∃ y ∈ l, y.tag = tag0 ∧ x = (fun w1 : TagSlot => { w1 with busy := b0 }) y := by
  rw [NoDupTag_n_hh] at hn; exact setTagBusy_tag_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findTagSlot_pk_hh (tag0 : Nat) (l : List TagSlot) (e : TagSlot) (h : findTagSlot tag0 l = some e) : e ∈ l ∧ (e.tag == tag0) := by
  induction l generalizing e with
  | nil => simp [findTagSlot] at h
  | cons a0 t ih => first | grind [findTagSlot] | (simp only [findTagSlot] at h; (repeat' split at h) <;> grind)
grind_pattern findTagSlot_pk_hh => findTagSlot tag0 l, some e
theorem findTagSlot_pk (tag0 : Nat) (l : List TagSlot) (e : TagSlot) (h : findTagSlot tag0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findTagSlot] at h
  | cons a0 t ih => first | grind [findTagSlot] | (simp only [findTagSlot] at h; (repeat' split at h) <;> grind)
theorem countBusy_ml_hh (wantReserved0 : Bool) (l : List TagSlot) (e : TagSlot) (h : e ∈ l) : countBusy wantReserved0 [e] ≤ countBusy wantReserved0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countBusy]; omega
                    · have := ih g; simp only [countBusy] at *; omega
grind_pattern countBusy_ml_hh => countBusy wantReserved0 l, e ∈ l
theorem countReserved_ml_hh  (l : List TagSlot) (e : TagSlot) (h : e ∈ l) : countReserved  [e] ≤ countReserved  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countReserved]; omega
                    · have := ih g; simp only [countReserved] at *; omega
grind_pattern countReserved_ml_hh => countReserved  l, e ∈ l
theorem countReserved_setTagBusy_lx_hh  (tag0 : Nat) (b0 : Bool) (l : List TagSlot) : countReserved  (setTagBusy tag0 b0 l) ≤ countReserved  l := by
  induction l with
  | nil => simp [setTagBusy, countReserved]
  | cons a0 t ih => simp only [setTagBusy, countReserved]; (repeat' split) <;> simp_all [countReserved] <;> omega
grind_pattern countReserved_setTagBusy_lx_hh => countReserved  (setTagBusy tag0 b0 l)
theorem NoDupTag_pw_hh (l : List TagSlot) : NoDupTag l ↔ l.Pairwise (fun uu vv => uu.tag ≠ vv.tag) := by
  induction l with
  | nil => simp [NoDupTag]
  | cons a t ih => first | (simp only [NoDupTag, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupTag]
    | cons c u =>
      simp only [NoDupTag] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupTag_sl_hh (l m : List TagSlot) (h : m.Sublist l) (h2 : NoDupTag l) : NoDupTag m := by
  rw [NoDupTag_pw_hh] at *; exact h2.sublist h
theorem NoDupTag_tail_sq (l : List TagSlot) (h : NoDupTag l) : NoDupTag l.tail := NoDupTag_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupTag_dropLast_sq (l : List TagSlot) (h : NoDupTag l) : NoDupTag l.dropLast := NoDupTag_sl_hh _ _ (List.dropLast_sublist _) h
--auto
def cb (w : Bool) (x : TagSlot) : Nat := if x.reserved == w && x.busy then 1 else 0
theorem sl (t : Nat) (b : Bool) (l : List TagSlot) : (setTagBusy t b l).length = l.length ∧ countReserved (setTagBusy t b l) = countReserved l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a r ih => simp only [setTagBusy]; split
                   · exact ⟨rfl, rfl⟩
                   · exact ⟨congrArg (· + 1) ih.1, by simp only [countReserved, ih.2]⟩
theorem sm (t : Nat) (b : Bool) (l : List TagSlot) : ∀ x ∈ setTagBusy t b l, ∃ y ∈ l, x.tag = y.tag ∧ x.reserved = y.reserved := by
  induction l with
  | nil => intro x m; cases m
  | cons a r ih => intro x m; simp only [setTagBusy] at m; split at m <;> rcases List.mem_cons.1 m with m | m
                   · exact ⟨a, by simp, by rw [m], by rw [m]⟩
                   · exact ⟨x, List.mem_cons_of_mem _ m, rfl, rfl⟩
                   · exact ⟨a, by simp, by rw [m], by rw [m]⟩
                   · obtain ⟨y, p, q⟩ := ih x m; exact ⟨y, List.mem_cons_of_mem _ p, q⟩
theorem sn (t : Nat) (b : Bool) (l : List TagSlot) (h : NoDupTag l) : NoDupTag (setTagBusy t b l) := by
  induction l with
  | nil => trivial
  | cons a r ih => simp only [setTagBusy]; split
                   · exact h
                   · refine ⟨fun x m => ?_, ih h.2⟩; obtain ⟨y, p, q⟩ := sm _ _ _ x m; rw [q.1]; exact h.1 y p
theorem sc (w b : Bool) (l : List TagSlot) (h : NoDupTag l) (x : TagSlot) (m : x ∈ l) : countBusy w (setTagBusy x.tag b l) + cb w x = countBusy w l + cb w { x with busy := b } := by
  induction l with
  | nil => cases m
  | cons a r ih => simp only [setTagBusy]; rcases List.mem_cons.1 m with m | m
                   · subst m; rw [if_pos (by simp)]; show cb w _ + countBusy w r + cb w x = cb w x + countBusy w r + cb w _; omega
                   · rw [if_neg (by simpa using h.1 x m)]; have := ih h.2 m
                     show cb w a + countBusy w (setTagBusy x.tag b r) + cb w x = cb w a + countBusy w r + cb w _; omega
theorem br (l : List TagSlot) : countBusy true l ≤ countReserved l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a r ih => simp only [countBusy, countReserved]; cases a.reserved <;> cases a.busy <;> simp <;> omega
theorem ff (w : Bool) (l : List TagSlot) (t : Nat) (h : findFreeSlot w l = some t) : ∃ x ∈ l, x.reserved = w ∧ x.busy = false ∧ x.tag = t := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findFreeSlot] at h; split at h
                   · rename_i z; cases h; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at z; exact ⟨a, by simp, z.1, z.2, rfl⟩
                   · obtain ⟨x, p, q⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ p, q⟩
theorem ft (l : List TagSlot) (t : Nat) (x : TagSlot) (h : findTagSlot t l = some x) : x ∈ l ∧ x.tag = t := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findTagSlot] at h; split at h
                   · rename_i z; cases h; exact ⟨by simp, by simpa using z⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem k1 (x : TagSlot) (w v b : Bool) (h : x.reserved = v) : cb w { x with busy := b } = if v == w && b then 1 else 0 := by simp only [cb, h]
theorem k2 (x : TagSlot) (w v b : Bool) (h : x.reserved = v) (g : x.busy = b) : cb w x = if v == w && b then 1 else 0 := by simp only [cb, h, g]
theorem fr (s : TagPoolState) (h : ValidTagPool s) (v : Bool) (t : Nat) (f : findFreeSlot v s.slots = some t) :
    countBusy v (setTagBusy t true s.slots) = countBusy v s.slots + 1 ∧ countBusy (!v) (setTagBusy t true s.slots) = countBusy (!v) s.slots := by
  obtain ⟨x, m, a, b, c⟩ := ff _ _ _ f; subst c
  have p := sc v true _ h.1 x m; have q := sc (!v) true _ h.1 x m
  rw [k2 _ _ _ _ a b, k1 _ _ _ _ a] at p q
  cases v <;> simp at p q ⊢ <;> exact ⟨p, q⟩
theorem gen (s s' : TagPoolState) (h : ValidTagPool s) (t : Nat) (b : Bool) (e : s'.slots = setTagBusy t b s.slots) (e1 : s'.nrTags = s.nrTags) (e2 : s'.nrReservedTags = s.nrReservedTags) (e3 : s'.activeNormalDepth = s.activeNormalDepth)
    (c : countBusy false s'.slots ≤ s.activeNormalDepth) (n : s'.normalAllocs = s'.normalFreed + countBusy false s'.slots) (r : s'.reservedAllocs = s'.reservedFreed + countBusy true s'.slots) : ValidTagPool s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨by rw [e]; exact sn _ _ _ h1, by rw [e, e1, (sl _ _ _).1]; exact h2, by rw [e1, e2]; exact h3, by rw [e1, e2, e3]; exact h4, by rw [e, e2, (sl _ _ _).2]; exact h5, fun x m => ?_, by rw [e3]; exact c, ?_, n, r⟩
  · rw [e] at m; obtain ⟨y, p, q, z⟩ := sm _ _ _ x m; rw [e1, e2, q, z]; exact h6 y p
  · have := br s'.slots; rw [e, (sl _ _ _).2, h5, ← e, ← e2] at this; exact this
theorem step_ok (s : TagPoolState) (op : TagOp) (h : ValidTagPool s) : ValidTagPool (stepTagPool s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases op with
  | allocNormalTag =>
    simp only [stepTagPool]; split
    · split
      · rename_i t f; have q := fr s h0 _ _ f; have q2 : countBusy true (setTagBusy t true s.slots) = countBusy true s.slots := q.2
        exact gen s _ h0 t true rfl rfl rfl rfl (by simp only [q.1]; omega) (by simp only [q.1]; omega) (by simp only [q2]; exact h10)
      · exact h0
    · exact h0
  | allocReservedTag =>
    simp only [stepTagPool]; split
    · rename_i t f; have q := fr s h0 _ _ f; have q2 : countBusy false (setTagBusy t true s.slots) = countBusy false s.slots := q.2
      exact gen s _ h0 t true rfl rfl rfl rfl (by simp only [q2]; exact h7) (by simp only [q2]; exact h9) (by simp only [q.1]; omega)
    · exact h0
  | freeTag t =>
    simp only [stepTagPool]; split
    · rename_i x f; obtain ⟨m, e⟩ := ft _ _ _ f; subst e; split
      · rename_i g
        have p := sc true false _ h1 x m; have q := sc false false _ h1 x m
        split
        · rename_i v; rw [k2 _ _ _ _ v g, k1 _ _ _ _ v] at p q; simp at p q
          exact gen s _ h0 x.tag false rfl rfl rfl rfl (by simp only [q]; exact h7) (by simp only [q]; exact h9) (by simp only []; omega)
        · rename_i v; have v : x.reserved = false := by simpa using v
          rw [k2 _ _ _ _ v g, k1 _ _ _ _ v] at p q; simp at p q
          exact gen s _ h0 x.tag false rfl rfl rfl rfl (by simp only []; omega) (by simp only []; omega) (by simp only [p]; exact h10)
      · exact h0
    · exact h0
  | resizeNormalDepth d =>
    simp only [stepTagPool]; split
    · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; exact ⟨h1, h2, h3, z.2, h5, h6, z.1, h8, h9, h10⟩
    · exact h0
theorem ca (w : Bool) (l : List TagSlot) (x : TagSlot) (h : x.busy = false) : countBusy w (l ++ [x]) = countBusy w l := by
  induction l with
  | nil => simp [countBusy, h]
  | cons a r ih => simp only [List.cons_append, countBusy, ih]
theorem cr (l : List TagSlot) (x : TagSlot) : countReserved (l ++ [x]) = countReserved l + (if x.reserved then 1 else 0) := by
  induction l with
  | nil => simp [countReserved]
  | cons a r ih => simp only [List.cons_append, countReserved, ih]; omega
theorem nx (l : List TagSlot) (x : TagSlot) (h : NoDupTag l) (n : ∀ y ∈ l, y.tag ≠ x.tag) : NoDupTag (l ++ [x]) := by
  induction l with
  | nil => exact ⟨fun _ m => (by cases m), trivial⟩
  | cons a r ih => refine ⟨fun y m => ?_, ih h.2 (fun y m => n y (List.mem_cons_of_mem _ m))⟩
                   rcases List.mem_append.1 m with m | m
                   · exact h.1 y m
                   · rw [List.mem_singleton.1 m]; exact n a (by simp)
theorem mk (r n : Nat) : NoDupTag (mkTagSlots r n) ∧ (mkTagSlots r n).length = n ∧ countReserved (mkTagSlots r n) = min r n ∧ (∀ x ∈ mkTagSlots r n, x.tag < n ∧ (x.reserved = true ↔ x.tag < r)) ∧ ∀ w, countBusy w (mkTagSlots r n) = 0 := by
  induction n with
  | zero => exact ⟨trivial, rfl, by simp [mkTagSlots, countReserved], fun _ m => (by cases m), fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c, d, e⟩ := ih; simp only [mkTagSlots]
    refine ⟨nx _ _ a (fun y m => Nat.ne_of_lt (d y m).1), by rw [List.length_append, b]; rfl, ?_, fun x m => ?_, fun w => by rw [ca _ _ _ rfl]; exact e w⟩
    · rw [cr, c]; simp only [decide_eq_true_eq]; split <;> omega
    · rcases List.mem_append.1 m with m | m
      · exact ⟨Nat.lt_succ_of_lt (d x m).1, (d x m).2⟩
      · rw [List.mem_singleton.1 m]; exact ⟨Nat.lt_succ_self _, by simp⟩
theorem ini (n r : Nat) : ValidTagPool (initTagPool n r) := by
  obtain ⟨a, b, c, d, e⟩ := mk (min r n) n
  refine ⟨a, b, Nat.min_le_right _ _, Nat.le_refl _, ?_, d, ?_, ?_, ?_, ?_⟩
  · show countReserved (mkTagSlots (min r n) n) = min r n; rw [c]; omega
  · show countBusy _ (mkTagSlots (min r n) n) ≤ _; rw [e]; exact Nat.zero_le _
  · show countBusy _ (mkTagSlots (min r n) n) ≤ _; rw [e]; exact Nat.zero_le _
  · show 0 = 0 + countBusy _ (mkTagSlots (min r n) n); rw [e]
  · show 0 = 0 + countBusy _ (mkTagSlots (min r n) n); rw [e]
theorem c9 (s : TagPoolState) (h : ValidTagPool s) : countBusy true (stepTagPool s .allocNormalTag).slots = countBusy true s.slots := by
  simp only [stepTagPool]; split
  · split
    · rename_i t f; exact (fr s h _ _ f).2
    · rfl
  · rfl
theorem c11 (s : TagPoolState) (h : ValidTagPool s) : countBusy false (stepTagPool s .allocReservedTag).slots = countBusy false s.slots := by
  simp only [stepTagPool]; split
  · rename_i t f; exact (fr s h _ _ f).2
  · rfl
--nohint cb
--nohint sl
--nohint sm
--nohint sn
--nohint sc
--nohint br
--nohint ff
--nohint ft
--nohint k1
--nohint k2
--nohint fr
--nohint gen
--nohint ca
--nohint cr
--nohint nx
--nohint mk
--nohint ini
--nohint c9
--nohint c11



theorem run_ok (ops : List TagOp) : ∀ s, ValidTagPool s → ValidTagPool (runTagPool s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b ops; exact run_ok ops _ (ini a b)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | rfl | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | rfl | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | rfl | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | rfl | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | rfl | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | rfl | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | rfl | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagPool]) <;> (repeat' split) <;> first | rfl | grind [mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]))
  · exact c9 _ (by assumption)
  · grind [ValidTagPool, stepTagPool, mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]
  · exact c11 _ (by assumption)
  · grind [ValidTagPool, stepTagPool, mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]
  · grind [ValidTagPool, stepTagPool, mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]
  · grind [ValidTagPool, stepTagPool, mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]
  · grind [ValidTagPool, stepTagPool, mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]
  · grind [ValidTagPool, stepTagPool, mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]
  · grind [ValidTagPool, stepTagPool, mkTagSlots, findFreeSlot, findTagSlot, setTagBusy, countBusy, countReserved, NoDupTag, findTagSlot_mem, findTagSlot_none, findTagSlot_isNone, findTagSlot_uniq, countReserved_findTagSlot_le, countReserved_append, NoDupTag_append, setTagBusy_len_le, setTagBusy_len_eq, countReserved_setTagBusy_eq, countReserved_setTagBusy_le, setTagBusy_key, NoDupTag_setTagBusy_p, NoDupTag_cat_tag, findTagSlot_gs, findTagSlot_gn, countBusy_app_add, countReserved_app_add, countBusy_findTagSlot_ge, NoDupTag_ap_id, NoDupTag_setTagBusy_id, countBusy_findTagSlot_fle, countReserved_findTagSlot_fle, setTagBusy_yw, setTagBusy_findTagSlot_fs, setTagBusy_findTagSlot_fo, setTagBusy_NoDupTag_yk, findTagSlot_pk, NoDupTag_tail_sq, NoDupTag_dropLast_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
