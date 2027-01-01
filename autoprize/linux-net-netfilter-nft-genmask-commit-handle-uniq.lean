/-
  AutoPrize (autoprize.org), problem linux-net-netfilter-nft-genmask-commit-handle-uniq
  Accepted 2026-12-31, proof id 61174, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findRule_mem (k : Nat) (l : List NftRule) (e : NftRule) (h : findRule k l = some e) : e ∈ l ∧ e.handle = k := by
  induction l <;> first | grind [findRule] | grind (splits := 20) [findRule, Option.isSome]
theorem findRule_none (k : Nat) (l : List NftRule) (h : findRule k l = none) : ∀ e ∈ l, e.handle ≠ k := by
  induction l <;> first | grind [findRule] | grind (splits := 20) [findRule, Option.isSome]
theorem findRule_isNone (k : Nat) (l : List NftRule) (h : (findRule k l).isSome = false) : findRule k l = none := by
  induction l <;> first | grind [findRule, Option.isSome] | grind (splits := 20) [findRule, Option.isSome, Option.isSome]
theorem modRule_mem (k : Nat) (fn : NftRule → NftRule) (l : List NftRule) (x : NftRule) (h : x ∈ modRule k fn l) : x ∈ l ∨ ∃ e, findRule k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findRule, modRule] | grind (splits := 20) [findRule, modRule, Option.isSome]
theorem modRule_same (k : Nat) (fn : NftRule → NftRule) (l : List NftRule) (hf : ∀ e, (fn e).handle = e.handle) : findRule k (modRule k fn l) = (findRule k l).map fn := by
  induction l <;> first | grind [findRule, modRule] | grind (splits := 20) [findRule, modRule, Option.isSome]
theorem modRule_other (k j : Nat) (fn : NftRule → NftRule) (l : List NftRule) (hf : ∀ e, (fn e).handle = e.handle) (h : j ≠ k) : findRule j (modRule k fn l) = findRule j l := by
  induction l <;> first | grind [findRule, modRule] | grind (splits := 20) [findRule, modRule, Option.isSome]
theorem modRule_length (k : Nat) (fn : NftRule → NftRule) (l : List NftRule) : (modRule k fn l).length = l.length := by
  induction l <;> first | grind [modRule] | grind (splits := 20) [modRule, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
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
theorem NoDupNat_handle_ap_id (a : NftRule) (l : List NftRule) (h : NoDupNat (l.map (·.handle))) (h2 : ∀ x ∈ l, x.handle ≠ a.handle) : NoDupNat ((l ++ [a]).map (·.handle)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_NftRule_handle_uq_hh (l : List NftRule) (hn : NoDupNat (l.map (·.handle))) (x y : NftRule) (hx : x ∈ l) (hy : y ∈ l) (e : x.handle = y.handle) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_NftRule_handle_ax_hh (l : List NftRule) (a : NftRule) (hn : NoDupNat (l.map (·.handle))) (h : ∀ y ∈ l, y.handle ≠ a.handle) : NoDupNat ((l ++ [a]).map (·.handle)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem modRule_yw (h0 : Nat) (f0 : NftRule → NftRule) (l : List NftRule) (x : NftRule) (h : x ∈ modRule h0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.handle = h0 ∧ x = f0 y := by
  induction l with
  | nil => simp [modRule] at h
  | cons a0 t ih => simp only [modRule] at h; grind
theorem modRule_yz_hh (h0 : Nat) (f0 : NftRule → NftRule) (l : List NftRule) (h : ∀ y ∈ l, y.handle ≠ h0) : modRule h0 f0 l = l := by
  induction l with
  | nil => simp [modRule]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [modRule, *]
theorem modRule_handle_yk_hh (h0 : Nat) (f0 : NftRule → NftRule) (l : List NftRule) (hf : ∀ y, (f0 y).handle = y.handle) (hn : (l.map (·.handle)).Nodup) (x : NftRule) (h : x ∈ modRule h0 f0 l) : (x ∈ l ∧ x.handle ≠ h0) ∨ ∃ y ∈ l, y.handle = h0 ∧ x = f0 y := by
  induction l with
  | nil => simp [modRule] at h
  | cons a0 t ih => have hz := modRule_yz_hh h0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [modRule] at h; grind
theorem modRule_findRule_fs (h0 : Nat) (f0 : NftRule → NftRule) (l : List NftRule) (hf : ∀ y, (f0 y).handle = y.handle) : findRule h0 (modRule h0 f0 l) = (findRule h0 l).map f0 := by
  induction l with
  | nil => simp [modRule, findRule]
  | cons a0 t ih => by_cases c : a0.handle = h0 <;> simp [modRule, findRule, c, hf, ih]
theorem modRule_findRule_fo (h0 : Nat) (f0 : NftRule → NftRule) (l : List NftRule) (j : Nat) (hf : ∀ y, (f0 y).handle = y.handle) (hj : j ≠ h0) : findRule j (modRule h0 f0 l) = findRule j l := by
  induction l with
  | nil => simp [modRule, findRule]
  | cons a0 t ih => by_cases c : a0.handle = h0 <;> by_cases c2 : a0.handle = j <;> first | (simp [modRule, findRule, c, c2, hf, ih]; done) | (simp [modRule, findRule, c, c2, hf, ih] <;> simp_all; done) | grind [modRule, findRule]
theorem modRule_NoDupNat_yi_hh (h0 : Nat) (f0 : NftRule → NftRule) (l : List NftRule) (y : NftRule) (hn : NoDupNat (l.map (·.handle))) (h : y ∈ l) : (y ∈ modRule h0 f0 l ∧ y.handle ≠ h0) ∨ (f0 y ∈ modRule h0 f0 l ∧ y.handle = h0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := modRule_yz_hh h0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.handle = h0
      · exact Or.inr ⟨by simp [modRule, c], c⟩
      · exact Or.inl ⟨by simp [modRule, c], c⟩
    · by_cases c : a0.handle = h0
      · have e : y.handle ≠ h0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [modRule, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [modRule, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [modRule, c, q.1], q.2⟩
grind_pattern modRule_NoDupNat_yi_hh => modRule h0 f0 l, y ∈ l
theorem modRule_NoDupNat_ye_hh (h0 : Nat) (f0 : NftRule → NftRule) (l : List NftRule) (e x : NftRule) (hf : ∀ y, (f0 y).handle = y.handle) (hn : NoDupNat (l.map (·.handle))) (hm : e ∈ l) (hk : e.handle = h0) (h : x ∈ modRule h0 f0 l) : (x ∈ l ∧ x.handle ≠ h0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases modRule_handle_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_NftRule_handle_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern modRule_NoDupNat_ye_hh => x ∈ modRule h0 f0 l, e ∈ l
theorem modRule_NoDupNat_yk (h0 : Nat) (f0 : NftRule → NftRule) (l : List NftRule) (hf : ∀ y, (f0 y).handle = y.handle) (hn : NoDupNat (l.map (·.handle))) (x : NftRule) (h : x ∈ modRule h0 f0 l) : (x ∈ l ∧ x.handle ≠ h0) ∨ ∃ y ∈ l, y.handle = h0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact modRule_handle_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findRule_pk_hh (h0 : Nat) (l : List NftRule) (e : NftRule) (h : findRule h0 l = some e) : e ∈ l ∧ (e.handle == h0) := by
  induction l generalizing e with
  | nil => simp [findRule] at h
  | cons a0 t ih => first | grind [findRule] | (simp only [findRule] at h; (repeat' split at h) <;> grind)
grind_pattern findRule_pk_hh => findRule h0 l, some e
theorem findRule_pk (h0 : Nat) (l : List NftRule) (e : NftRule) (h : findRule h0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findRule] at h
  | cons a0 t ih => first | grind [findRule] | (simp only [findRule] at h; (repeat' split at h) <;> grind)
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
theorem fr (i : Nat) (l : List NftRule) (r : NftRule) (h : findRule i l = some r) : r ∈ l ∧ ∀ (f : NftRule → NftRule) (_ : ∀ x, (f x).handle = x.handle), (modRule i f l).map (·.handle) = l.map (·.handle) ∧ ∀ x ∈ modRule i f l, x ∈ l ∨ x = f r := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findRule] at h; split at h
    · rename_i z; cases h; refine ⟨by simp, fun f g => ?_⟩; simp only [modRule]; rw [if_pos z]; refine ⟨by simp only [List.map_cons, g], fun x m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · exact Or.inr m
      · exact Or.inl (List.mem_cons_of_mem _ m)
    · rename_i z; obtain ⟨a1, a2⟩ := ih h; refine ⟨List.mem_cons_of_mem _ a1, fun f g => ?_⟩; simp only [modRule]; rw [if_neg z]; refine ⟨by simp only [List.map_cons, (a2 f g).1], fun x m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; exact Or.inl (by simp)
      · exact ((a2 f g).2 x m).imp (List.mem_cons_of_mem _) id
theorem kp (p : NftRule → Bool) (l : List NftRule) (n : Nat) (h : NoDupNat (l.map (·.handle))) (g : ∀ r ∈ l, 1 ≤ r.handle ∧ r.handle < n) : NoDupNat (((l.filter p).map (fun r => { r with visGen0 := true, visGen1 := true })).map (·.handle)) ∧ ∀ r ∈ (l.filter p).map (fun r => { r with visGen0 := true, visGen1 := true }), 1 ≤ r.handle ∧ r.handle < n ∧ r.visGen0 = true ∧ r.visGen1 = true := by
  refine ⟨?_, fun r m => ?_⟩
  · rw [List.map_map]; exact ns _ _ h (List.filter_sublist.map _)
  · obtain ⟨x, m, q⟩ := List.mem_map.1 m; have := g x (List.mem_filter.1 m).1; rw [← q]; exact ⟨this.1, this.2, rfl, rfl⟩
theorem st (s : NftState) (o : NftOp) (h : ValidNft s) (N1 : 1 ≤ s.nextHandle) : ValidNft (stepNft s o) := by
  have ⟨h1, h2, h3⟩ := h; have h2' : ∀ r ∈ s.rules, 1 ≤ r.handle ∧ r.handle < s.nextHandle := fun r m => ⟨(h2 r m).1, (h2 r m).2.1⟩
  cases o with
  | commit => obtain ⟨a, b⟩ := kp (fun r => isVisIn (!s.gencursor) r) _ _ h1 h2'; exact ⟨a, fun r m => ⟨(b r m).1, (b r m).2.1, Or.inl (b r m).2.2.1⟩, fun _ r m => (b r m).2.2⟩
  | abort => obtain ⟨a, b⟩ := kp (fun r => isVisIn s.gencursor r) _ _ h1 h2'; exact ⟨a, fun r m => ⟨(b r m).1, (b r m).2.1, Or.inl (b r m).2.2.1⟩, fun _ r m => (b r m).2.2⟩
  | stageAddRule c t =>
    refine ⟨?_, fun r m => ?_, fun e => (by cases e)⟩
    · simp only [stepNft]; rw [List.map_append]; refine na _ _ h1 fun m => ?_; obtain ⟨x, m, q⟩ := List.mem_map.1 m; have := (h2' x m).2; dsimp only at q; omega
    · rcases List.mem_append.1 m with m | m
      · have := h2 r m; exact ⟨this.1, Nat.lt_succ_of_lt this.2.1, this.2.2⟩
      · rw [List.mem_singleton.1 m]; exact ⟨N1, Nat.lt_succ_self _, by cases s.gencursor <;> simp⟩
  | stageDelRule i =>
    simp only [stepNft]; split
    · exact h
    · rename_i r e; split
      · rename_i z; obtain ⟨a, b⟩ := fr _ _ _ e; obtain ⟨b1, b2⟩ := b (setVisIn (!s.gencursor) false) (fun x => by unfold setVisIn; split <;> rfl)
        refine ⟨by dsimp only; rw [b1]; exact h1, fun x m => ?_, fun e => (by cases e)⟩
        rcases b2 x m with q | q
        · exact h2 x q
        · have w := h2 r a; rw [q]; revert z; cases s.gencursor <;> simp only [isActiveCur, isActiveNext, isVisIn, setVisIn, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, Bool.and_eq_true] <;> intro z
          · exact ⟨w.1, w.2.1, Or.inl z.1⟩
          · exact ⟨w.1, w.2.1, Or.inr z.1⟩
      · exact h
theorem sn (s : NftState) (o : NftOp) (h : 1 ≤ s.nextHandle) : 1 ≤ (stepNft s o).nextHandle := by
  cases o with
  | commit => exact h
  | abort => exact h
  | stageAddRule c t => exact Nat.le_succ_of_le h
  | stageDelRule i => simp only [stepNft]; split
                      · exact h
                      · split <;> exact h
theorem V (ops : List NftOp) (s : NftState) (h : ValidNft s) (N : 1 ≤ s.nextHandle) : ValidNft (runNft s ops) := by
  induction ops generalizing s with
  | nil => exact h
  | cons o r ih => exact ih _ (st s o h N) (sn s o N)
--nostep
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint fr
--nohint kp
--nohint st
--nohint sn
--nohint V



theorem run_ok (ops : List NftOp) (s : NftState) (h : ValidNft s) (hf : False) : ValidNft (runNft s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact V _ _ ⟨trivial, fun r m => (by cases m), fun _ r m => (by cases m)⟩ (Nat.le_refl _)
  · grind [ValidNft, stepNft, NoDupNat, isVisIn, isActiveCur, isActiveNext, setVisIn, findRule, modRule, visibleCur, visibleNext, findRule_mem, findRule_none, findRule_isNone, modRule_mem, modRule_same, modRule_other, modRule_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_handle_ap_id, modRule_yw, modRule_findRule_fs, modRule_findRule_fo, modRule_NoDupNat_yk, findRule_pk]
  · grind [ValidNft, stepNft, NoDupNat, isVisIn, isActiveCur, isActiveNext, setVisIn, findRule, modRule, visibleCur, visibleNext, findRule_mem, findRule_none, findRule_isNone, modRule_mem, modRule_same, modRule_other, modRule_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_handle_ap_id, modRule_yw, modRule_findRule_fs, modRule_findRule_fo, modRule_NoDupNat_yk, findRule_pk]
  · rfl
  · rfl
  · (rename_i s h; (skip) <;> simp_all [ValidNft, stepNft, Option.isSome, NoDupNat, isVisIn, isActiveCur, isActiveNext, setVisIn, findRule, modRule, visibleCur, visibleNext, findRule_mem, findRule_none, findRule_isNone, modRule_mem, modRule_same, modRule_other, modRule_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_handle_ap_id, modRule_yw, modRule_findRule_fs, modRule_findRule_fo, modRule_NoDupNat_yk, findRule_pk] <;> grind [NoDupNat, isVisIn, isActiveCur, isActiveNext, setVisIn, findRule, modRule, visibleCur, visibleNext, findRule_mem, findRule_none, findRule_isNone, modRule_mem, modRule_same, modRule_other, modRule_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_handle_ap_id, modRule_yw, modRule_findRule_fs, modRule_findRule_fo, modRule_NoDupNat_yk, findRule_pk])
  · grind [ValidNft, stepNft, NoDupNat, isVisIn, isActiveCur, isActiveNext, setVisIn, findRule, modRule, visibleCur, visibleNext, findRule_mem, findRule_none, findRule_isNone, modRule_mem, modRule_same, modRule_other, modRule_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_handle_ap_id, modRule_yw, modRule_findRule_fs, modRule_findRule_fo, modRule_NoDupNat_yk, findRule_pk]
  · grind [ValidNft, stepNft, NoDupNat, isVisIn, isActiveCur, isActiveNext, setVisIn, findRule, modRule, visibleCur, visibleNext, findRule_mem, findRule_none, findRule_isNone, modRule_mem, modRule_same, modRule_other, modRule_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_handle_ap_id, modRule_yw, modRule_findRule_fs, modRule_findRule_fo, modRule_NoDupNat_yk, findRule_pk]
  · rfl
  · rfl
  · (rename_i s h; (skip) <;> simp_all [ValidNft, stepNft, Option.isSome, NoDupNat, isVisIn, isActiveCur, isActiveNext, setVisIn, findRule, modRule, visibleCur, visibleNext, findRule_mem, findRule_none, findRule_isNone, modRule_mem, modRule_same, modRule_other, modRule_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_handle_ap_id, modRule_yw, modRule_findRule_fs, modRule_findRule_fo, modRule_NoDupNat_yk, findRule_pk] <;> grind [NoDupNat, isVisIn, isActiveCur, isActiveNext, setVisIn, findRule, modRule, visibleCur, visibleNext, findRule_mem, findRule_none, findRule_isNone, modRule_mem, modRule_same, modRule_other, modRule_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_handle_ap_id, modRule_yw, modRule_findRule_fs, modRule_findRule_fo, modRule_NoDupNat_yk, findRule_pk])
  · (rename_i s h; (skip) <;> simp_all [ValidNft, stepNft, Option.isSome, NoDupNat, isVisIn, isActiveCur, isActiveNext, setVisIn, findRule, modRule, visibleCur, visibleNext, findRule_mem, findRule_none, findRule_isNone, modRule_mem, modRule_same, modRule_other, modRule_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_handle_ap_id, modRule_yw, modRule_findRule_fs, modRule_findRule_fo, modRule_NoDupNat_yk, findRule_pk] <;> grind [NoDupNat, isVisIn, isActiveCur, isActiveNext, setVisIn, findRule, modRule, visibleCur, visibleNext, findRule_mem, findRule_none, findRule_isNone, modRule_mem, modRule_same, modRule_other, modRule_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_handle_ap_id, modRule_yw, modRule_findRule_fs, modRule_findRule_fo, modRule_NoDupNat_yk, findRule_pk])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
