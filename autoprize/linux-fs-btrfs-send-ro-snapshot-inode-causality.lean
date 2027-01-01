/-
  AutoPrize (autoprize.org), problem linux-fs-btrfs-send-ro-snapshot-inode-causality
  Accepted 2026-12-31, proof id 61250, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSubvol_mem (k : Nat) (l : List BtrfsSubvol) (e : BtrfsSubvol) (h : findSubvol k l = some e) : e ∈ l ∧ e.rootId = k := by
  induction l <;> first | grind [findSubvol] | grind (splits := 20) [findSubvol, Option.isSome]
theorem findSubvol_none (k : Nat) (l : List BtrfsSubvol) (h : findSubvol k l = none) : ∀ e ∈ l, e.rootId ≠ k := by
  induction l <;> first | grind [findSubvol] | grind (splits := 20) [findSubvol, Option.isSome]
theorem findSubvol_isNone (k : Nat) (l : List BtrfsSubvol) (h : (findSubvol k l).isSome = false) : findSubvol k l = none := by
  induction l <;> first | grind [findSubvol, Option.isSome] | grind (splits := 20) [findSubvol, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateSubvol_len_le (rid : Nat) (fn : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) : (updateSubvol rid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateSubvol] | grind (splits := 20) [updateSubvol, Option.isSome]
theorem updateSubvol_len_eq (rid : Nat) (fn : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) : (updateSubvol rid fn l).length = l.length := by
  induction l <;> first | grind [updateSubvol] | grind (splits := 20) [updateSubvol, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findSubvol_gs (rid : Nat) (l : List BtrfsSubvol) (x : BtrfsSubvol) (h : findSubvol rid l = some x) : x ∈ l ∧ (x.rootId == rid) := by
  induction l <;> first | grind [findSubvol] | grind (splits := 20) [findSubvol, Option.isSome]
theorem findSubvol_gn (rid : Nat) (l : List BtrfsSubvol) (h : findSubvol rid l = none) : ∀ x ∈ l, ¬(x.rootId == rid) := by
  induction l <;> first | grind [findSubvol] | grind (splits := 20) [findSubvol, Option.isSome]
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
theorem NoDupNat_rootId_ap_id (a : BtrfsSubvol) (l : List BtrfsSubvol) (h : NoDupNat (l.map (·.rootId))) (h2 : ∀ x ∈ l, x.rootId ≠ a.rootId) : NoDupNat ((l ++ [a]).map (·.rootId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateSubvol_rootId_s_hh (rid : Nat) (fn : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (hf_fn : ∀ x, (fn x).rootId = x.rootId) : ((updateSubvol rid fn l).map (·.rootId)).Sublist (l.map (·.rootId)) := by
  induction l with
  | nil => simp [updateSubvol]
  | cons a0 t ih =>
    simp only [updateSubvol, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_rootId_updateSubvol_id (rid : Nat) (fn : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (hf_fn : ∀ x, (fn x).rootId = x.rootId) (h : NoDupNat (l.map (·.rootId))) : NoDupNat ((updateSubvol rid fn l).map (·.rootId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateSubvol_rootId_s_hh rid fn l hf_fn)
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
theorem NoDupNat_BtrfsSubvol_rootId_uq_hh (l : List BtrfsSubvol) (hn : NoDupNat (l.map (·.rootId))) (x y : BtrfsSubvol) (hx : x ∈ l) (hy : y ∈ l) (e : x.rootId = y.rootId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BtrfsSubvol_rootId_ax_hh (l : List BtrfsSubvol) (a : BtrfsSubvol) (hn : NoDupNat (l.map (·.rootId))) (h : ∀ y ∈ l, y.rootId ≠ a.rootId) : NoDupNat ((l ++ [a]).map (·.rootId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateSubvol_yw (rid0 : Nat) (fn0 : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (x : BtrfsSubvol) (h : x ∈ updateSubvol rid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.rootId = rid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateSubvol] at h
  | cons a0 t ih => simp only [updateSubvol] at h; grind
theorem updateSubvol_yz_hh (rid0 : Nat) (fn0 : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (h : ∀ y ∈ l, y.rootId ≠ rid0) : updateSubvol rid0 fn0 l = l := by
  induction l with
  | nil => simp [updateSubvol]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateSubvol, *]
theorem updateSubvol_rootId_yk_hh (rid0 : Nat) (fn0 : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (hf : ∀ y, (fn0 y).rootId = y.rootId) (hn : (l.map (·.rootId)).Nodup) (x : BtrfsSubvol) (h : x ∈ updateSubvol rid0 fn0 l) : (x ∈ l ∧ x.rootId ≠ rid0) ∨ ∃ y ∈ l, y.rootId = rid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateSubvol] at h
  | cons a0 t ih => have hz := updateSubvol_yz_hh rid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateSubvol] at h; grind
theorem updateSubvol_findSubvol_fs (rid0 : Nat) (fn0 : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (hf : ∀ y, (fn0 y).rootId = y.rootId) : findSubvol rid0 (updateSubvol rid0 fn0 l) = (findSubvol rid0 l).map fn0 := by
  induction l with
  | nil => simp [updateSubvol, findSubvol]
  | cons a0 t ih => by_cases c : a0.rootId = rid0 <;> simp [updateSubvol, findSubvol, c, hf, ih]
theorem updateSubvol_findSubvol_fo (rid0 : Nat) (fn0 : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (j : Nat) (hf : ∀ y, (fn0 y).rootId = y.rootId) (hj : j ≠ rid0) : findSubvol j (updateSubvol rid0 fn0 l) = findSubvol j l := by
  induction l with
  | nil => simp [updateSubvol, findSubvol]
  | cons a0 t ih => by_cases c : a0.rootId = rid0 <;> by_cases c2 : a0.rootId = j <;> first | (simp [updateSubvol, findSubvol, c, c2, hf, ih]; done) | (simp [updateSubvol, findSubvol, c, c2, hf, ih] <;> simp_all; done) | grind [updateSubvol, findSubvol]
theorem updateSubvol_NoDupNat_yi_hh (rid0 : Nat) (fn0 : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (y : BtrfsSubvol) (hn : NoDupNat (l.map (·.rootId))) (h : y ∈ l) : (y ∈ updateSubvol rid0 fn0 l ∧ y.rootId ≠ rid0) ∨ (fn0 y ∈ updateSubvol rid0 fn0 l ∧ y.rootId = rid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateSubvol_yz_hh rid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.rootId = rid0
      · exact Or.inr ⟨by simp [updateSubvol, c], c⟩
      · exact Or.inl ⟨by simp [updateSubvol, c], c⟩
    · by_cases c : a0.rootId = rid0
      · have e : y.rootId ≠ rid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateSubvol, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateSubvol, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateSubvol, c, q.1], q.2⟩
grind_pattern updateSubvol_NoDupNat_yi_hh => updateSubvol rid0 fn0 l, y ∈ l
theorem updateSubvol_NoDupNat_ye_hh (rid0 : Nat) (fn0 : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (e x : BtrfsSubvol) (hf : ∀ y, (fn0 y).rootId = y.rootId) (hn : NoDupNat (l.map (·.rootId))) (hm : e ∈ l) (hk : e.rootId = rid0) (h : x ∈ updateSubvol rid0 fn0 l) : (x ∈ l ∧ x.rootId ≠ rid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateSubvol_rootId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_BtrfsSubvol_rootId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateSubvol_NoDupNat_ye_hh => x ∈ updateSubvol rid0 fn0 l, e ∈ l
theorem updateSubvol_NoDupNat_yk (rid0 : Nat) (fn0 : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (hf : ∀ y, (fn0 y).rootId = y.rootId) (hn : NoDupNat (l.map (·.rootId))) (x : BtrfsSubvol) (h : x ∈ updateSubvol rid0 fn0 l) : (x ∈ l ∧ x.rootId ≠ rid0) ∨ ∃ y ∈ l, y.rootId = rid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateSubvol_rootId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findSubvol_pk_hh (rid0 : Nat) (l : List BtrfsSubvol) (e : BtrfsSubvol) (h : findSubvol rid0 l = some e) : e ∈ l ∧ (e.rootId == rid0) := by
  induction l generalizing e with
  | nil => simp [findSubvol] at h
  | cons a0 t ih => first | grind [findSubvol] | (simp only [findSubvol] at h; (repeat' split at h) <;> grind)
grind_pattern findSubvol_pk_hh => findSubvol rid0 l, some e
theorem findSubvol_pk (rid0 : Nat) (l : List BtrfsSubvol) (e : BtrfsSubvol) (h : findSubvol rid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSubvol] at h
  | cons a0 t ih => first | grind [findSubvol] | (simp only [findSubvol] at h; (repeat' split at h) <;> grind)
theorem updateSubvol_mp_hh (rid0 : Nat) (fn0 : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) : updateSubvol rid0 fn0 l = l.map (fun y => (if y.rootId == rid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateSubvol, List.map_cons, ih]
theorem updateSubvol_mp_e_hh (rid0 : Nat) (fn0 : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (x : BtrfsSubvol) (h : x ∈ updateSubvol rid0 fn0 l) : ∃ y ∈ l, x = (if y.rootId == rid0 then fn0 y else y) := by
  rw [updateSubvol_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateSubvol_mp_e_hh => x ∈ updateSubvol rid0 fn0 l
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
def cn (g : BtrfsSubvol → Nat) : List BtrfsSubvol → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : BtrfsSubvol → Nat) (l : List BtrfsSubvol) (x : BtrfsSubvol) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (h : i ∉ l.map (·.rootId)) : updateSubvol i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateSubvol]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) (p : BtrfsSubvol) (h : findSubvol i l = some p) (n : NoDupNat (l.map (·.rootId))) (hk : (f p).rootId = p.rootId) : (p ∈ l ∧ p.rootId = i) ∧ (updateSubvol i f l).map (·.rootId) = l.map (·.rootId) ∧ (∀ x ∈ updateSubvol i f l, x = f p ∨ (x ∈ l ∧ x.rootId ≠ i)) ∧ (∀ g : BtrfsSubvol → Nat, cn g (updateSubvol i f l) + g p = cn g l + g (f p)) ∧ findSubvol i (updateSubvol i f l) = some (f p) ∧ f p ∈ updateSubvol i f l ∧ ∀ y ∈ l, y.rootId ≠ i → y ∈ updateSubvol i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findSubvol] at h; simp only [updateSubvol]; split at h
    · rename_i z; cases h; have z' : p.rootId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findSubvol]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.rootId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findSubvol]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List BtrfsSubvol) (h : NoDupNat (l.map (·.rootId))) (d : BtrfsSubvol) (m : d ∈ l) : findSubvol d.rootId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findSubvol]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def UU (i : Nat) (f : BtrfsSubvol → BtrfsSubvol) (x : BtrfsSubvol) : BtrfsSubvol := if x.rootId == i then f x else x
theorem um (i : Nat) (f : BtrfsSubvol → BtrfsSubvol) (l : List BtrfsSubvol) : updateSubvol i f l = l.map (UU i f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateSubvol, List.map_cons, ih, UU]
def W (e : SendSession) (r : Nat) : Nat := if e.active = true then (if r = e.sendRootId then 1 else 0) + (if r = e.parentRootId then 1 else 0) else 0
def L (e : SendSession) (l : List BtrfsSubvol) : Prop := NoDupNat (l.map (·.rootId)) ∧ ∀ x ∈ l, (x.sendInProgress > 0 → x.readOnly = true) ∧ x.sendInProgress = W e x.rootId
def S (e : SendSession) (ks : List Nat) : Prop := (e.active = true → e.ended = false ∧ e.sendRootId ≠ e.parentRootId ∧ SendCmd.cmdEnd ∉ e.stream ∧ e.sendRootId ∈ ks ∧ e.parentRootId ∈ ks ∧ ∀ r, StreamInoCausal e.lastIno e.emittedInos r → StreamInoCausal 0 [] (e.stream ++ r)) ∧ StreamInoCausal 0 [] e.stream
def K (s : BtrfsSendState) : Prop := L s.session s.subvols ∧ S s.session (s.subvols.map (·.rootId))
theorem kv (s : BtrfsSendState) (h : K s) : ValidBtrfsSend s := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨h1, fun x m => (h2 x m).1, h4, fun a => ?_, fun a x m => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, -⟩ := h3 a
    have T : ∀ r, r ∈ s.subvols.map (·.rootId) → (r = s.session.sendRootId ∨ r = s.session.parentRootId) → ∃ sv ∈ s.subvols, sv.rootId = r ∧ sv.readOnly = true ∧ sv.sendInProgress > 0 := fun r m q => by
      obtain ⟨x, m, e⟩ := List.mem_map.1 m; obtain ⟨x1, x2⟩ := h2 x m
      have : x.sendInProgress > 0 := by rw [x2, W, if_pos a, e]; rcases q with q | q <;> simp [q] <;> omega
      exact ⟨x, m, e, x1 this, this⟩
    exact ⟨a1, a2, a3, T _ a4 (Or.inl rfl), T _ a5 (Or.inr rfl)⟩
  · rw [(h2 x m).2, W, if_neg (by simp [a])]
theorem mk (l : List BtrfsSubvol) (g : BtrfsSubvol → BtrfsSubvol) (h : ∀ x, (g x).rootId = x.rootId) : (l.map g).map (·.rootId) = l.map (·.rootId) := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => h x
theorem uk (i : Nat) (f : BtrfsSubvol → BtrfsSubvol) (h : ∀ x, (f x).rootId = x.rootId) (x : BtrfsSubvol) : (UU i f x).rootId = x.rootId := by
  unfold UU; split
  · exact h x
  · rfl
theorem k1 (s : BtrfsSendState) (h : K s) (i : Nat) (p : BtrfsSubvol) (e : findSubvol i s.subvols = some p) (f : BtrfsSubvol → BtrfsSubvol) (h1 : (f p).rootId = p.rootId) (h2 : (f p).sendInProgress = p.sendInProgress) (h3 : p.sendInProgress > 0 → (f p).readOnly = true) (a b c : Nat) : K ⟨updateSubvol i f s.subvols, s.session, a, b, c⟩ := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := h; obtain ⟨⟨b1, b0⟩, b2, b3, -⟩ := ku i f _ p e a1 h1
  refine ⟨⟨by rw [b2]; exact a1, fun x m => ?_⟩, by (try dsimp only); rw [b2]; exact a3⟩
  rcases b3 x m with q | q
  · rw [q, h1, h2]; exact ⟨h3, (a2 p b1).2⟩
  · exact a2 x q.1
theorem k2 (s : BtrfsSendState) (h : K s) (i j : Nat) (f : BtrfsSubvol → BtrfsSubvol) (e : SendSession) (hf : ∀ x, (f x).rootId = x.rootId ∧ (f x).readOnly = x.readOnly) (hs : S e (s.subvols.map (·.rootId))) (hl : ∀ x ∈ s.subvols, ((UU j f (UU i f x)).sendInProgress > 0 → x.readOnly = true) ∧ (UU j f (UU i f x)).sendInProgress = W e x.rootId) (a b c : Nat) : K ⟨updateSubvol j f (updateSubvol i f s.subvols), e, a, b, c⟩ := by
  have E : ∀ x, (UU j f (UU i f x)).rootId = x.rootId := fun x => (uk j f (fun x => (hf x).1) _).trans (uk i f (fun x => (hf x).1) x)
  have R : ∀ x, (UU j f (UU i f x)).readOnly = x.readOnly := fun x => by
    have : ∀ i x, (UU i f x).readOnly = x.readOnly := fun i x => by
      unfold UU; split
      · exact (hf x).2
      · rfl
    rw [this, this]
  have M : (updateSubvol j f (updateSubvol i f s.subvols)).map (·.rootId) = s.subvols.map (·.rootId) := by
    rw [um, um, mk _ _ (uk j f fun x => (hf x).1), mk _ _ (uk i f fun x => (hf x).1)]
  refine ⟨⟨by (try dsimp only); rw [M]; exact h.1.1, fun x m => ?_⟩, by (try dsimp only); rw [M]; exact hs⟩
  (try dsimp only at m); rw [um, um, List.map_map] at m; obtain ⟨y, m, q⟩ := List.mem_map.1 m; have q : UU j f (UU i f y) = x := q
  rw [← q, E, R]; exact hl y m
theorem sk (s : BtrfsSendState) (o : BtrfsSendOp) (h : K s) : K (stepBtrfsSend s o) := by
  have ⟨⟨h1, h2⟩, h3, h4⟩ := h
  cases o with
  | setReadOnly i r =>
    simp only [stepBtrfsSend]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; refine k1 s h i p e _ (by rfl) (by rfl) (fun k => ?_) _ _ _
        cases r with
        | true => rfl
        | false => exact absurd (by simpa using k) z
  | mutateSubvol i =>
    simp only [stepBtrfsSend]; split
    · exact h
    · rename_i p e; split
      · exact h
      · exact k1 s h i p e _ (by rfl) (by rfl) (fun k => (h2 p (ku i id _ p e h1 rfl).1.1).1 k) _ _ _
  | beginSend i j =>
    simp only [stepBtrfsSend]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; split
      · rename_i p q e1 e2; split
        · exact h
        · rename_i y; have y : p.readOnly = true ∧ q.readOnly = true := by simpa using y
          have g1 := (ku i id _ p e1 h1 rfl).1; have g2 := (ku j id _ q e2 h1 rfl).1
          refine k2 s h i j _ _ (fun x => (by exact ⟨rfl, rfl⟩)) (by exact ⟨fun _ => ⟨rfl, z.2, by simp, List.mem_map.2 ⟨p, g1.1, g1.2⟩, List.mem_map.2 ⟨q, g2.1, g2.2⟩, fun r k => k⟩, trivial⟩) (fun x m => ?_) _ _ _
          have x0 := (h2 x m).2; rw [W, if_neg z.1] at x0; have F := mf _ h1 x m
          by_cases c1 : x.rootId = i
          · have : x = p := by rw [c1, e1] at F; cases F; rfl
            have c2 : x.rootId ≠ j := by rw [c1]; exact z.2
            refine ⟨fun _ => by rw [this]; exact y.1, ?_⟩; have c3 : i ≠ j := z.2; simp [UU, W, c1, c3, x0]
          · by_cases c2 : x.rootId = j
            · have : x = q := by rw [c2, e2] at F; cases F; rfl
              refine ⟨fun _ => by rw [this]; exact y.2, ?_⟩; have c3 : ¬ j = i := fun k => z.2 k.symm; simp [UU, W, c2, c3, x0]
            · exact ⟨fun k => absurd k (by simp [UU, c1, c2, x0]), by simp [UU, W, c1, c2, x0]⟩
      · exact h
  | emitMkInode i =>
    simp only [stepBtrfsSend]; split
    · exact h
    · rename_i z; have z : s.session.active = true ∧ s.session.ended = false := by simpa using z
      split
      · exact h
      · rename_i y; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 z.1
        exact ⟨⟨h1, h2⟩, fun _ => ⟨a1, a2, by simpa using a3, a4, a5, fun r k => by rw [List.append_assoc]; exact a6 _ ⟨Nat.lt_of_not_le y, k⟩⟩, a6 _ ⟨Nat.lt_of_not_le y, trivial⟩⟩
  | emitWriteInode i b =>
    simp only [stepBtrfsSend]; split
    · exact h
    · rename_i z; have z : (s.session.active = true ∧ s.session.ended = false) ∧ b ≠ 0 := by simpa using z
      split
      · exact h
      · rename_i y; have y : i ∈ s.session.emittedInos ∧ i = s.session.lastIno := by simpa using y
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 z.1.1; have b0 := Nat.pos_of_ne_zero z.2
        exact ⟨⟨h1, h2⟩, fun _ => ⟨a1, a2, by simpa using a3, a4, a5, fun r k => by rw [List.append_assoc]; exact a6 _ ⟨y.1, y.2, b0, k⟩⟩, a6 _ ⟨y.1, y.2, b0, trivial⟩⟩
  | finishSend =>
    simp only [stepBtrfsSend]; split
    · exact h
    · rename_i z; have z : s.session.active = true ∧ s.session.ended = false := by simpa using z
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 z.1
      refine k2 s h _ _ _ _ (fun x => (by exact ⟨rfl, rfl⟩)) (by exact ⟨fun k => (by cases k), a6 [.cmdEnd] rfl⟩) (fun x m => ?_) _ _ _
      have x0 := (h2 x m).2; rw [W, if_pos z.1] at x0
      have : (UU s.session.parentRootId (fun x => { x with sendInProgress := x.sendInProgress - 1 }) (UU s.session.sendRootId (fun x => { x with sendInProgress := x.sendInProgress - 1 }) x)).sendInProgress = 0 := by
        by_cases c1 : x.rootId = s.session.sendRootId
        · have c2 : ¬ s.session.sendRootId = s.session.parentRootId := a2; simp only [c1, c2, if_true, if_false] at x0; simp [UU, c1, c2, x0]
        · by_cases c2 : x.rootId = s.session.parentRootId
          · have c3 : ¬ s.session.parentRootId = s.session.sendRootId := fun k => a2 k.symm; simp only [c2, c3, if_true, if_false] at x0; simp [UU, c2, c3, x0]
          · simp only [c1, c2, if_false] at x0; simp [UU, c1, c2, x0]
      rw [this]; exact ⟨fun k => absurd k (Nat.lt_irrefl 0), rfl⟩
theorem V (l : List BtrfsSendOp) (s : BtrfsSendState) (h : K s) : ValidBtrfsSend (runBtrfsSend s l) := by
  induction l generalizing s with
  | nil => exact kv _ h
  | cons o t ih => exact ih _ (sk s o h)
theorem ini (l : List (Nat × Bool)) (h : NoDupNat (l.map (·.1))) : K (initBtrfsSend l) := by
  refine ⟨⟨?_, fun x m => ?_⟩, fun k => (by cases k), trivial⟩
  · simp only [initBtrfsSend]; rw [List.map_map]; exact h
  · obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q]; exact ⟨fun k => absurd k (Nat.lt_irrefl 0), rfl⟩
--nostep
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint mf
--nohint UU
--nohint um
--nohint W
--nohint L
--nohint S
--nohint K
--nohint kv
--nohint mk
--nohint uk
--nohint k1
--nohint k2
--nohint sk
--nohint V
--nohint ini



theorem run_ok (ops : List BtrfsSendOp) (s : BtrfsSendState) (h : ValidBtrfsSend s) (hf : False) : ValidBtrfsSend (runBtrfsSend s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i h; exact V _ _ (ini _ h)
  · grind [ValidBtrfsSend, stepBtrfsSend, NoDupNat, findSubvol, updateSubvol, StreamInoCausal, findSubvol_mem, findSubvol_none, findSubvol_isNone, NoDupNat_append, updateSubvol_len_le, updateSubvol_len_eq, NoDupNat_app, NoDupNat_cat, findSubvol_gs, findSubvol_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rootId_ap_id, NoDupNat_rootId_updateSubvol_id, updateSubvol_yw, updateSubvol_findSubvol_fs, updateSubvol_findSubvol_fo, updateSubvol_NoDupNat_yk, findSubvol_pk]
  · grind [ValidBtrfsSend, stepBtrfsSend, NoDupNat, findSubvol, updateSubvol, StreamInoCausal, findSubvol_mem, findSubvol_none, findSubvol_isNone, NoDupNat_append, updateSubvol_len_le, updateSubvol_len_eq, NoDupNat_app, NoDupNat_cat, findSubvol_gs, findSubvol_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rootId_ap_id, NoDupNat_rootId_updateSubvol_id, updateSubvol_yw, updateSubvol_findSubvol_fs, updateSubvol_findSubvol_fo, updateSubvol_NoDupNat_yk, findSubvol_pk]
  · grind [ValidBtrfsSend, stepBtrfsSend, NoDupNat, findSubvol, updateSubvol, StreamInoCausal, findSubvol_mem, findSubvol_none, findSubvol_isNone, NoDupNat_append, updateSubvol_len_le, updateSubvol_len_eq, NoDupNat_app, NoDupNat_cat, findSubvol_gs, findSubvol_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rootId_ap_id, NoDupNat_rootId_updateSubvol_id, updateSubvol_yw, updateSubvol_findSubvol_fs, updateSubvol_findSubvol_fo, updateSubvol_NoDupNat_yk, findSubvol_pk]
  · grind [ValidBtrfsSend, stepBtrfsSend, NoDupNat, findSubvol, updateSubvol, StreamInoCausal, findSubvol_mem, findSubvol_none, findSubvol_isNone, NoDupNat_append, updateSubvol_len_le, updateSubvol_len_eq, NoDupNat_app, NoDupNat_cat, findSubvol_gs, findSubvol_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rootId_ap_id, NoDupNat_rootId_updateSubvol_id, updateSubvol_yw, updateSubvol_findSubvol_fs, updateSubvol_findSubvol_fo, updateSubvol_NoDupNat_yk, findSubvol_pk]
  · (simp_all [NoDupNat, findSubvol, updateSubvol, initBtrfsSend, stepBtrfsSend, runBtrfsSend, StreamInoCausal, ValidBtrfsSend, btrfsSendWitness, findSubvol_mem, findSubvol_none, findSubvol_isNone, NoDupNat_append, updateSubvol_len_le, updateSubvol_len_eq, NoDupNat_app, NoDupNat_cat, findSubvol_gs, findSubvol_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rootId_ap_id, NoDupNat_rootId_updateSubvol_id, updateSubvol_yw, updateSubvol_findSubvol_fs, updateSubvol_findSubvol_fo, updateSubvol_NoDupNat_yk, findSubvol_pk]; done)
  · (simp_all [NoDupNat, findSubvol, updateSubvol, initBtrfsSend, stepBtrfsSend, runBtrfsSend, StreamInoCausal, ValidBtrfsSend, btrfsSendWitness, findSubvol_mem, findSubvol_none, findSubvol_isNone, NoDupNat_append, updateSubvol_len_le, updateSubvol_len_eq, NoDupNat_app, NoDupNat_cat, findSubvol_gs, findSubvol_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rootId_ap_id, NoDupNat_rootId_updateSubvol_id, updateSubvol_yw, updateSubvol_findSubvol_fs, updateSubvol_findSubvol_fo, updateSubvol_NoDupNat_yk, findSubvol_pk]; done)
  · (simp_all [NoDupNat, findSubvol, updateSubvol, initBtrfsSend, stepBtrfsSend, runBtrfsSend, StreamInoCausal, ValidBtrfsSend, btrfsSendWitness, findSubvol_mem, findSubvol_none, findSubvol_isNone, NoDupNat_append, updateSubvol_len_le, updateSubvol_len_eq, NoDupNat_app, NoDupNat_cat, findSubvol_gs, findSubvol_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rootId_ap_id, NoDupNat_rootId_updateSubvol_id, updateSubvol_yw, updateSubvol_findSubvol_fs, updateSubvol_findSubvol_fo, updateSubvol_NoDupNat_yk, findSubvol_pk]; done)
  · (simp_all [NoDupNat, findSubvol, updateSubvol, initBtrfsSend, stepBtrfsSend, runBtrfsSend, StreamInoCausal, ValidBtrfsSend, btrfsSendWitness, findSubvol_mem, findSubvol_none, findSubvol_isNone, NoDupNat_append, updateSubvol_len_le, updateSubvol_len_eq, NoDupNat_app, NoDupNat_cat, findSubvol_gs, findSubvol_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rootId_ap_id, NoDupNat_rootId_updateSubvol_id, updateSubvol_yw, updateSubvol_findSubvol_fs, updateSubvol_findSubvol_fo, updateSubvol_NoDupNat_yk, findSubvol_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
