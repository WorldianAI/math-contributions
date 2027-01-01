/-
  AutoPrize (autoprize.org), problem linux-userns-uid-gid-extent-bijection
  Accepted 2026-12-31, proof id 61208, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getNs_mem (k : Nat) (l : List UserNs) (e : UserNs) (h : getNs k l = some e) : e ∈ l ∧ e.nsid = k := by
  induction l <;> first | grind [getNs] | grind (splits := 20) [getNs, Option.isSome]
theorem getNs_none (k : Nat) (l : List UserNs) (h : getNs k l = none) : ∀ e ∈ l, e.nsid ≠ k := by
  induction l <;> first | grind [getNs] | grind (splits := 20) [getNs, Option.isSome]
theorem getNs_isNone (k : Nat) (l : List UserNs) (h : (getNs k l).isSome = false) : getNs k l = none := by
  induction l <;> first | grind [getNs, Option.isSome] | grind (splits := 20) [getNs, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setNs_len_le (nsid : Nat) (f : UserNs → UserNs) (l : List UserNs) : (setNs nsid f l).length ≤ l.length := by
  induction l <;> first | grind [setNs] | grind (splits := 20) [setNs, Option.isSome]
theorem setNs_len_eq (nsid : Nat) (f : UserNs → UserNs) (l : List UserNs) : (setNs nsid f l).length = l.length := by
  induction l <;> first | grind [setNs] | grind (splits := 20) [setNs, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getNs_gs (nsid : Nat) (l : List UserNs) (x : UserNs) (h : getNs nsid l = some x) : x ∈ l ∧ (x.nsid == nsid) := by
  induction l <;> first | grind [getNs] | grind (splits := 20) [getNs, Option.isSome]
theorem getNs_gn (nsid : Nat) (l : List UserNs) (h : getNs nsid l = none) : ∀ x ∈ l, ¬(x.nsid == nsid) := by
  induction l <;> first | grind [getNs] | grind (splits := 20) [getNs, Option.isSome]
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
theorem NoDupNat_nsid_ap_id (a : UserNs) (l : List UserNs) (h : NoDupNat (l.map (·.nsid))) (h2 : ∀ x ∈ l, x.nsid ≠ a.nsid) : NoDupNat ((l ++ [a]).map (·.nsid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setNs_nsid_s_hh (nsid : Nat) (f : UserNs → UserNs) (l : List UserNs) (hf_f : ∀ x, (f x).nsid = x.nsid) : ((setNs nsid f l).map (·.nsid)).Sublist (l.map (·.nsid)) := by
  induction l with
  | nil => simp [setNs]
  | cons a0 t ih =>
    simp only [setNs, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_nsid_setNs_id (nsid : Nat) (f : UserNs → UserNs) (l : List UserNs) (hf_f : ∀ x, (f x).nsid = x.nsid) (h : NoDupNat (l.map (·.nsid))) : NoDupNat ((setNs nsid f l).map (·.nsid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setNs_nsid_s_hh nsid f l hf_f)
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
theorem NoDupNat_UserNs_nsid_uq_hh (l : List UserNs) (hn : NoDupNat (l.map (·.nsid))) (x y : UserNs) (hx : x ∈ l) (hy : y ∈ l) (e : x.nsid = y.nsid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_UserNs_nsid_ax_hh (l : List UserNs) (a : UserNs) (hn : NoDupNat (l.map (·.nsid))) (h : ∀ y ∈ l, y.nsid ≠ a.nsid) : NoDupNat ((l ++ [a]).map (·.nsid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setNs_yw (nsid0 : Nat) (f0 : UserNs → UserNs) (l : List UserNs) (x : UserNs) (h : x ∈ setNs nsid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.nsid = nsid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setNs] at h
  | cons a0 t ih => simp only [setNs] at h; grind
theorem setNs_yz_hh (nsid0 : Nat) (f0 : UserNs → UserNs) (l : List UserNs) (h : ∀ y ∈ l, y.nsid ≠ nsid0) : setNs nsid0 f0 l = l := by
  induction l with
  | nil => simp [setNs]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setNs, *]
theorem setNs_nsid_yk_hh (nsid0 : Nat) (f0 : UserNs → UserNs) (l : List UserNs) (hf : ∀ y, (f0 y).nsid = y.nsid) (hn : (l.map (·.nsid)).Nodup) (x : UserNs) (h : x ∈ setNs nsid0 f0 l) : (x ∈ l ∧ x.nsid ≠ nsid0) ∨ ∃ y ∈ l, y.nsid = nsid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setNs] at h
  | cons a0 t ih => have hz := setNs_yz_hh nsid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setNs] at h; grind
theorem setNs_getNs_fs (nsid0 : Nat) (f0 : UserNs → UserNs) (l : List UserNs) (hf : ∀ y, (f0 y).nsid = y.nsid) : getNs nsid0 (setNs nsid0 f0 l) = (getNs nsid0 l).map f0 := by
  induction l with
  | nil => simp [setNs, getNs]
  | cons a0 t ih => by_cases c : a0.nsid = nsid0 <;> simp [setNs, getNs, c, hf, ih]
theorem setNs_getNs_fo (nsid0 : Nat) (f0 : UserNs → UserNs) (l : List UserNs) (j : Nat) (hf : ∀ y, (f0 y).nsid = y.nsid) (hj : j ≠ nsid0) : getNs j (setNs nsid0 f0 l) = getNs j l := by
  induction l with
  | nil => simp [setNs, getNs]
  | cons a0 t ih => by_cases c : a0.nsid = nsid0 <;> by_cases c2 : a0.nsid = j <;> first | (simp [setNs, getNs, c, c2, hf, ih]; done) | (simp [setNs, getNs, c, c2, hf, ih] <;> simp_all; done) | grind [setNs, getNs]
theorem setNs_NoDupNat_yi_hh (nsid0 : Nat) (f0 : UserNs → UserNs) (l : List UserNs) (y : UserNs) (hn : NoDupNat (l.map (·.nsid))) (h : y ∈ l) : (y ∈ setNs nsid0 f0 l ∧ y.nsid ≠ nsid0) ∨ (f0 y ∈ setNs nsid0 f0 l ∧ y.nsid = nsid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setNs_yz_hh nsid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.nsid = nsid0
      · exact Or.inr ⟨by simp [setNs, c], c⟩
      · exact Or.inl ⟨by simp [setNs, c], c⟩
    · by_cases c : a0.nsid = nsid0
      · have e : y.nsid ≠ nsid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setNs, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setNs, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setNs, c, q.1], q.2⟩
grind_pattern setNs_NoDupNat_yi_hh => setNs nsid0 f0 l, y ∈ l
theorem setNs_NoDupNat_ye_hh (nsid0 : Nat) (f0 : UserNs → UserNs) (l : List UserNs) (e x : UserNs) (hf : ∀ y, (f0 y).nsid = y.nsid) (hn : NoDupNat (l.map (·.nsid))) (hm : e ∈ l) (hk : e.nsid = nsid0) (h : x ∈ setNs nsid0 f0 l) : (x ∈ l ∧ x.nsid ≠ nsid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setNs_nsid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_UserNs_nsid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setNs_NoDupNat_ye_hh => x ∈ setNs nsid0 f0 l, e ∈ l
theorem setNs_NoDupNat_yk (nsid0 : Nat) (f0 : UserNs → UserNs) (l : List UserNs) (hf : ∀ y, (f0 y).nsid = y.nsid) (hn : NoDupNat (l.map (·.nsid))) (x : UserNs) (h : x ∈ setNs nsid0 f0 l) : (x ∈ l ∧ x.nsid ≠ nsid0) ∨ ∃ y ∈ l, y.nsid = nsid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setNs_nsid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getNs_pk_hh (nsid0 : Nat) (l : List UserNs) (e : UserNs) (h : getNs nsid0 l = some e) : e ∈ l ∧ (e.nsid == nsid0) := by
  induction l generalizing e with
  | nil => simp [getNs] at h
  | cons a0 t ih => first | grind [getNs] | (simp only [getNs] at h; (repeat' split at h) <;> grind)
grind_pattern getNs_pk_hh => getNs nsid0 l, some e
theorem getNs_pk (nsid0 : Nat) (l : List UserNs) (e : UserNs) (h : getNs nsid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getNs] at h
  | cons a0 t ih => first | grind [getNs] | (simp only [getNs] at h; (repeat' split at h) <;> grind)
theorem setNs_mp_hh (nsid0 : Nat) (f0 : UserNs → UserNs) (l : List UserNs) : setNs nsid0 f0 l = l.map (fun y => (if y.nsid == nsid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setNs, List.map_cons, ih]
theorem setNs_mp_e_hh (nsid0 : Nat) (f0 : UserNs → UserNs) (l : List UserNs) (x : UserNs) (h : x ∈ setNs nsid0 f0 l) : ∃ y ∈ l, x = (if y.nsid == nsid0 then f0 y else y) := by
  rw [setNs_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setNs_mp_e_hh => x ∈ setNs nsid0 f0 l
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
def cn (g : UserNs → Nat) : List UserNs → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : UserNs → Nat) (l : List UserNs) (x : UserNs) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : UserNs → UserNs) (l : List UserNs) (h : i ∉ l.map (·.nsid)) : setNs i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setNs]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : UserNs → UserNs) (l : List UserNs) (p : UserNs) (h : getNs i l = some p) (n : NoDupNat (l.map (·.nsid))) (hk : (f p).nsid = p.nsid) : (p ∈ l ∧ p.nsid = i) ∧ (setNs i f l).map (·.nsid) = l.map (·.nsid) ∧ (∀ x ∈ setNs i f l, x = f p ∨ (x ∈ l ∧ x.nsid ≠ i)) ∧ (∀ g : UserNs → Nat, cn g (setNs i f l) + g p = cn g l + g (f p)) ∧ getNs i (setNs i f l) = some (f p) ∧ f p ∈ setNs i f l ∧ ∀ y ∈ l, y.nsid ≠ i → y ∈ setNs i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getNs] at h; simp only [setNs]; split at h
    · rename_i z; cases h; have z' : p.nsid = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getNs]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.nsid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getNs]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List UserNs) (h : getNs i l = none) : ∀ r ∈ l, r.nsid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getNs] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List UserNs) (h : getNs i l = none) : i ∉ l.map (·.nsid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List UserNs) (h : NoDupNat (l.map (·.nsid))) (d : UserNs) (m : d ∈ l) : getNs d.nsid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getNs]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem un (l : List UserNs) (h : NoDupNat (l.map (·.nsid))) (a b : UserNs) (ha : a ∈ l) (hb : b ∈ l) (e : a.nsid = b.nsid) : a = b := by
  have p := mf l h a ha; rw [e, mf l h b hb] at p; cases p; rfl
theorem ov (a b : IdExtent) : extentsOverlap a b = false ↔ ¬ (a.first < b.first + b.count ∧ b.first < a.first + a.count) ∧ ¬ (a.lowerFirst < b.lowerFirst + b.count ∧ b.lowerFirst < a.lowerFirst + a.count) := by
  simp only [extentsOverlap, intervalsOverlap, Bool.or_eq_false_iff, decide_eq_false_iff_not]
theorem pb (l : List IdExtent) (h : pairwiseDisjointBool l = true) : PairwiseDisjoint l := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [pairwiseDisjointBool, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1, ih h.2⟩
theorem m1 (l : List IdExtent) (i j : Nat) (h : mapDown l i = some j) : ∃ e ∈ l, e.first ≤ i ∧ i < e.first + e.count ∧ j = e.lowerFirst + (i - e.first) := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [mapDown] at h; split at h
                   · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; cases h; exact ⟨a, by simp, z.1, z.2, rfl⟩
                   · obtain ⟨e, m, q⟩ := ih h; exact ⟨e, List.mem_cons_of_mem _ m, q⟩
theorem m2 (l : List IdExtent) (i j : Nat) (h : mapUp l j = some i) : ∃ e ∈ l, e.lowerFirst ≤ j ∧ j < e.lowerFirst + e.count ∧ i = e.first + (j - e.lowerFirst) := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [mapUp] at h; split at h
                   · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; cases h; exact ⟨a, by simp, z.1, z.2, rfl⟩
                   · obtain ⟨e, m, q⟩ := ih h; exact ⟨e, List.mem_cons_of_mem _ m, q⟩
theorem n1 (l : List IdExtent) (d : PairwiseDisjoint l) (e : IdExtent) (m : e ∈ l) (i : Nat) (a : e.first ≤ i) (b : i < e.first + e.count) : mapDown l i = some (e.lowerFirst + (i - e.first)) := by
  induction l with
  | nil => cases m
  | cons c t ih => simp only [mapDown]; rcases List.mem_cons.1 m with m | m
                   · rw [m] at a b ⊢; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨a, b⟩)]
                   · have := ((ov _ _).1 (d.1 e m)).1; rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]; exact ih d.2 m
theorem n2 (l : List IdExtent) (d : PairwiseDisjoint l) (e : IdExtent) (m : e ∈ l) (i : Nat) (a : e.lowerFirst ≤ i) (b : i < e.lowerFirst + e.count) : mapUp l i = some (e.first + (i - e.lowerFirst)) := by
  induction l with
  | nil => cases m
  | cons c t ih => simp only [mapUp]; rcases List.mem_cons.1 m with m | m
                   · rw [m] at a b ⊢; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨a, b⟩)]
                   · have := ((ov _ _).1 (d.1 e m)).2; rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]; exact ih d.2 m
theorem cA (l : List IdExtent) (d : PairwiseDisjoint l) (i j : Nat) (h : mapDown l i = some j) : mapUp l j = some i := by
  obtain ⟨e, m, a, b, c⟩ := m1 _ _ _ h; rw [n2 l d e m j (by omega) (by omega)]; exact congrArg some (by omega)
theorem cB (l : List IdExtent) (d : PairwiseDisjoint l) (i j : Nat) (h : mapUp l j = some i) : mapDown l i = some j := by
  obtain ⟨e, m, a, b, c⟩ := m2 _ _ _ h; rw [n1 l d e m i (by omega) (by omega)]; exact congrArg some (by omega)
theorem cC (s : UserNsState) (n p : UserNs) (i j : Nat) (h : ValidUserNs s) (a : n ∈ s.namespaces) (b : p ∈ s.namespaces) (c : n.parentId = some p.nsid) (d : mapDown n.uidExtents i = some j) : (mapDown p.uidExtents j).isSome = true := by
  obtain ⟨-, -, -, -, q⟩ := h.2 n a; obtain ⟨r, r1, r2, r3, -⟩ := q _ c; rw [un _ h.1 r p r1 b r2] at r3
  obtain ⟨e, m, u, v, w⟩ := m1 _ _ _ d; obtain ⟨x, x1, x2⟩ := List.any_eq_true.1 (r3 e m); simp only [decide_eq_true_eq] at x2
  rw [n1 _ (h.2 p b).1 x x1 j (by omega) (by omega)]; rfl
def K (s : UserNsState) : Prop := ValidUserNs s ∧ ∀ n ∈ s.namespaces, (n.uidSealed = false → n.uidExtents = []) ∧ (n.gidSealed = false → n.gidExtents = [])
theorem sk (s : UserNsState) (o : UserNsOp) (h : K s) : K (stepUserNs s o) := by
  have ⟨⟨h1, h2⟩, h3⟩ := h
  have M : ∀ a m, getNs a s.namespaces = some m → m ∈ s.namespaces ∧ m.nsid = a := fun a m e => (ku a id _ m e h1 rfl).1
  cases o with
  | createUserNs i j =>
    simp only [stepUserNs]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or] at z; have g := gk _ _ (oi _ (Bool.eq_false_iff.2 z.1))
      cases e : getNs j s.namespaces with
      | none => rw [e] at z; exact absurd rfl z.2
      | some p =>
        obtain ⟨m, m0⟩ := M _ _ e; refine ⟨⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 g, fun x k => ?_⟩, fun x k => ?_⟩ <;> rcases List.mem_append.1 k with k | k
        · obtain ⟨o1, o2, o3, o4, o5⟩ := h2 x k; refine ⟨o1, o2, o3, o4, fun j k => ?_⟩; obtain ⟨r, r1, r2⟩ := o5 j k; exact ⟨r, List.mem_append_left _ r1, r2⟩
        · rw [List.mem_singleton.1 k]; exact ⟨trivial, trivial, fun e m => (by cases m), fun e m => (by cases m), fun q k => by cases k; exact ⟨p, List.mem_append_left _ m, m0, fun e m => (by cases m), fun e m => (by cases m)⟩⟩
        · exact h3 x k
        · rw [List.mem_singleton.1 k]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | writeUidMap i xs =>
    simp only [stepUserNs]; split
    · exact h
    · rename_i n e; obtain ⟨m, m0⟩ := M _ _ e; obtain ⟨p1, p2, p3, p4, p5⟩ := h2 n m; split
      · exact h
      · rename_i z; have z := (h3 n m).1 (Bool.eq_false_iff.2 z); split
        · exact h
        · rename_i p g; split
          · exact h
          · rename_i v; have v : validChildExtents p.uidExtents xs = true := by simpa using v
            simp only [validChildExtents, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at v; obtain ⟨⟨v1, v2⟩, v3⟩ := v
            have pne : p.uidExtents ≠ [] := fun q => by
              cases xs with
              | nil => exact v1 rfl
              | cons a t => have := (v2 a (by simp)).2; rw [q] at this; cases this
            have ⟨j0, u1, u2⟩ : ∃ j, n.parentId = some j ∧ getNs j s.namespaces = some p := by
              cases q : n.parentId with
              | none => rw [q] at g; cases g
              | some j => rw [q] at g; exact ⟨j, rfl, g⟩
            obtain ⟨g1, g2⟩ := M _ _ u2
            have pn : p.nsid ≠ i := fun q => pne (by rw [un _ h1 p n g1 m (q.trans m0.symm)]; exact z)
            obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun x => { x with uidExtents := xs, uidSealed := true }) _ n e h1 rfl
            refine ⟨⟨by (try dsimp only); rw [a2]; exact h1, fun x k => ?_⟩, fun x k => ?_⟩
            · rcases a3 x k with q | ⟨q, qn⟩
              · rw [q]; refine ⟨?_, p2, ?_, p4, fun j k => ?_⟩
                · exact pb _ v3
                · exact fun e m => (v2 e m).1
                · obtain ⟨r, r1, r2, r3, r4⟩ := p5 j k; have k : n.parentId = some j := k
                  have rp : r = p := un _ h1 r p r1 g1 (by rw [r2, g2]; exact Option.some.inj (k.symm.trans u1))
                  rw [rp] at r2 r3 r4; exact ⟨p, a7 p g1 pn, r2, fun e m => (v2 e m).2, r4⟩
              · obtain ⟨o1, o2, o3, o4, o5⟩ := h2 x q; refine ⟨o1, o2, o3, o4, fun j k => ?_⟩
                obtain ⟨r, r1, r2, r3, r4⟩ := o5 j k; by_cases y : r.nsid = i
                · have rn : r = n := un _ h1 r n r1 m (y.trans m0.symm); rw [rn] at r2 r3 r4
                  refine ⟨_, a6, r2, fun e m => ?_, r4⟩; have := r3 e m; rw [z] at this; cases this
                · exact ⟨r, a7 r r1 y, r2, r3, r4⟩
            · rcases a3 x k with q | q
              · rw [q]; exact ⟨fun k => (by cases k), (h3 n m).2⟩
              · exact h3 x q.1
  | writeGidMap i xs =>
    simp only [stepUserNs]; split
    · exact h
    · rename_i n e; obtain ⟨m, m0⟩ := M _ _ e; obtain ⟨p1, p2, p3, p4, p5⟩ := h2 n m; split
      · exact h
      · rename_i z; have z := (h3 n m).2 (Bool.eq_false_iff.2 z); split
        · exact h
        · rename_i p g; split
          · exact h
          · rename_i v; have v : validChildExtents p.gidExtents xs = true := by simpa using v
            simp only [validChildExtents, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at v; obtain ⟨⟨v1, v2⟩, v3⟩ := v
            have pne : p.gidExtents ≠ [] := fun q => by
              cases xs with
              | nil => exact v1 rfl
              | cons a t => have := (v2 a (by simp)).2; rw [q] at this; cases this
            have ⟨j0, u1, u2⟩ : ∃ j, n.parentId = some j ∧ getNs j s.namespaces = some p := by
              cases q : n.parentId with
              | none => rw [q] at g; cases g
              | some j => rw [q] at g; exact ⟨j, rfl, g⟩
            obtain ⟨g1, g2⟩ := M _ _ u2
            have pn : p.nsid ≠ i := fun q => pne (by rw [un _ h1 p n g1 m (q.trans m0.symm)]; exact z)
            obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun x => { x with gidExtents := xs, gidSealed := true }) _ n e h1 rfl
            refine ⟨⟨by (try dsimp only); rw [a2]; exact h1, fun x k => ?_⟩, fun x k => ?_⟩
            · rcases a3 x k with q | ⟨q, qn⟩
              · rw [q]; refine ⟨p1, ?_, p3, ?_, fun j k => ?_⟩
                · exact pb _ v3
                · exact fun e m => (v2 e m).1
                · obtain ⟨r, r1, r2, r3, r4⟩ := p5 j k; have k : n.parentId = some j := k
                  have rp : r = p := un _ h1 r p r1 g1 (by rw [r2, g2]; exact Option.some.inj (k.symm.trans u1))
                  rw [rp] at r2 r3 r4; exact ⟨p, a7 p g1 pn, r2, r3, fun e m => (v2 e m).2⟩
              · obtain ⟨o1, o2, o3, o4, o5⟩ := h2 x q; refine ⟨o1, o2, o3, o4, fun j k => ?_⟩
                obtain ⟨r, r1, r2, r3, r4⟩ := o5 j k; by_cases y : r.nsid = i
                · have rn : r = n := un _ h1 r n r1 m (y.trans m0.symm); rw [rn] at r2 r3 r4
                  refine ⟨_, a6, r2, r3, fun e m => ?_⟩; have := r4 e m; rw [z] at this; cases this
                · exact ⟨r, a7 r r1 y, r2, r3, r4⟩
            · rcases a3 x k with q | q
              · rw [q]; exact ⟨(h3 n m).1, fun k => (by cases k)⟩
              · exact h3 x q.1
theorem V (l : List UserNsOp) (s : UserNsState) (h : K s) : K (runUserNs s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons o r ih => exact ih _ (sk s o h)
theorem ini (n : Nat) (h : n > 0) : K (initUserNs n) := by
  refine ⟨⟨show 0 ∉ [] ∧ True from ⟨by simp, trivial⟩, fun x m => ?_⟩, fun x m => ?_⟩ <;> rw [List.mem_singleton.1 m]
  · exact ⟨⟨fun x m => (by cases m), trivial⟩, ⟨fun x m => (by cases m), trivial⟩, fun e m => by rw [List.mem_singleton.1 m]; exact h, fun e m => by rw [List.mem_singleton.1 m]; exact h, fun p k => (by cases k)⟩
  · exact ⟨fun k => (by cases k), fun k => (by cases k)⟩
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
--nohint mf
--nohint un
--nohint ov
--nohint pb
--nohint m1
--nohint m2
--nohint n1
--nohint n2
--nohint cA
--nohint cB
--nohint cC
--nohint K
--nohint sk
--nohint V
--nohint ini



theorem run_ok (ops : List UserNsOp) (s : UserNsState) (h : ValidUserNs s) (hf : False) : ValidUserNs (runUserNs s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a; exact (V _ _ (ini _ a)).1
  · rename_i d p i j h; exact cA _ d _ _ h
  · rename_i d p i j h; exact cB _ d _ _ h
  · rename_i h a b c d; exact cC _ _ _ _ _ h a b c d
  · (simp_all [NoDupNat, intervalsOverlap, extentsOverlap, PairwiseDisjoint, pairwiseDisjointBool, mapDown, mapUp, extentContainedIn, validChildExtents, getNs, setNs, initUserNs, rejNs, stepUserNs, runUserNs, ValidUserNs, userNsWitness, getNs_mem, getNs_none, getNs_isNone, NoDupNat_append, setNs_len_le, setNs_len_eq, NoDupNat_app, NoDupNat_cat, getNs_gs, getNs_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_nsid_ap_id, NoDupNat_nsid_setNs_id, setNs_yw, setNs_getNs_fs, setNs_getNs_fo, setNs_NoDupNat_yk, getNs_pk]; done)
  · (simp_all [NoDupNat, intervalsOverlap, extentsOverlap, PairwiseDisjoint, pairwiseDisjointBool, mapDown, mapUp, extentContainedIn, validChildExtents, getNs, setNs, initUserNs, rejNs, stepUserNs, runUserNs, ValidUserNs, userNsWitness, getNs_mem, getNs_none, getNs_isNone, NoDupNat_append, setNs_len_le, setNs_len_eq, NoDupNat_app, NoDupNat_cat, getNs_gs, getNs_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_nsid_ap_id, NoDupNat_nsid_setNs_id, setNs_yw, setNs_getNs_fs, setNs_getNs_fo, setNs_NoDupNat_yk, getNs_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
