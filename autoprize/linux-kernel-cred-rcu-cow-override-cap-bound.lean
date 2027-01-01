/-
  AutoPrize (autoprize.org), problem linux-kernel-cred-rcu-cow-override-cap-bound
  Accepted 2026-12-31, proof id 60236, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCred_mem (k : Nat) (l : List CredObj) (e : CredObj) (h : getCred k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [getCred] | grind (splits := 20) [getCred, Option.isSome]
theorem getCred_none (k : Nat) (l : List CredObj) (h : getCred k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [getCred] | grind (splits := 20) [getCred, Option.isSome]
theorem getCred_isNone (k : Nat) (l : List CredObj) (h : (getCred k l).isSome = false) : getCred k l = none := by
  induction l <;> first | grind [getCred, Option.isSome] | grind (splits := 20) [getCred, Option.isSome, Option.isSome]
theorem mapCred_mem (k : Nat) (fn : CredObj → CredObj) (l : List CredObj) (x : CredObj) (h : x ∈ mapCred k fn l) : x ∈ l ∨ ∃ e, getCred k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getCred, mapCred] | grind (splits := 20) [getCred, mapCred, Option.isSome]
theorem mapCred_same (k : Nat) (fn : CredObj → CredObj) (l : List CredObj) (hf : ∀ e, (fn e).id = e.id) : getCred k (mapCred k fn l) = (getCred k l).map fn := by
  induction l <;> first | grind [getCred, mapCred] | grind (splits := 20) [getCred, mapCred, Option.isSome]
theorem mapCred_other (k j : Nat) (fn : CredObj → CredObj) (l : List CredObj) (hf : ∀ e, (fn e).id = e.id) (h : j ≠ k) : getCred j (mapCred k fn l) = getCred j l := by
  induction l <;> first | grind [getCred, mapCred] | grind (splits := 20) [getCred, mapCred, Option.isSome]
theorem mapCred_length (k : Nat) (fn : CredObj → CredObj) (l : List CredObj) : (mapCred k fn l).length = l.length := by
  induction l <;> first | grind [mapCred] | grind (splits := 20) [mapCred, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getCred_gs (id : Nat) (l : List CredObj) (x : CredObj) (h : getCred id l = some x) : x ∈ l ∧ (x.id == id) := by
  induction l <;> first | grind [getCred] | grind (splits := 20) [getCred, Option.isSome]
theorem getCred_gn (id : Nat) (l : List CredObj) (h : getCred id l = none) : ∀ x ∈ l, ¬(x.id == id) := by
  induction l <;> first | grind [getCred] | grind (splits := 20) [getCred, Option.isSome]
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
theorem NoDupNat_id_ap_id (a : CredObj) (l : List CredObj) (h : NoDupNat (l.map (·.id))) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapCred_id_s_hh (id : Nat) (f : CredObj → CredObj) (l : List CredObj) (hf_f : ∀ x, (f x).id = x.id) : ((mapCred id f l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [mapCred]
  | cons a0 t ih =>
    simp only [mapCred, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_id_mapCred_id (id : Nat) (f : CredObj → CredObj) (l : List CredObj) (hf_f : ∀ x, (f x).id = x.id) (h : NoDupNat (l.map (·.id))) : NoDupNat ((mapCred id f l).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapCred_id_s_hh id f l hf_f)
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
theorem NoDupNat_CredObj_id_uq_hh (l : List CredObj) (hn : NoDupNat (l.map (·.id))) (x y : CredObj) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CredObj_id_ax_hh (l : List CredObj) (a : CredObj) (hn : NoDupNat (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem mapCred_yw (id0 : Nat) (f0 : CredObj → CredObj) (l : List CredObj) (x : CredObj) (h : x ∈ mapCred id0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.id = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapCred] at h
  | cons a0 t ih => simp only [mapCred] at h; grind
theorem mapCred_yz_hh (id0 : Nat) (f0 : CredObj → CredObj) (l : List CredObj) (h : ∀ y ∈ l, y.id ≠ id0) : mapCred id0 f0 l = l := by
  induction l with
  | nil => simp [mapCred]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapCred, *]
theorem mapCred_id_yk_hh (id0 : Nat) (f0 : CredObj → CredObj) (l : List CredObj) (hf : ∀ y, (f0 y).id = y.id) (hn : (l.map (·.id)).Nodup) (x : CredObj) (h : x ∈ mapCred id0 f0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ ∃ y ∈ l, y.id = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapCred] at h
  | cons a0 t ih => have hz := mapCred_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapCred] at h; grind
theorem mapCred_getCred_fs (id0 : Nat) (f0 : CredObj → CredObj) (l : List CredObj) (hf : ∀ y, (f0 y).id = y.id) : getCred id0 (mapCred id0 f0 l) = (getCred id0 l).map f0 := by
  induction l with
  | nil => simp [mapCred, getCred]
  | cons a0 t ih => by_cases c : a0.id = id0 <;> simp [mapCred, getCred, c, hf, ih]
theorem mapCred_getCred_fo (id0 : Nat) (f0 : CredObj → CredObj) (l : List CredObj) (j : Nat) (hf : ∀ y, (f0 y).id = y.id) (hj : j ≠ id0) : getCred j (mapCred id0 f0 l) = getCred j l := by
  induction l with
  | nil => simp [mapCred, getCred]
  | cons a0 t ih => by_cases c : a0.id = id0 <;> by_cases c2 : a0.id = j <;> first | (simp [mapCred, getCred, c, c2, hf, ih]; done) | (simp [mapCred, getCred, c, c2, hf, ih] <;> simp_all; done) | grind [mapCred, getCred]
theorem mapCred_NoDupNat_yi_hh (id0 : Nat) (f0 : CredObj → CredObj) (l : List CredObj) (y : CredObj) (hn : NoDupNat (l.map (·.id))) (h : y ∈ l) : (y ∈ mapCred id0 f0 l ∧ y.id ≠ id0) ∨ (f0 y ∈ mapCred id0 f0 l ∧ y.id = id0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapCred_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.id = id0
      · exact Or.inr ⟨by simp [mapCred, c], c⟩
      · exact Or.inl ⟨by simp [mapCred, c], c⟩
    · by_cases c : a0.id = id0
      · have e : y.id ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapCred, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapCred, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapCred, c, q.1], q.2⟩
grind_pattern mapCred_NoDupNat_yi_hh => mapCred id0 f0 l, y ∈ l
theorem mapCred_NoDupNat_ye_hh (id0 : Nat) (f0 : CredObj → CredObj) (l : List CredObj) (e x : CredObj) (hf : ∀ y, (f0 y).id = y.id) (hn : NoDupNat (l.map (·.id))) (hm : e ∈ l) (hk : e.id = id0) (h : x ∈ mapCred id0 f0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapCred_id_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CredObj_id_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapCred_NoDupNat_ye_hh => x ∈ mapCred id0 f0 l, e ∈ l
theorem mapCred_NoDupNat_yk (id0 : Nat) (f0 : CredObj → CredObj) (l : List CredObj) (hf : ∀ y, (f0 y).id = y.id) (hn : NoDupNat (l.map (·.id))) (x : CredObj) (h : x ∈ mapCred id0 f0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ ∃ y ∈ l, y.id = id0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapCred_id_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getCred_pk_hh (id0 : Nat) (l : List CredObj) (e : CredObj) (h : getCred id0 l = some e) : e ∈ l ∧ (e.id == id0) := by
  induction l generalizing e with
  | nil => simp [getCred] at h
  | cons a0 t ih => first | grind [getCred] | (simp only [getCred] at h; (repeat' split at h) <;> grind)
grind_pattern getCred_pk_hh => getCred id0 l, some e
theorem getCred_pk (id0 : Nat) (l : List CredObj) (e : CredObj) (h : getCred id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getCred] at h
  | cons a0 t ih => first | grind [getCred] | (simp only [getCred] at h; (repeat' split at h) <;> grind)
--auto
--inv V2
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem sr (a : Nat) : maskSubset a a = true := by simp [maskSubset]
theorem tc (a m b : Nat) (h : maskSubset a b = true) : maskSubset (maskClear a m) b = true := by
  simp only [maskSubset, maskClear, beq_iff_eq] at h ⊢; rw [Nat.and_assoc, Nat.and_comm _ b, ← Nat.and_assoc, h]
theorem gk (k : Nat) (l : List CredObj) (c : CredObj) (h : getCred k l = some c) : c.id = k ∧ c ∈ l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [getCred] at h; split at h
                   · rename_i z; cases h; exact ⟨by simpa using z, by simp⟩
                   · exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
theorem gu (l : List CredObj) (n : (l.map (·.id)).Nodup) (c : CredObj) (m : c ∈ l) : getCred c.id l = some c := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at n; simp only [getCred]; rcases List.mem_cons.1 m with m | m
    · subst m; rw [if_pos (by simp)]
    · rw [if_neg (by simp only [beq_iff_eq]; exact fun e => n.1 (List.mem_map.2 ⟨c, m, e.symm⟩))]; exact ih n.2 m
theorem mg (i k : Nat) (f : CredObj → CredObj) (hf : ∀ c, (f c).id = c.id) (l : List CredObj) : getCred k (mapCred i f l) = if k = i then (getCred k l).map f else getCred k l := by
  induction l with
  | nil => simp only [mapCred, getCred]; split <;> rfl
  | cons a t ih =>
    by_cases x : a.id = i <;> by_cases y : a.id = k
    · simp only [mapCred, getCred, x, beq_self_eq_true, if_true, hf]; rw [show k = i by omega]; simp
    · have y' : ¬ k = i := by omega
      simp only [mapCred, getCred, if_pos (show (a.id == i) = true by simpa using x), hf, if_neg (show ¬ (a.id == k) = true by simpa using y), if_neg y']
    · have y' : ¬ k = i := by omega
      simp only [mapCred, getCred, if_neg (show ¬ (a.id == i) = true by simpa using x), if_pos (show (a.id == k) = true by simpa using y), if_neg y']
    · simp only [mapCred, getCred, if_neg (show ¬ (a.id == i) = true by simpa using x), if_neg (show ¬ (a.id == k) = true by simpa using y), ih]
theorem ma (i : Nat) (f : CredObj → CredObj) (hf : ∀ c, (f c).id = c.id) (l : List CredObj) : (mapCred i f l).map (·.id) = l.map (·.id) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapCred]; split <;> simp only [List.map_cons, hf, ih]
theorem hb (i k : Nat) (f : CredObj → CredObj) (hf : ∀ c, (f c).id = c.id) (l : List CredObj) (c : CredObj) (h : getCred k (mapCred i f l) = some c) : ∃ c0, getCred k l = some c0 ∧ ((k = i ∧ c = f c0) ∨ (k ≠ i ∧ c = c0)) := by
  rw [mg i k f hf] at h; split at h
  · rename_i e; obtain ⟨c0, a, b⟩ := Option.map_eq_some_iff.1 h; exact ⟨c0, a, Or.inl ⟨e, b.symm⟩⟩
  · rename_i e; exact ⟨c, h, Or.inr ⟨e, rfl⟩⟩
theorem hw (i k : Nat) (f : CredObj → CredObj) (hf : ∀ c, (f c).id = c.id) (l : List CredObj) (c : CredObj) (h : getCred k l = some c) : getCred k (mapCred i f l) = some (if k = i then f c else c) := by
  rw [mg i k f hf, h]; split <;> rfl
theorem ap (k : Nat) (l : List CredObj) (x : CredObj) : (k ≠ x.id → getCred k (l ++ [x]) = getCred k l) ∧ (x.id ∉ l.map (·.id) → getCred x.id (l ++ [x]) = some x) := by
  induction l with
  | nil => refine ⟨fun h => ?_, fun _ => ?_⟩
           · simp only [List.nil_append, getCred]; rw [if_neg (by simpa using fun e => h (Eq.symm e))]
           · simp only [List.nil_append, getCred]; rw [if_pos (by simp)]
  | cons a t ih => refine ⟨fun h => ?_, fun h => ?_⟩
                   · simp only [List.cons_append, getCred, ih.1 h]
                   · rw [List.map_cons, List.mem_cons, not_or] at h; simp only [List.cons_append, getCred, ih.2 h.2]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e))]
def fu (c : CredObj) : CredObj := { c with usage := c.usage + 1 }
def fd (c : CredObj) : CredObj := { c with usage := c.usage - 1 }
def f2 (c : CredObj) : CredObj := { c with usage := c.usage - 2 }
def fc (c : CredObj) : CredObj := { c with usage := c.usage + 1, committed := true }
theorem nm (i : Nat) (f : CredObj → CredObj) (hf : ∀ c, (f c).id = c.id) (l : List CredObj) (n : (l.map (·.id)).Nodup) : ((mapCred i f l).map (·.id)).Nodup := by rw [ma i f hf]; exact n
def V2 (s : CredState) : Prop := (s.creds.map (·.id)).Nodup ∧ 1 < s.nextId ∧ (s.activeCredId :: s.overrideStack).getLast? = some s.realCredId ∧
  (∀ k c, getCred k s.creds = some c → 1 ≤ k ∧ k < s.nextId ∧ c.usage = refHolders k s ∧ (s.stagedCredId = some k ↔ c.committed = false)) ∧
  (∀ k, k ∈ s.realCredId :: s.activeCredId :: s.overrideStack → ∃ c, getCred k s.creds = some c ∧ c.committed = true) ∧
  (∀ sid, s.stagedCredId = some sid → ∃ sc, getCred sid s.creds = some sc ∧ ∀ rc, getCred s.realCredId s.creds = some rc → maskSubset sc.capBset rc.capBset = true)
theorem v2 (s : CredState) (h : V2 s) : ValidCred s := by
  obtain ⟨n, x, L, U, M, S⟩ := h
  refine ⟨(nn _).2 n, x, fun e => ?_, fun c m => ?_, ?_, ?_, fun sid sc rc a b c => ?_⟩
  · rw [e] at L; exact Option.some.inj L
  · exact U c.id c (gu _ n c m)
  · obtain ⟨c, a, b⟩ := M s.realCredId (by simp); refine ⟨c, a, b, ?_⟩; rw [(U _ c a).2.2.1]; unfold refHolders; rw [if_pos (show (s.realCredId == s.realCredId) = true by simp)]; omega
  · obtain ⟨c, a, b⟩ := M s.activeCredId (by simp); refine ⟨c, a, b, ?_⟩; rw [(U _ c a).2.2.1]; unfold refHolders; rw [if_pos (show (s.activeCredId == s.activeCredId) = true by simp)]; omega
  · obtain ⟨z, p, q⟩ := S sid a; rw [p] at b; cases b; exact q rc c
theorem ii (i : Nat) : V2 (initCred i) := by
  refine ⟨by simp [initCred], (by decide : 1 < 2), rfl, fun k c h => ?_, fun k m => ?_, fun sid h => (by cases h)⟩
  · simp only [initCred, getCred] at h; split at h
    · rename_i z; have z : 1 = k := by simpa using z
      subst z; cases h; exact ⟨by decide, (by decide : 1 < 2), by simp [refHolders, initCred], by simp [initCred]⟩
    · cases h
  · have : k = 1 := by simpa [initCred] using m
    subst this; exact ⟨_, rfl, rfl⟩
theorem rh (k : Nat) (s : CredState) : refHolders k s = (if s.realCredId = k then 1 else 0) + (if s.activeCredId = k then 1 else 0) + s.overrideStack.count k + (if s.stagedCredId = some k then 1 else 0) := by
  simp only [refHolders, beq_iff_eq]
theorem ed (s : CredState) (f : CredObj → CredObj) (sid : Nat) (e : s.stagedCredId = some sid) (hf : ∀ c, (f c).id = c.id ∧ (f c).usage = c.usage ∧ (f c).committed = c.committed) (hc : ∀ c b, maskSubset c.capBset b = true → maskSubset (f c).capBset b = true) (h : V2 s) : V2 { s with creds := mapCred sid f s.creds } := by
  obtain ⟨n, x, L, U, M, S⟩ := h; have hi := fun c => (hf c).1
  refine ⟨by rw [ma _ _ hi]; exact n, x, L, fun k c a => ?_, fun k m => ?_, fun q a => ?_⟩
  · obtain ⟨c0, b, r⟩ := hb _ _ _ hi _ _ a; have u := U k c0 b; rcases r with ⟨_, r⟩ | ⟨_, r⟩
    · subst r; rw [(hf c0).2.1, (hf c0).2.2]; exact u
    · subst r; exact u
  · obtain ⟨c, b, d⟩ := M k m; refine ⟨_, hw _ _ _ hi _ _ b, ?_⟩; split
    · rw [(hf c).2.2]; exact d
    · exact d
  · have a : s.stagedCredId = some q := a
    rw [e] at a; cases a; obtain ⟨sc, b, d⟩ := S sid e; refine ⟨_, hw _ _ _ hi _ _ b, fun rc z => ?_⟩
    rw [if_pos rfl]; obtain ⟨r0, b0, r⟩ := hb _ _ _ hi _ _ z; rcases r with ⟨r1, _⟩ | ⟨_, r⟩
    · obtain ⟨w, w1, w2⟩ := M s.realCredId (by simp); have := ((U _ w w1).2.2.2).1 (e.trans (congrArg some r1.symm)); rw [w2] at this; cases this
    · subst r; exact hc _ _ (d _ b0)
theorem step_ok (s : CredState) (op : CredOp) (h : V2 s) : V2 (stepCred s op) := by
  have h0 := h; obtain ⟨n, x, L, U, M, S⟩ := h
  have MB : ∀ k, k ∈ s.realCredId :: s.activeCredId :: s.overrideStack → k < s.nextId ∧ s.stagedCredId ≠ some k := by
    intro k m; obtain ⟨c, a, b⟩ := M k m; have u := U k c a; exact ⟨u.2.1, fun e => by rw [u.2.2.2.1 e] at b; cases b⟩
  cases op with
  | prepareCreds =>
    simp only [stepCred]; split
    · exact h0
    · rename_i z; have z : s.stagedCredId = none := by cases q : s.stagedCredId with
        | none => rfl
        | some a => rw [q] at z; exact (z rfl).elim
      split
      · exact h0
      · rename_i rc e
        have nI : s.nextId ∉ s.creds.map (·.id) := fun m => by obtain ⟨c, m, r⟩ := List.mem_map.1 m; have := (U _ _ (gu _ n c m)).2.1; have r : c.id = s.nextId := r; omega
        have A := fun k => ap k s.creds { id := s.nextId, uid := rc.uid, capBset := rc.capBset, usage := 1, committed := false }
        have c0 : s.overrideStack.count s.nextId = 0 := List.count_eq_zero.2 fun m => Nat.lt_irrefl _ (MB s.nextId (by simp [m])).1
        have b1 := (MB s.realCredId (by simp)).1; have b2 := (MB s.activeCredId (by simp)).1
        refine ⟨?_, Nat.lt_succ_of_lt x, L, fun k c a => ?_, fun k m => ?_, fun q a => ?_⟩
        · show (List.map _ (s.creds ++ [_])).Nodup; rw [List.map_append, List.map_cons, List.map_nil, (List.perm_append_singleton _ _).nodup_iff, List.nodup_cons]; exact ⟨nI, n⟩
        · rw [rh]; show 1 ≤ k ∧ k < s.nextId + 1 ∧ c.usage = (if s.realCredId = k then 1 else 0) + (if s.activeCredId = k then 1 else 0) + s.overrideStack.count k + (if some s.nextId = some k then 1 else 0) ∧ (some s.nextId = some k ↔ c.committed = false)
          by_cases y : k = s.nextId
          · subst y; have a := a.symm.trans ((A 0).2 nI); cases a
            rw [c0, if_neg (by omega), if_neg (by omega), if_pos rfl]; exact ⟨by omega, by omega, rfl, by simp⟩
          · have a := ((A k).1 y).symm.trans a; have u := U k c a; rw [rh, z] at u; rw [if_neg (show ¬ some s.nextId = some k from fun e => y (Option.some.inj e).symm)]; rw [if_neg (show ¬ (none : Option Nat) = some k by simp)] at u
            exact ⟨u.1, by omega, u.2.2.1, ⟨fun e => absurd (Option.some.inj e).symm y, fun e => by have := u.2.2.2.2 e; cases this⟩⟩
        · obtain ⟨c, a, b⟩ := M k m; exact ⟨c, ((A k).1 (Nat.ne_of_lt (MB k m).1)).trans a, b⟩
        · have a : some s.nextId = some q := a
          cases a; refine ⟨_, (A 0).2 nI, fun r w => ?_⟩; have w := ((A s.realCredId).1 (Nat.ne_of_lt b1)).symm.trans w; rw [e] at w; cases w; exact sr _
  | dropCapBset m =>
    simp only [stepCred]; split
    · exact h0
    · rename_i sid e; exact ed s _ sid e (fun _ => ⟨rfl, rfl, rfl⟩) (fun c b y => tc _ _ _ y) h0
  | setUid u =>
    simp only [stepCred]; split
    · exact h0
    · rename_i sid e; exact ed s _ sid e (fun _ => ⟨rfl, rfl, rfl⟩) (fun c b y => y) h0
  | commitCreds =>
    simp only [stepCred]; split
    · exact h0
    · rename_i z; have z : s.overrideStack = [] := by cases q : s.overrideStack with
        | nil => rfl
        | cons a t => rw [q] at z; exact (z rfl).elim
      split
      · exact h0
      · rename_i sid e; rw [z] at L; have L : s.activeCredId = s.realCredId := Option.some.inj L
        have ne : sid ≠ s.realCredId := fun y => (MB s.realCredId (by simp)).2 (by rw [e, y])
        obtain ⟨sc, g, _⟩ := S sid e
        refine ⟨?_, x, by rw [z]; rfl, fun k c a => ?_, fun k m => ?_, fun q a => (by cases a)⟩
        · exact nm sid fc (fun _ => rfl) _ (nm s.realCredId f2 (fun _ => rfl) _ n)
        · rw [rh]; show 1 ≤ k ∧ k < s.nextId ∧ c.usage = (if sid = k then 1 else 0) + (if sid = k then 1 else 0) + s.overrideStack.count k + (if (none : Option Nat) = some k then 1 else 0) ∧ ((none : Option Nat) = some k ↔ c.committed = false)
          rw [z, if_neg (show ¬ (none : Option Nat) = some k by simp), List.count_nil]
          obtain ⟨c1, a, r⟩ := hb sid k fc (fun _ => rfl) (mapCred s.realCredId f2 s.creds) c a; obtain ⟨c2, a, r'⟩ := hb s.realCredId k f2 (fun _ => rfl) s.creds c1 a
          have u := U k c2 a; rw [rh, e, L, z, List.count_nil] at u; refine ⟨u.1, u.2.1, ?_⟩
          rcases r with ⟨r1, r⟩ | ⟨r1, r⟩ <;> rcases r' with ⟨r2, r'⟩ | ⟨r2, r'⟩
          · omega
          · subst r; subst r'; subst r1; rw [if_neg (by omega), if_pos rfl] at u; refine ⟨?_, by simp [fc]⟩; rw [if_pos rfl]; show c1.usage + 1 = _; omega
          · subst r; subst r'; subst r2; rw [if_pos rfl, if_neg (fun y => ne (Option.some.inj y))] at u; rw [if_neg ne]; refine ⟨?_, ⟨fun y => (by cases y), fun y => absurd (Option.some.inj (u.2.2.2.2 y)) ne⟩⟩; show c2.usage - 2 = _; omega
          · subst r; subst r'; rw [if_neg (by omega), if_neg (fun y => r1 (Option.some.inj y).symm)] at u; rw [if_neg (by omega)]; exact ⟨u.2.2.1, ⟨fun y => (by cases y), fun y => absurd (Option.some.inj (u.2.2.2.2 y)).symm r1⟩⟩
        · have m : k = sid := by have m : k ∈ sid :: sid :: s.overrideStack := m; rw [z] at m; simpa using m
          subst m; refine ⟨_, hw k k fc (fun _ => rfl) _ _ (hw s.realCredId k f2 (fun _ => rfl) s.creds _ g), ?_⟩; rw [if_pos rfl]; rfl
  | overrideCreds t =>
    simp only [stepCred]; split
    · exact h0
    · rename_i tc' e; split
      · exact h0
      · rename_i z; have z : tc'.committed = true := by cases q : tc'.committed with
          | true => rfl
          | false => rw [q] at z; exact (z rfl).elim
        refine ⟨?_, x, ?_, fun k c a => ?_, fun k m => ?_, fun q a => ?_⟩
        · exact nm t fu (fun _ => rfl) _ n
        · show (t :: s.activeCredId :: s.overrideStack).getLast? = _; rw [List.getLast?_cons_cons]; exact L
        · obtain ⟨c0, a, r⟩ := hb t k fu (fun _ => rfl) s.creds _ a; have u := U k c0 a; rw [rh] at u
          rw [rh]; show 1 ≤ k ∧ k < s.nextId ∧ c.usage = (if s.realCredId = k then 1 else 0) + (if t = k then 1 else 0) + (s.activeCredId :: s.overrideStack).count k + (if s.stagedCredId = some k then 1 else 0) ∧ (s.stagedCredId = some k ↔ c.committed = false)
          rw [List.count_cons]; simp only [beq_iff_eq]; rcases r with ⟨r1, r⟩ | ⟨r1, r⟩
          · subst r; refine ⟨u.1, u.2.1, ?_, u.2.2.2⟩; rw [if_pos r1.symm]; show c0.usage + 1 = _; omega
          · subst r; refine ⟨u.1, u.2.1, ?_, u.2.2.2⟩; rw [if_neg (show ¬ t = k from fun y => r1 y.symm)]; omega
        · have : ∃ c, getCred k s.creds = some c ∧ c.committed = true := by
            have m : k ∈ s.realCredId :: t :: s.activeCredId :: s.overrideStack := m
            rcases List.mem_cons.1 m with m | m
            · exact M k (by rw [m]; simp)
            · rcases List.mem_cons.1 m with m | m
              · rw [m]; exact ⟨_, e, z⟩
              · exact M k (List.mem_cons_of_mem _ m)
          obtain ⟨c, a, b⟩ := this; refine ⟨_, hw t k fu (fun _ => rfl) s.creds _ a, ?_⟩; split <;> exact b
        · obtain ⟨sc, b, d⟩ := S q a; refine ⟨_, hw t q fu (fun _ => rfl) s.creds _ b, fun rc w => ?_⟩
          obtain ⟨c0, w, r⟩ := hb t s.realCredId fu (fun _ => rfl) s.creds _ w; have d := d _ w
          rcases r with ⟨_, r⟩ | ⟨_, r⟩ <;> subst r <;> split <;> exact d
  | revertCreds =>
    simp only [stepCred]; split
    · exact h0
    · rename_i p rest e; rw [e] at L M
      refine ⟨?_, x, ?_, fun k c a => ?_, fun k m => ?_, fun q a => ?_⟩
      · exact nm s.activeCredId fd (fun _ => rfl) _ n
      · rw [List.getLast?_cons_cons] at L; exact L
      · obtain ⟨c0, a, r⟩ := hb s.activeCredId k fd (fun _ => rfl) s.creds _ a; have u := U k c0 a; rw [rh, e, List.count_cons] at u; simp only [beq_iff_eq] at u
        rw [rh]; show 1 ≤ k ∧ k < s.nextId ∧ c.usage = (if s.realCredId = k then 1 else 0) + (if p = k then 1 else 0) + rest.count k + (if s.stagedCredId = some k then 1 else 0) ∧ (s.stagedCredId = some k ↔ c.committed = false)
        rcases r with ⟨r1, r⟩ | ⟨r1, r⟩
        · subst r; refine ⟨u.1, u.2.1, ?_, u.2.2.2⟩; rw [if_pos (show s.activeCredId = k from r1.symm)] at u; show c0.usage - 1 = _; omega
        · subst r; refine ⟨u.1, u.2.1, ?_, u.2.2.2⟩; rw [if_neg (show ¬ s.activeCredId = k from fun y => r1 y.symm)] at u; omega
      · obtain ⟨c, a, b⟩ := M k (by rcases List.mem_cons.1 (show k ∈ s.realCredId :: p :: rest from m) with m | m
                                    · rw [m]; simp
                                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
        refine ⟨_, hw s.activeCredId k fd (fun _ => rfl) s.creds _ a, ?_⟩; split <;> exact b
      · obtain ⟨sc, b, d⟩ := S q a; refine ⟨_, hw s.activeCredId q fd (fun _ => rfl) s.creds _ b, fun rc w => ?_⟩
        obtain ⟨c0, w, r⟩ := hb s.activeCredId s.realCredId fd (fun _ => rfl) s.creds _ w; have d := d _ w
        rcases r with ⟨_, r⟩ | ⟨_, r⟩ <;> subst r <;> split <;> exact d
theorem k1 (l : List CredObj) (i k : Nat) (c : CredObj) (f : CredObj → CredObj) (hf : ∀ c, (f c).id = c.id) (g : getCred k l = some c) (m : c.committed = true) (h : k = i → (f c).committed = true ∧ (f c).uid = c.uid ∧ (f c).capBset = c.capBset) : ∃ c', getCred k (mapCred i f l) = some c' ∧ c'.committed = true ∧ c'.uid = c.uid ∧ c'.capBset = c.capBset := by
  refine ⟨_, hw i k f hf l c g, ?_⟩; split
  · rename_i e; exact h e
  · exact ⟨m, rfl, rfl⟩
theorem kp (s : CredState) (op : CredOp) (k : Nat) (c : CredObj) (h : ValidCred s) (g : getCred k s.creds = some c) (m : c.committed = true) : ∃ c', getCred k (stepCred s op).creds = some c' ∧ c'.committed = true ∧ c'.uid = c.uid ∧ c'.capBset = c.capBset := by
  have T : ∃ c', getCred k s.creds = some c' ∧ c'.committed = true ∧ c'.uid = c.uid ∧ c'.capBset = c.capBset := ⟨c, g, m, rfl, rfl⟩
  have q := gk _ _ _ g; have v := h.2.2.2.1 c q.2; rw [q.1] at v
  have ns : ∀ sid, s.stagedCredId = some sid → k ≠ sid := fun sid e y => by rw [v.2.2.2.1 (by rw [e, y])] at m; cases m
  cases op with
  | prepareCreds => simp only [stepCred]; split
                    · exact T
                    · split
                      · exact T
                      · exact ⟨c, ((ap k _ _).1 (Nat.ne_of_lt v.2.1)).trans g, m, rfl, rfl⟩
  | dropCapBset x => simp only [stepCred]; split
                     · exact T
                     · rename_i sid e; exact k1 s.creds sid k c (fun c => { c with capBset := maskClear c.capBset x }) (fun _ => rfl) g m (fun y => absurd y (ns _ e))
  | setUid x => simp only [stepCred]; split
                · exact T
                · rename_i sid e; exact k1 s.creds sid k c (fun c => { c with uid := x }) (fun _ => rfl) g m (fun y => absurd y (ns _ e))
  | commitCreds => simp only [stepCred]; split
                   · exact T
                   · split
                     · exact T
                     · obtain ⟨c1, a, b, d, e⟩ := k1 s.creds s.realCredId k c (fun c => { c with usage := c.usage - 2 }) (fun _ => rfl) g m (fun _ => ⟨m, rfl, rfl⟩)
                       rename_i sid _; obtain ⟨c2, a2, b2, d2, e2⟩ := k1 _ sid k c1 (fun c => { c with usage := c.usage + 1, committed := true }) (fun _ => rfl) a b (fun _ => ⟨rfl, rfl, rfl⟩)
                       exact ⟨c2, a2, b2, d2.trans d, e2.trans e⟩
  | overrideCreds _ => simp only [stepCred]; split
                       · exact T
                       · split
                         · exact T
                         · exact k1 s.creds _ k c fu (fun _ => rfl) g m (fun _ => ⟨m, rfl, rfl⟩)
  | revertCreds => simp only [stepCred]; split
                   · exact T
                   · exact k1 s.creds _ k c fd (fun _ => rfl) g m (fun _ => ⟨m, rfl, rfl⟩)
theorem m2 (i : Nat) (l : List CredObj) : mapCred i (fun c => { c with usage := c.usage - 1 }) (mapCred i (fun c => { c with usage := c.usage + 1 }) l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => by_cases z : (a.id == i) = true
                   · simp only [mapCred, if_pos z, Nat.add_sub_cancel]
                   · simp only [mapCred, if_neg z, ih]
theorem ov (s : CredState) (t : Nat) (c : CredObj) (g : getCred t s.creds = some c) (m : c.committed = true) (p : 0 < c.usage) : (stepCred (stepCred s (.overrideCreds t)) .revertCreds).creds = s.creds := by
  have z : ¬ (!c.committed || c.usage == 0) = true := by rw [m]; simp; omega
  simp only [stepCred, g, if_neg z]; exact m2 _ _
def W (b : Nat) (s : CredState) : Prop := (∀ k ∈ s.creds.map (·.id), k < s.nextId) ∧ (∀ c, getCred s.realCredId s.creds = some c → maskSubset c.capBset b = true) ∧ (∀ q c, s.stagedCredId = some q → getCred q s.creds = some c → maskSubset c.capBset b = true)
theorem w0 (b i k : Nat) (f : CredObj → CredObj) (l : List CredObj) (hf : ∀ c, (f c).id = c.id) (hc : ∀ c, maskSubset c.capBset b = true → maskSubset (f c).capBset b = true) (h : ∀ c, getCred k l = some c → maskSubset c.capBset b = true) : ∀ c, getCred k (mapCred i f l) = some c → maskSubset c.capBset b = true := by
  intro c g; obtain ⟨c0, g1, r⟩ := hb _ _ _ hf _ _ g; rcases r with ⟨_, r⟩ | ⟨_, r⟩ <;> subst r
  · exact hc _ (h _ g1)
  · exact h _ g1
theorem w1 (b : Nat) (s : CredState) (op : CredOp) (h : W b s) : W b (stepCred s op) := by
  have h0 := h; obtain ⟨B, R, S⟩ := h
  have E : ∀ i f, (∀ c : CredObj, (f c).id = c.id) → ∀ k ∈ (mapCred i f s.creds).map (·.id), k < s.nextId := fun i f hf => by rw [ma i f hf]; exact B
  cases op with
  | prepareCreds => simp only [stepCred]; split
                    · exact h0
                    · split
                      · exact h0
                      · rename_i rc e
                        have nI : s.nextId ∉ s.creds.map (·.id) := fun m => Nat.lt_irrefl _ (B _ m)
                        have A := fun k => ap k s.creds { id := s.nextId, uid := rc.uid, capBset := rc.capBset, usage := 1, committed := false }
                        have q := gk _ _ _ e; have rl := B _ (List.mem_map.2 ⟨rc, q.2, q.1⟩)
                        refine ⟨fun k m => ?_, fun c g => R c (((A _).1 (Nat.ne_of_lt rl)).symm.trans g), fun y c a g => ?_⟩
                        · show k < s.nextId + 1; simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at m; rcases m with m | m
                          · exact Nat.lt_succ_of_lt (B k m)
                          · rw [m]; exact Nat.lt_succ_self _
                        · have a : some s.nextId = some y := a
                          cases a; have g := g.symm.trans ((A 0).2 nI); cases g; exact R rc e
  | dropCapBset x => simp only [stepCred]; split
                     · exact h0
                     · exact ⟨E _ (fun c => { c with capBset := maskClear c.capBset x }) (fun _ => rfl), w0 _ _ _ (fun c => { c with capBset := maskClear c.capBset x }) _ (fun _ => rfl) (fun c y => tc _ _ _ y) R, fun q c a => w0 _ _ _ (fun c => { c with capBset := maskClear c.capBset x }) _ (fun _ => rfl) (fun c y => tc _ _ _ y) (fun c => S q c a) c⟩
  | setUid x => simp only [stepCred]; split
                · exact h0
                · exact ⟨E _ (fun c => { c with uid := x }) (fun _ => rfl), w0 _ _ _ (fun c => { c with uid := x }) _ (fun _ => rfl) (fun c y => y) R, fun q c a => w0 _ _ _ (fun c => { c with uid := x }) _ (fun _ => rfl) (fun c y => y) (fun c => S q c a) c⟩
  | commitCreds => simp only [stepCred]; split
                   · exact h0
                   · split
                     · exact h0
                     · rename_i sid e; refine ⟨?_, w0 _ _ _ fc _ (fun _ => rfl) (fun c y => y) (w0 _ _ _ f2 _ (fun _ => rfl) (fun c y => y) (fun c => S sid c e)), fun q c a => (by cases a)⟩
                       intro k m; have m : k ∈ (mapCred sid fc (mapCred s.realCredId f2 s.creds)).map (·.id) := m
                       rw [ma sid fc (fun _ => rfl)] at m; exact E _ f2 (fun _ => rfl) k m
  | overrideCreds _ => simp only [stepCred]; split
                       · exact h0
                       · split
                         · exact h0
                         · exact ⟨E _ fu (fun _ => rfl), w0 _ _ _ fu _ (fun _ => rfl) (fun c y => y) R, fun q c a => w0 _ _ _ fu _ (fun _ => rfl) (fun c y => y) (fun c => S q c a) c⟩
  | revertCreds => simp only [stepCred]; split
                   · exact h0
                   · exact ⟨E _ fd (fun _ => rfl), w0 _ _ _ fd _ (fun _ => rfl) (fun c y => y) R, fun q c a => w0 _ _ _ fd _ (fun _ => rfl) (fun c y => y) (fun c => S q c a) c⟩
theorem w2 (b : Nat) (ops : List CredOp) : ∀ s, W b s → W b (runCred s ops) := by
  induction ops with
  | nil => exact fun _ h => h
  | cons a t ih => exact fun s h => ih _ (w1 b s a h)
theorem w3 (s : CredState) (ops : List CredOp) (r r' : CredObj) (h : ValidCred s) (g : getCred s.realCredId s.creds = some r) (g' : getCred (runCred s ops).realCredId (runCred s ops).creds = some r') : maskSubset r'.capBset r.capBset = true := by
  refine (w2 r.capBset ops s ⟨fun k m => ?_, fun c a => ?_, fun q c a a' => h.2.2.2.2.2.2 q c r a a' g⟩).2.1 r' g'
  · obtain ⟨c, m, e⟩ := List.mem_map.1 m; rw [← e]; exact (h.2.2.2.1 c m).2.1
  · rw [g] at a; cases a; exact sr _
--nohint nn
--nohint sr
--nohint tc
--nohint gk
--nohint gu
--nohint mg
--nohint ma
--nohint hb
--nohint hw
--nohint ap
--nohint V2
--nohint v2
--nohint ii
--nohint rh
--nohint ed
--nohint k1
--nohint kp
--nohint m2
--nohint ov
--nohint W
--nohint w0
--nohint w1
--nohint w2
--nohint w3
--nohint



theorem run_ok (ops : List CredOp) : ∀ s, V2 s → V2 (runCred s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initCap : Nat) : V2 (initCred initCap) := by
  first | (simp [V2, initCred, maskSubset, maskClear, NoDupNat, getCred, mapCred, refHolders, ValidCred, getCred_mem, getCred_none, getCred_isNone, mapCred_mem, mapCred_same, mapCred_other, mapCred_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCred_gs, getCred_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCred_id, mapCred_yw, mapCred_getCred_fs, mapCred_getCred_fo, mapCred_NoDupNat_yk, getCred_pk, nm]; done) | grind [V2, initCred, maskSubset, maskClear, NoDupNat, getCred, mapCred, refHolders, ValidCred, getCred_mem, getCred_none, getCred_isNone, mapCred_mem, mapCred_same, mapCred_other, mapCred_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCred_gs, getCred_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCred_id, mapCred_yw, mapCred_getCred_fs, mapCred_getCred_fo, mapCred_NoDupNat_yk, getCred_pk, nm] | (simp [V2, initCred, maskSubset, maskClear, NoDupNat, getCred, mapCred, refHolders, ValidCred, getCred_mem, getCred_none, getCred_isNone, mapCred_mem, mapCred_same, mapCred_other, mapCred_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCred_gs, getCred_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCred_id, mapCred_yw, mapCred_getCred_fs, mapCred_getCred_fo, mapCred_NoDupNat_yk, getCred_pk, nm]; omega)
theorem reach_ok (initCap : Nat) (ops : List CredOp) : V2 (runCred (initCred initCap) ops) := run_ok ops _ (init_ok initCap)
grind_pattern reach_ok => runCred (initCred initCap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i c ops ; have q := v2 _ (run_ok ops _ (ii c)); exact q.1
  · rename_i c ops ; have q := v2 _ (run_ok ops _ (ii c)); exact q.2.1
  · rename_i c ops e; have q := v2 _ (run_ok ops _ (ii c)); exact q.2.2.1 e
  · rename_i c ops x m; have q := v2 _ (run_ok ops _ (ii c)); exact (q.2.2.2.1 x m).1
  · rename_i c ops x m; have q := v2 _ (run_ok ops _ (ii c)); exact (q.2.2.2.1 x m).2.1
  · rename_i c ops x m; have q := v2 _ (run_ok ops _ (ii c)); exact (q.2.2.2.1 x m).2.2.1
  · rename_i c ops x m; have q := v2 _ (run_ok ops _ (ii c)); exact (q.2.2.2.1 x m).2.2.2
  · rename_i c ops ; have q := v2 _ (run_ok ops _ (ii c)); exact q.2.2.2.2.1
  · rename_i c ops ; have q := v2 _ (run_ok ops _ (ii c)); exact q.2.2.2.2.2.1
  · rename_i c ops x y z u v w; have q := v2 _ (run_ok ops _ (ii c)); exact q.2.2.2.2.2.2 x y z u v w
  · exact kp _ _ _ _ (by assumption) (by assumption) (by assumption)
  · grind [V2, stepCred, maskSubset, maskClear, NoDupNat, getCred, mapCred, refHolders, ValidCred, getCred_mem, getCred_none, getCred_isNone, mapCred_mem, mapCred_same, mapCred_other, mapCred_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCred_gs, getCred_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCred_id, mapCred_yw, mapCred_getCred_fs, mapCred_getCred_fo, mapCred_NoDupNat_yk, getCred_pk, nm]
  · grind [V2, stepCred, maskSubset, maskClear, NoDupNat, getCred, mapCred, refHolders, ValidCred, getCred_mem, getCred_none, getCred_isNone, mapCred_mem, mapCred_same, mapCred_other, mapCred_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCred_gs, getCred_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCred_id, mapCred_yw, mapCred_getCred_fs, mapCred_getCred_fo, mapCred_NoDupNat_yk, getCred_pk, nm]
  · grind [V2, stepCred, maskSubset, maskClear, NoDupNat, getCred, mapCred, refHolders, ValidCred, getCred_mem, getCred_none, getCred_isNone, mapCred_mem, mapCred_same, mapCred_other, mapCred_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCred_gs, getCred_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCred_id, mapCred_yw, mapCred_getCred_fs, mapCred_getCred_fo, mapCred_NoDupNat_yk, getCred_pk, nm]
  · grind [V2, stepCred, maskSubset, maskClear, NoDupNat, getCred, mapCred, refHolders, ValidCred, getCred_mem, getCred_none, getCred_isNone, mapCred_mem, mapCred_same, mapCred_other, mapCred_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCred_gs, getCred_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCred_id, mapCred_yw, mapCred_getCred_fs, mapCred_getCred_fo, mapCred_NoDupNat_yk, getCred_pk, nm]
  · exact ov _ _ _ (by assumption) (by assumption) (by assumption)
  · rename_i s ops r r' h g g'; exact w3 s ops r r' h g g'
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
