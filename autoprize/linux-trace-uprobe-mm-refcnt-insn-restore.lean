/-
  AutoPrize (autoprize.org), problem linux-trace-uprobe-mm-refcnt-insn-restore
  Accepted 2026-12-31, proof id 61271, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getConsumer_mem (k : Nat) (l : List UprobeConsumer) (e : UprobeConsumer) (h : getConsumer k l = some e) : e ∈ l ∧ e.cid = k := by
  induction l <;> first | grind [getConsumer] | grind (splits := 20) [getConsumer, Option.isSome]
theorem getConsumer_none (k : Nat) (l : List UprobeConsumer) (h : getConsumer k l = none) : ∀ e ∈ l, e.cid ≠ k := by
  induction l <;> first | grind [getConsumer] | grind (splits := 20) [getConsumer, Option.isSome]
theorem getConsumer_isNone (k : Nat) (l : List UprobeConsumer) (h : (getConsumer k l).isSome = false) : getConsumer k l = none := by
  induction l <;> first | grind [getConsumer, Option.isSome] | grind (splits := 20) [getConsumer, Option.isSome, Option.isSome]
theorem removeConsumer_len (k : Nat) (l : List UprobeConsumer) (e : UprobeConsumer) (h : getConsumer k l = some e) : (removeConsumer k l).length + 1 = l.length := by
  induction l <;> first | grind [getConsumer, removeConsumer] | grind (splits := 20) [getConsumer, removeConsumer, Option.isSome]
theorem removeConsumer_mem (k : Nat) (l : List UprobeConsumer) (x : UprobeConsumer) (h : x ∈ removeConsumer k l) : x ∈ l := by
  induction l <;> first | grind [removeConsumer] | grind (splits := 20) [removeConsumer, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setSlot_len_le (mmId vaddr : Nat) (f : InsnSlot → InsnSlot) (l : List InsnSlot) : (setSlot mmId vaddr f l).length ≤ l.length := by
  induction l <;> first | grind [setSlot] | grind (splits := 20) [setSlot, Option.isSome]
theorem setSlot_len_eq (mmId vaddr : Nat) (f : InsnSlot → InsnSlot) (l : List InsnSlot) : (setSlot mmId vaddr f l).length = l.length := by
  induction l <;> first | grind [setSlot] | grind (splits := 20) [setSlot, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getSlot_gs (mmId vaddr : Nat) (l : List InsnSlot) (x : InsnSlot) (h : getSlot mmId vaddr l = some x) : x ∈ l ∧ (x.mmId == mmId && x.vaddr == vaddr) := by
  induction l <;> first | grind [getSlot] | grind (splits := 20) [getSlot, Option.isSome]
theorem getSlot_gn (mmId vaddr : Nat) (l : List InsnSlot) (h : getSlot mmId vaddr l = none) : ∀ x ∈ l, ¬(x.mmId == mmId && x.vaddr == vaddr) := by
  induction l <;> first | grind [getSlot] | grind (splits := 20) [getSlot, Option.isSome]
theorem getConsumer_gs (cid : Nat) (l : List UprobeConsumer) (x : UprobeConsumer) (h : getConsumer cid l = some x) : x ∈ l ∧ (x.cid == cid) := by
  induction l <;> first | grind [getConsumer] | grind (splits := 20) [getConsumer, Option.isSome]
theorem getConsumer_gn (cid : Nat) (l : List UprobeConsumer) (h : getConsumer cid l = none) : ∀ x ∈ l, ¬(x.cid == cid) := by
  induction l <;> first | grind [getConsumer] | grind (splits := 20) [getConsumer, Option.isSome]
theorem removeConsumer_gm (cid : Nat) (l : List UprobeConsumer) (x : UprobeConsumer) (h : x ∈ removeConsumer cid l) : x ∈ l := by
  induction l <;> first | grind [removeConsumer] | grind (splits := 20) [removeConsumer, Option.isSome]
theorem removeConsumer_gk (cid : Nat) (l : List UprobeConsumer) (x : UprobeConsumer) (h : x ∈ l) (hc : ¬(x.cid == cid)) : x ∈ removeConsumer cid l := by
  induction l <;> first | grind [removeConsumer] | grind (splits := 20) [removeConsumer, Option.isSome]
theorem removeConsumer_getConsumer_gl (cid : Nat) (l : List UprobeConsumer) (h : (getConsumer cid l).isSome = true) : (removeConsumer cid l).length + 1 = l.length := by
  induction l <;> first | grind [removeConsumer, getConsumer, Option.isSome] | grind (splits := 20) [removeConsumer, getConsumer, Option.isSome, Option.isSome]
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
theorem NoDupNat_cid_ap_id (a : UprobeConsumer) (l : List UprobeConsumer) (h : NoDupNat (l.map (·.cid))) (h2 : ∀ x ∈ l, x.cid ≠ a.cid) : NoDupNat ((l ++ [a]).map (·.cid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeConsumer_cid_s_hh (cid : Nat) (l : List UprobeConsumer) : ((removeConsumer cid l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [removeConsumer]
  | cons a0 t ih =>
    simp only [removeConsumer, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cid_removeConsumer_id (cid : Nat) (l : List UprobeConsumer) (h : NoDupNat (l.map (·.cid))) : NoDupNat ((removeConsumer cid l).map (·.cid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeConsumer_cid_s_hh cid l)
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
theorem NoDupNat_UprobeConsumer_cid_uq_hh (l : List UprobeConsumer) (hn : NoDupNat (l.map (·.cid))) (x y : UprobeConsumer) (hx : x ∈ l) (hy : y ∈ l) (e : x.cid = y.cid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_UprobeConsumer_cid_ax_hh (l : List UprobeConsumer) (a : UprobeConsumer) (hn : NoDupNat (l.map (·.cid))) (h : ∀ y ∈ l, y.cid ≠ a.cid) : NoDupNat ((l ++ [a]).map (·.cid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setSlot_yw (mmId0 vaddr0 : Nat) (f0 : InsnSlot → InsnSlot) (l : List InsnSlot) (x : InsnSlot) (h : x ∈ setSlot mmId0 vaddr0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.mmId = mmId0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setSlot] at h
  | cons a0 t ih => simp only [setSlot] at h; grind
theorem setSlot_yz_hh (mmId0 vaddr0 : Nat) (f0 : InsnSlot → InsnSlot) (l : List InsnSlot) (h : ∀ y ∈ l, y.mmId ≠ mmId0) : setSlot mmId0 vaddr0 f0 l = l := by
  induction l with
  | nil => simp [setSlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setSlot, *]
theorem getSlot_pk_hh (mmId0 vaddr0 : Nat) (l : List InsnSlot) (e : InsnSlot) (h : getSlot mmId0 vaddr0 l = some e) : e ∈ l ∧ (e.mmId == mmId0 && e.vaddr == vaddr0) := by
  induction l generalizing e with
  | nil => simp [getSlot] at h
  | cons a0 t ih => first | grind [getSlot] | (simp only [getSlot] at h; (repeat' split at h) <;> grind)
grind_pattern getSlot_pk_hh => getSlot mmId0 vaddr0 l, some e
theorem getSlot_pk (mmId0 vaddr0 : Nat) (l : List InsnSlot) (e : InsnSlot) (h : getSlot mmId0 vaddr0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getSlot] at h
  | cons a0 t ih => first | grind [getSlot] | (simp only [getSlot] at h; (repeat' split at h) <;> grind)
theorem getConsumer_pk_hh (cid0 : Nat) (l : List UprobeConsumer) (e : UprobeConsumer) (h : getConsumer cid0 l = some e) : e ∈ l ∧ (e.cid == cid0) := by
  induction l generalizing e with
  | nil => simp [getConsumer] at h
  | cons a0 t ih => first | grind [getConsumer] | (simp only [getConsumer] at h; (repeat' split at h) <;> grind)
grind_pattern getConsumer_pk_hh => getConsumer cid0 l, some e
theorem getConsumer_pk (cid0 : Nat) (l : List UprobeConsumer) (e : UprobeConsumer) (h : getConsumer cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getConsumer] at h
  | cons a0 t ih => first | grind [getConsumer] | (simp only [getConsumer] at h; (repeat' split at h) <;> grind)
theorem setSlot_mp_hh (mmId0 vaddr0 : Nat) (f0 : InsnSlot → InsnSlot) (l : List InsnSlot) : setSlot mmId0 vaddr0 f0 l = l.map (fun y => (if y.mmId == mmId0 && y.vaddr == vaddr0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setSlot, List.map_cons, ih]
theorem setSlot_mp_e_hh (mmId0 vaddr0 : Nat) (f0 : InsnSlot → InsnSlot) (l : List InsnSlot) (x : InsnSlot) (h : x ∈ setSlot mmId0 vaddr0 f0 l) : ∃ y ∈ l, x = (if y.mmId == mmId0 && y.vaddr == vaddr0 then f0 y else y) := by
  rw [setSlot_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setSlot_mp_e_hh => x ∈ setSlot mmId0 vaddr0 f0 l
theorem removeConsumer_rz_hh (cid0 : Nat) (l : List UprobeConsumer) (h : ∀ y ∈ l, y.cid ≠ cid0) : removeConsumer cid0 l = l := by
  induction l with
  | nil => simp [removeConsumer]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeConsumer, *]
theorem removeConsumer_rk_hh (cid0 : Nat) (l : List UprobeConsumer) (hn : (l.map (·.cid)).Nodup) (x : UprobeConsumer) : x ∈ removeConsumer cid0 l ↔ x ∈ l ∧ x.cid ≠ cid0 := by
  induction l with
  | nil => simp [removeConsumer]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeConsumer_rz_hh cid0 t; have hm : ∀ y ∈ t, y.cid ≠ a0.cid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.cid = cid0
    · have w := hz (by rw [← c]; exact hm); simp [removeConsumer, c, w]; grind
    · simp [removeConsumer, c, i]; grind
theorem List_length_removeConsumer_rm_hh  (cid0 : Nat) (l : List UprobeConsumer) (e : UprobeConsumer) (hn : (l.map (·.cid)).Nodup) (hm : e ∈ l) (hk : e.cid = cid0) : List.length  (removeConsumer cid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeConsumer_rz_hh cid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeConsumer, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cid = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeConsumer, List.length_cons, c] at *; omega
theorem removeConsumer_NoDupNat_ri (cid0 : Nat) (l : List UprobeConsumer) (hn : NoDupNat (l.map (·.cid))) (x : UprobeConsumer) (h : x ∈ removeConsumer cid0 l) : x ∈ l ∧ x.cid ≠ cid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeConsumer_rk_hh _ l hn x).1 h
theorem List_length_removeConsumer_NoDupNat_rp_hh  (cid0 : Nat) (l : List UprobeConsumer) (e : UprobeConsumer) (hn : NoDupNat (l.map (·.cid))) (hm : e ∈ l) (hk : e.cid = cid0) : List.length  (removeConsumer cid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeConsumer_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeConsumer_NoDupNat_rp_hh => List.length  (removeConsumer cid0 l), e ∈ l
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
theorem c_gn (i : Nat) (l : List UprobeConsumer) (h : getConsumer i l = none) : ∀ r ∈ l, r.cid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getConsumer] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem c_gk (i : Nat) (l : List UprobeConsumer) (h : getConsumer i l = none) : i ∉ l.map (·.cid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact c_gn i l h x m q
theorem p_nd (l : List (Nat × Nat)) : NoDupPair l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem p_na (l : List (Nat × Nat)) (k : Nat × Nat) (h : NoDupPair l) (g : k ∉ l) : NoDupPair (l ++ [k]) :=
  (p_nd _).2 (List.pairwise_append.2 ⟨(p_nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem p_ns (l r : List (Nat × Nat)) (h : NoDupPair l) (g : r.Sublist l) : NoDupPair r := (p_nd _).2 (((p_nd _).1 h).sublist g)
def ky (x : InsnSlot) : Nat × Nat := (x.mmId, x.vaddr)
def gP (i : Nat × Nat) : List InsnSlot → Option InsnSlot | [] => none | a :: t => if ky a == i then some a else gP i t
def uP (i : Nat × Nat) (f : InsnSlot → InsnSlot) : List InsnSlot → List InsnSlot | [] => [] | a :: t => (if ky a == i then f a else a) :: uP i f t
theorem kb (x : InsnSlot) (a b : Nat) : (x.mmId == a && x.vaddr == b) = (ky x == (a, b)) := Bool.eq_iff_iff.2 (by simp [ky])
theorem e1 (a b : Nat) (l : List InsnSlot) : getSlot a b l = gP (a, b) l := by
  induction l with
  | nil => rfl
  | cons x t ih => simp only [getSlot, gP, ih, kb]
theorem e2 (a b : Nat) (f : InsnSlot → InsnSlot) (l : List InsnSlot) : setSlot a b f l = uP (a, b) f l := by
  induction l with
  | nil => rfl
  | cons x t ih => simp only [setSlot, uP, ih, kb]
def cn (g : InsnSlot → Nat) : List InsnSlot → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : InsnSlot → Nat) (l : List InsnSlot) (x : InsnSlot) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat × Nat) (f : InsnSlot → InsnSlot) (l : List InsnSlot) (h : i ∉ l.map ky) : uP i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [uP]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat × Nat) (f : InsnSlot → InsnSlot) (l : List InsnSlot) (p : InsnSlot) (h : gP i l = some p) (n : NoDupPair (l.map ky)) (hk : (ky (f p)) = (ky p)) : (p ∈ l ∧ (ky p) = i) ∧ (uP i f l).map ky = l.map ky ∧ (∀ x ∈ uP i f l, x = f p ∨ (x ∈ l ∧ (ky x) ≠ i)) ∧ (∀ g : InsnSlot → Nat, cn g (uP i f l) + g p = cn g l + g (f p)) ∧ gP i (uP i f l) = some (f p) ∧ f p ∈ uP i f l ∧ ∀ y ∈ l, (ky y) ≠ i → y ∈ uP i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [gP] at h; simp only [uP]; split at h
    · rename_i z; cases h; have z' : (ky p) = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [gP]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : (ky a) ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [gP]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat × Nat) (l : List InsnSlot) (h : gP i l = none) : ∀ r ∈ l, (ky r) ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [gP] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat × Nat) (l : List InsnSlot) (h : gP i l = none) : i ∉ l.map ky := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List InsnSlot) (h : NoDupPair (l.map ky)) (d : InsnSlot) (m : d ∈ l) : gP (ky d) l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [gP]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def rf (x : InsnSlot) : Nat := x.consumerRefcnt
def ins (x : InsnSlot) : Nat := if x.bpInstalled then 1 else 0
def AT (a b : Nat) (c : UprobeConsumer) : Nat := if c.mmId == a && c.vaddr == b then 1 else 0
def CC (a b : Nat) : List UprobeConsumer → Nat | [] => 0 | c :: t => AT a b c + CC a b t
theorem f1 (a b : Nat) (l : List UprobeConsumer) : countConsumersAt a b l = CC a b l := by
  have : ∀ k, l.foldl (fun acc c => acc + if c.mmId == a && c.vaddr == b then 1 else 0) k = k + CC a b l := by
    induction l with
    | nil => intro k; rfl
    | cons c t ih => intro k; rw [List.foldl_cons, ih]; simp only [CC, AT]; omega
  exact (this 0).trans (Nat.zero_add _)
theorem f2 (l : List InsnSlot) : totalSlotRefs l = cn rf l := by
  have : ∀ k, l.foldl (fun acc sl => acc + sl.consumerRefcnt) k = k + cn rf l := by
    induction l with
    | nil => intro k; rfl
    | cons c t ih => intro k; rw [List.foldl_cons, ih]; simp only [cn, rf]; omega
  exact (this 0).trans (Nat.zero_add _)
theorem f3 (l : List InsnSlot) : countInstalled l = cn ins l := by
  have : ∀ k, l.foldl (fun acc sl => acc + if sl.bpInstalled then 1 else 0) k = k + cn ins l := by
    induction l with
    | nil => intro k; rfl
    | cons c t ih => intro k; rw [List.foldl_cons, ih]; simp only [cn, ins]; omega
  exact (this 0).trans (Nat.zero_add _)
theorem cp (a b : Nat) (l : List UprobeConsumer) (c : UprobeConsumer) : CC a b (l ++ [c]) = CC a b l + AT a b c := by
  induction l with
  | nil => simp [CC]
  | cons x t ih => simp only [List.cons_append, CC, ih]; omega
theorem c0 (a b : Nat) (l : List UprobeConsumer) (h : ∀ c ∈ l, (c.mmId, c.vaddr) ≠ (a, b)) : CC a b l = 0 := by
  induction l with
  | nil => rfl
  | cons c t ih => have k := h c List.mem_cons_self; simp only [CC, AT]; rw [if_neg (by simpa using k), ih fun c m => h c (List.mem_cons_of_mem _ m)]
theorem cr (i : Nat) (l : List UprobeConsumer) (c : UprobeConsumer) (h : getConsumer i l = some c) : c ∈ l ∧ (removeConsumer i l).Sublist l ∧ (removeConsumer i l).length + 1 = l.length ∧ ∀ a b, CC a b l = CC a b (removeConsumer i l) + AT a b c := by
  induction l with
  | nil => cases h
  | cons x t ih =>
    simp only [getConsumer] at h; simp only [removeConsumer]; split at h
    · rename_i z; cases h; rw [if_pos z]; exact ⟨List.mem_cons_self, List.sublist_cons_self _ _, rfl, fun a b => Nat.add_comm _ _⟩
    · rename_i z; rw [if_neg z]; obtain ⟨i1, i2, i3, i4⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ i1, i2.cons_cons x, by simp only [List.length_cons]; omega, fun a b => by simp only [CC, i4 a b]; omega⟩
theorem cf (g : InsnSlot → Nat) (p : InsnSlot → Bool) (l : List InsnSlot) (h : ∀ x ∈ l, p x = false → g x = 0) : cn g (l.filter p) = cn g l := by
  induction l with
  | nil => rfl
  | cons a t ih => have k := ih fun x m => h x (List.mem_cons_of_mem _ m); have k2 := h a List.mem_cons_self; rw [List.filter_cons]; split
                   · simp only [cn, k]
                   · rename_i z; simp only [cn, k, k2 (Bool.eq_false_iff.2 z), Nat.zero_add]
def SV (C : List UprobeConsumer) (x : InsnSlot) : Prop := x.origInsn ≠ swbpInsn ∧ x.consumerRefcnt = CC x.mmId x.vaddr C ∧ (x.bpInstalled = true ↔ x.consumerRefcnt > 0) ∧ (x.bpInstalled = true → x.curInsn = swbpInsn) ∧ (x.bpInstalled = false → x.curInsn = x.origInsn)
def K (S : List InsnSlot) (C : List UprobeConsumer) (a b : Nat) : Prop := NoDupPair (S.map ky) ∧ NoDupNat (C.map (·.cid)) ∧ cn rf S = C.length ∧ a = b + cn ins S ∧ (∀ x ∈ S, SV C x) ∧ ∀ c ∈ C, (c.mmId, c.vaddr) ∈ S.map ky
theorem kv (s : UprobeState) : ValidUprobe s ↔ K s.slots s.consumers s.installCount s.restoreCount := by
  unfold ValidUprobe K; rw [f2, f3]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x => imp_congr Iff.rfl (by unfold SV; rw [f1])) (forall_congr' fun c => imp_congr Iff.rfl ?_)))))
  constructor
  · intro ⟨x, m, q, r⟩; exact List.mem_map.2 ⟨x, m, by unfold ky; rw [q, r]⟩
  · intro m; obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact ⟨x, m, congrArg Prod.fst q, congrArg Prod.snd q⟩
theorem nk (x : InsnSlot) (a b : Nat) (c : UprobeConsumer) (h : ky x ≠ (a, b)) (k : (c.mmId, c.vaddr) = (a, b)) : AT x.mmId x.vaddr c = 0 := by
  unfold AT; rw [if_neg]; intro z; simp at z; exact h (by unfold ky; rw [← k, z.1, z.2])
theorem ini : ValidUprobe initUprobe := ⟨trivial, trivial, rfl, rfl, fun x m => (by cases m), fun x m => (by cases m)⟩
theorem step_ok (s : UprobeState) (o : UprobeOp) (hv : ValidUprobe s) : ValidUprobe (stepUprobe s o) := by
  have h := (kv s).1 hv; have ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases o with
  | mapCodeSlot a b i =>
    simp only [stepUprobe]; split
    · exact hv
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; have g := gk _ _ (by rw [← e1]; exact oi _ (Bool.eq_false_iff.2 z.2) : gP (a, b) s.slots = none)
      refine (kv _).2 ⟨by (try dsimp only); rw [List.map_append]; exact p_na _ _ h1 g, h2, by (try dsimp only); rw [ca, h3]; rfl, by (try dsimp only); rw [ca, h4]; rfl, fun x m => ?_, fun c m => by (try dsimp only); rw [List.map_append]; exact List.mem_append_left _ (h6 c m)⟩
      rcases List.mem_append.1 m with m | m
      · exact h5 x m
      · rw [List.mem_singleton.1 m]; exact ⟨z.1, (c0 a b _ fun c m q => g (by rw [← q]; exact h6 c m)).symm, ⟨fun q => (by cases q), fun q => absurd q (Nat.lt_irrefl _)⟩, fun q => (by cases q), fun _ => rfl⟩
  | registerConsumer i a b =>
    simp only [stepUprobe]; split
    · exact hv
    · rename_i z; have z := c_gk _ _ (oi _ (Bool.eq_false_iff.2 z)); split
      · exact hv
      · rename_i x e; rw [e1] at e; obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := ku (a, b) (fun x => { x with curInsn := swbpInsn, bpInstalled := true, consumerRefcnt := x.consumerRefcnt + 1 }) _ x e h1 rfl
        have r1 := a4 rf; have r2 := a4 ins; obtain ⟨v1, v2, v3, v4, v5⟩ := h5 x a1; simp only [rf] at r1; simp [ins] at r2
        refine (kv _).2 ⟨by (try dsimp only); rw [e2, a2]; exact h1, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 z, by (try dsimp only); rw [e2, List.length_append, List.length_singleton]; omega, ?_, fun y m => ?_, fun c m => ?_⟩
        · (try dsimp only); rw [e2, h4]; by_cases u : x.consumerRefcnt = 0
          · have : x.bpInstalled = false := Bool.eq_false_iff.2 fun q => by have := v3.1 q; omega
            rw [this] at r2; simp [u] at r2 ⊢; omega
          · have : x.bpInstalled = true := v3.2 (by omega)
            rw [this] at r2; simp [u] at r2 ⊢; omega
        · (try dsimp only at m ⊢); rw [e2] at m; rcases a3 y m with q | ⟨q, n⟩
          · rw [q]; refine ⟨v1, ?_, ⟨fun _ => Nat.succ_pos _, fun _ => rfl⟩, fun _ => rfl, fun q => (by cases q)⟩
            (try dsimp only); have k1 : x.mmId = a := congrArg Prod.fst a0; have k2 : x.vaddr = b := congrArg Prod.snd a0
            rw [cp, v2, k1, k2]; simp [AT]
          · obtain ⟨w1, w2, w3⟩ := h5 y q; exact ⟨w1, by rw [cp, nk y a b _ n rfl]; exact w2, w3⟩
        · (try dsimp only at m ⊢); rw [e2, a2]; rcases List.mem_append.1 m with m | m
          · exact h6 c m
          · rw [List.mem_singleton.1 m]; exact List.mem_map.2 ⟨x, a1, a0⟩
  | unregisterConsumer i =>
    simp only [stepUprobe]; split
    · exact hv
    · rename_i c e; obtain ⟨c1, c2, c3, c4⟩ := cr _ _ _ e; split
      · exact hv
      · rename_i x g; rw [e1] at g
        obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := ku (c.mmId, c.vaddr) (fun y => { y with curInsn := if x.consumerRefcnt - 1 == 0 then y.origInsn else swbpInsn, bpInstalled := !(x.consumerRefcnt - 1 == 0), consumerRefcnt := x.consumerRefcnt - 1 }) _ x g h1 rfl
        have r1 := a4 rf; have r2 := a4 ins; obtain ⟨v1, v2, v3, v4, v5⟩ := h5 x a1; simp only [rf] at r1; simp only [ins] at r2
        have k1 : x.mmId = c.mmId := congrArg Prod.fst a0; have k2 : x.vaddr = c.vaddr := congrArg Prod.snd a0
        have A : AT c.mmId c.vaddr c = 1 := by simp [AT]
        have v2' := v2; rw [k1, k2, c4, A] at v2'; have b : x.bpInstalled = true := v3.2 (by omega)
        refine (kv _).2 ⟨by (try dsimp only); rw [e2, a2]; exact h1, ns _ _ h2 (c2.map _), by (try dsimp only); rw [e2]; omega, ?_, fun y m => ?_, fun d m => by (try dsimp only); rw [e2, a2]; exact h6 d (c2.subset m)⟩
        · (try dsimp only); rw [e2]; rw [b] at r2; by_cases u : x.consumerRefcnt - 1 = 0
          · simp [u] at r2 ⊢; omega
          · simp [u] at r2 ⊢; omega
        · (try dsimp only at m ⊢); rw [e2] at m; rcases a3 y m with q | ⟨q, n⟩
          · rw [q]; refine ⟨v1, by (try dsimp only); rw [k1, k2]; omega, ?_, ?_, ?_⟩
            · by_cases u : x.consumerRefcnt - 1 = 0 <;> simp [u]; omega
            · by_cases u : x.consumerRefcnt - 1 = 0 <;> simp [u]
            · by_cases u : x.consumerRefcnt - 1 = 0 <;> simp [u]
          · obtain ⟨w1, w2, w3⟩ := h5 y q; exact ⟨w1, by rw [w2, c4, nk y _ _ c n rfl]; rfl, w3⟩
  | unmapMm a =>
    simp only [stepUprobe]; split
    · exact hv
    · rename_i z; have z : ∀ c ∈ s.consumers, c.mmId ≠ a := fun c m q => z (List.any_eq_true.2 ⟨c, m, by simpa using q⟩)
      have Z : ∀ x ∈ s.slots, (x.mmId != a) = false → x.consumerRefcnt = 0 := fun x m q => by
        have q : x.mmId = a := by simpa using q
        rw [(h5 x m).2.1]; exact c0 _ _ _ fun c m r => z c m ((congrArg Prod.fst r).trans q)
      refine (kv _).2 ⟨p_ns _ _ h1 (List.filter_sublist.map _), h2, by (try dsimp only); rw [cf rf _ _ Z]; exact h3, ?_, fun x m => h5 x (List.mem_filter.1 m).1, fun c m => ?_⟩
      · (try dsimp only); rw [cf ins _ _ fun x m q => ?_]
        · exact h4
        · have r := Z x m q; unfold ins; rw [if_neg]; intro k; have := (h5 x m).2.2.1.1 k; omega
      · obtain ⟨x, mx, q⟩ := List.mem_map.1 (h6 c m); refine List.mem_map.2 ⟨x, List.mem_filter.2 ⟨mx, ?_⟩, q⟩
        have := z c m; have e : x.mmId = c.mmId := congrArg Prod.fst q; rw [← e] at this; simpa using this
theorem cz (g : InsnSlot → Nat) (l : List InsnSlot) (h : ∀ x ∈ l, g x = 0) : cn g l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [cn, h a List.mem_cons_self, ih fun x m => h x (List.mem_cons_of_mem _ m)]
theorem c5 (s : UprobeState) (hv : ValidUprobe s) (e : s.consumers = []) : s.installCount = s.restoreCount := by
  obtain ⟨-, -, -, h4, h5, -⟩ := (kv s).1 hv; rw [h4, cz]; · rfl
  intro x m; obtain ⟨-, a, b, -⟩ := h5 x m; rw [e] at a; have a : x.consumerRefcnt = 0 := a
  unfold ins; rw [if_neg]; intro k; have := b.1 k; omega
theorem c1 (s : UprobeState) (c a b : Nat) (x : InsnSlot) (h : ValidUprobe s) (e : getConsumer c s.consumers = none) (g : getSlot a b s.slots = some x) : (getSlot a b (stepUprobe s (.registerConsumer c a b)).slots).map (fun x => (x.consumerRefcnt, x.curInsn)) = some (x.consumerRefcnt + 1, swbpInsn) := by
  simp only [stepUprobe, e, g]; rw [if_neg (by simp)]; (try dsimp only)
  rw [e2, e1]; rw [e1] at g; rw [(ku (a, b) (fun x => { x with curInsn := swbpInsn, bpInstalled := true, consumerRefcnt := x.consumerRefcnt + 1 }) _ x g h.1 rfl).2.2.2.2.1]; rfl
theorem c3 (s : UprobeState) (i : Nat) (c : UprobeConsumer) (x : InsnSlot) (h : ValidUprobe s) (e : getConsumer i s.consumers = some c) (g : getSlot c.mmId c.vaddr s.slots = some x) (r : x.consumerRefcnt = 1) : (getSlot c.mmId c.vaddr (stepUprobe s (.unregisterConsumer i)).slots).map (fun x => (x.consumerRefcnt, x.bpInstalled, x.curInsn)) = some (0, false, x.origInsn) := by
  simp only [stepUprobe, e, g]; rw [e2, e1]; rw [e1] at g
  rw [(ku (c.mmId, c.vaddr) (fun y => { y with curInsn := if x.consumerRefcnt - 1 == 0 then y.origInsn else swbpInsn, bpInstalled := !(x.consumerRefcnt - 1 == 0), consumerRefcnt := x.consumerRefcnt - 1 }) _ x g h.1 rfl).2.2.2.2.1]; simp [r]
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint c_gn
--nohint c_gk
--nohint p_nd
--nohint p_na
--nohint p_ns
--nohint ky
--nohint gP
--nohint uP
--nohint kb
--nohint e1
--nohint e2
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint gn
--nohint gk
--nohint mf
--nohint rf
--nohint ins
--nohint AT
--nohint CC
--nohint f1
--nohint f2
--nohint f3
--nohint cp
--nohint c0
--nohint cr
--nohint cf
--nohint SV
--nohint K
--nohint kv
--nohint nk
--nohint ini
--nohint c1
--nohint c3



theorem run_ok (ops : List UprobeOp) : ∀ s, ValidUprobe s → ValidUprobe (runUprobe s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidUprobe (initUprobe ) := by
  first | (simp [ValidUprobe, initUprobe, NoDupNat, NoDupPair, swbpInsn, getSlot, setSlot, getConsumer, removeConsumer, countConsumersAt, totalSlotRefs, countInstalled, rejUp, getConsumer_mem, getConsumer_none, getConsumer_isNone, removeConsumer_len, removeConsumer_mem, NoDupNat_append, setSlot_len_le, setSlot_len_eq, NoDupNat_app, NoDupNat_cat, getSlot_gs, getSlot_gn, getConsumer_gs, getConsumer_gn, removeConsumer_gm, removeConsumer_gk, removeConsumer_getConsumer_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cid_ap_id, NoDupNat_cid_removeConsumer_id, setSlot_yw, getSlot_pk, getConsumer_pk, removeConsumer_NoDupNat_ri, cz, c5]; done) | grind [ValidUprobe, initUprobe, NoDupNat, NoDupPair, swbpInsn, getSlot, setSlot, getConsumer, removeConsumer, countConsumersAt, totalSlotRefs, countInstalled, rejUp, getConsumer_mem, getConsumer_none, getConsumer_isNone, removeConsumer_len, removeConsumer_mem, NoDupNat_append, setSlot_len_le, setSlot_len_eq, NoDupNat_app, NoDupNat_cat, getSlot_gs, getSlot_gn, getConsumer_gs, getConsumer_gn, removeConsumer_gm, removeConsumer_gk, removeConsumer_getConsumer_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cid_ap_id, NoDupNat_cid_removeConsumer_id, setSlot_yw, getSlot_pk, getConsumer_pk, removeConsumer_NoDupNat_ri, cz, c5] | (simp [ValidUprobe, initUprobe, NoDupNat, NoDupPair, swbpInsn, getSlot, setSlot, getConsumer, removeConsumer, countConsumersAt, totalSlotRefs, countInstalled, rejUp, getConsumer_mem, getConsumer_none, getConsumer_isNone, removeConsumer_len, removeConsumer_mem, NoDupNat_append, setSlot_len_le, setSlot_len_eq, NoDupNat_app, NoDupNat_cat, getSlot_gs, getSlot_gn, getConsumer_gs, getConsumer_gn, removeConsumer_gm, removeConsumer_gk, removeConsumer_getConsumer_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cid_ap_id, NoDupNat_cid_removeConsumer_id, setSlot_yw, getSlot_pk, getConsumer_pk, removeConsumer_NoDupNat_ri, cz, c5]; omega)
theorem reach_ok  (ops : List UprobeOp) : ValidUprobe (runUprobe (initUprobe ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runUprobe (initUprobe ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · rename_i h e g r; exact c1 _ _ _ _ _ h e g
  · grind [ValidUprobe, stepUprobe, NoDupNat, NoDupPair, swbpInsn, getSlot, setSlot, getConsumer, removeConsumer, countConsumersAt, totalSlotRefs, countInstalled, rejUp, getConsumer_mem, getConsumer_none, getConsumer_isNone, removeConsumer_len, removeConsumer_mem, NoDupNat_append, setSlot_len_le, setSlot_len_eq, NoDupNat_app, NoDupNat_cat, getSlot_gs, getSlot_gn, getConsumer_gs, getConsumer_gn, removeConsumer_gm, removeConsumer_gk, removeConsumer_getConsumer_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cid_ap_id, NoDupNat_cid_removeConsumer_id, setSlot_yw, getSlot_pk, getConsumer_pk, removeConsumer_NoDupNat_ri, cz, c5]
  · rename_i h e g r; exact c3 _ _ _ _ h e g r
  · (simp_all [NoDupNat, NoDupPair, swbpInsn, getSlot, setSlot, getConsumer, removeConsumer, countConsumersAt, totalSlotRefs, countInstalled, initUprobe, rejUp, stepUprobe, runUprobe, ValidUprobe, uprobeWitness, getConsumer_mem, getConsumer_none, getConsumer_isNone, removeConsumer_len, removeConsumer_mem, NoDupNat_append, setSlot_len_le, setSlot_len_eq, NoDupNat_app, NoDupNat_cat, getSlot_gs, getSlot_gn, getConsumer_gs, getConsumer_gn, removeConsumer_gm, removeConsumer_gk, removeConsumer_getConsumer_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cid_ap_id, NoDupNat_cid_removeConsumer_id, setSlot_yw, getSlot_pk, getConsumer_pk, removeConsumer_NoDupNat_ri, cz, c5]; done)
  · rename_i h e; exact c5 _ h e
  · grind [ValidUprobe, stepUprobe, NoDupNat, NoDupPair, swbpInsn, getSlot, setSlot, getConsumer, removeConsumer, countConsumersAt, totalSlotRefs, countInstalled, rejUp, getConsumer_mem, getConsumer_none, getConsumer_isNone, removeConsumer_len, removeConsumer_mem, NoDupNat_append, setSlot_len_le, setSlot_len_eq, NoDupNat_app, NoDupNat_cat, getSlot_gs, getSlot_gn, getConsumer_gs, getConsumer_gn, removeConsumer_gm, removeConsumer_gk, removeConsumer_getConsumer_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cid_ap_id, NoDupNat_cid_removeConsumer_id, setSlot_yw, getSlot_pk, getConsumer_pk, removeConsumer_NoDupNat_ri, cz, c5]
  · grind [ValidUprobe, stepUprobe, NoDupNat, NoDupPair, swbpInsn, getSlot, setSlot, getConsumer, removeConsumer, countConsumersAt, totalSlotRefs, countInstalled, rejUp, getConsumer_mem, getConsumer_none, getConsumer_isNone, removeConsumer_len, removeConsumer_mem, NoDupNat_append, setSlot_len_le, setSlot_len_eq, NoDupNat_app, NoDupNat_cat, getSlot_gs, getSlot_gn, getConsumer_gs, getConsumer_gn, removeConsumer_gm, removeConsumer_gk, removeConsumer_getConsumer_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cid_ap_id, NoDupNat_cid_removeConsumer_id, setSlot_yw, getSlot_pk, getConsumer_pk, removeConsumer_NoDupNat_ri, cz, c5]
  · (simp_all [NoDupNat, NoDupPair, swbpInsn, getSlot, setSlot, getConsumer, removeConsumer, countConsumersAt, totalSlotRefs, countInstalled, initUprobe, rejUp, stepUprobe, runUprobe, ValidUprobe, uprobeWitness, getConsumer_mem, getConsumer_none, getConsumer_isNone, removeConsumer_len, removeConsumer_mem, NoDupNat_append, setSlot_len_le, setSlot_len_eq, NoDupNat_app, NoDupNat_cat, getSlot_gs, getSlot_gn, getConsumer_gs, getConsumer_gn, removeConsumer_gm, removeConsumer_gk, removeConsumer_getConsumer_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cid_ap_id, NoDupNat_cid_removeConsumer_id, setSlot_yw, getSlot_pk, getConsumer_pk, removeConsumer_NoDupNat_ri, cz, c5]; done)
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
