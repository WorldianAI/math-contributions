/-
  AutoPrize (autoprize.org), problem linux-net-batman-orig-tq-ewma-bound-nexthop-det
  Accepted 2026-12-31, proof id 61272, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findOrig_mem (k : Nat) (l : List OrigNode) (e : OrigNode) (h : findOrig k l = some e) : e ∈ l ∧ e.origAddr = k := by
  induction l <;> first | grind [findOrig] | grind (splits := 20) [findOrig, Option.isSome]
theorem findOrig_none (k : Nat) (l : List OrigNode) (h : findOrig k l = none) : ∀ e ∈ l, e.origAddr ≠ k := by
  induction l <;> first | grind [findOrig] | grind (splits := 20) [findOrig, Option.isSome]
theorem findOrig_isNone (k : Nat) (l : List OrigNode) (h : (findOrig k l).isSome = false) : findOrig k l = none := by
  induction l <;> first | grind [findOrig, Option.isSome] | grind (splits := 20) [findOrig, Option.isSome, Option.isSome]
theorem modOrig_mem (k : Nat) (fn : OrigNode → OrigNode) (l : List OrigNode) (x : OrigNode) (h : x ∈ modOrig k fn l) : x ∈ l ∨ ∃ e, findOrig k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findOrig, modOrig] | grind (splits := 20) [findOrig, modOrig, Option.isSome]
theorem modOrig_same (k : Nat) (fn : OrigNode → OrigNode) (l : List OrigNode) (hf : ∀ e, (fn e).origAddr = e.origAddr) : findOrig k (modOrig k fn l) = (findOrig k l).map fn := by
  induction l <;> first | grind [findOrig, modOrig] | grind (splits := 20) [findOrig, modOrig, Option.isSome]
theorem modOrig_other (k j : Nat) (fn : OrigNode → OrigNode) (l : List OrigNode) (hf : ∀ e, (fn e).origAddr = e.origAddr) (h : j ≠ k) : findOrig j (modOrig k fn l) = findOrig j l := by
  induction l <;> first | grind [findOrig, modOrig] | grind (splits := 20) [findOrig, modOrig, Option.isSome]
theorem findNeigh_mem (k : Nat) (l : List NeighEntry) (e : NeighEntry) (h : findNeigh k l = some e) : e ∈ l ∧ e.neighAddr = k := by
  induction l <;> first | grind [findNeigh] | grind (splits := 20) [findNeigh, Option.isSome]
theorem findNeigh_none (k : Nat) (l : List NeighEntry) (h : findNeigh k l = none) : ∀ e ∈ l, e.neighAddr ≠ k := by
  induction l <;> first | grind [findNeigh] | grind (splits := 20) [findNeigh, Option.isSome]
theorem findNeigh_isNone (k : Nat) (l : List NeighEntry) (h : (findNeigh k l).isSome = false) : findNeigh k l = none := by
  induction l <;> first | grind [findNeigh, Option.isSome] | grind (splits := 20) [findNeigh, Option.isSome, Option.isSome]
theorem modOrig_length (k : Nat) (fn : OrigNode → OrigNode) (l : List OrigNode) : (modOrig k fn l).length = l.length := by
  induction l <;> first | grind [modOrig] | grind (splits := 20) [modOrig, Option.isSome]
theorem sumNats_append (l m : List Nat) : sumNats (l ++ m) = sumNats l + sumNats m := by
  induction l <;> first | grind [sumNats] | grind (splits := 20) [sumNats, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findOrig_gs (addr : Nat) (l : List OrigNode) (x : OrigNode) (h : findOrig addr l = some x) : x ∈ l ∧ (x.origAddr == addr) := by
  induction l <;> first | grind [findOrig] | grind (splits := 20) [findOrig, Option.isSome]
theorem findOrig_gn (addr : Nat) (l : List OrigNode) (h : findOrig addr l = none) : ∀ x ∈ l, ¬(x.origAddr == addr) := by
  induction l <;> first | grind [findOrig] | grind (splits := 20) [findOrig, Option.isSome]
theorem findNeigh_gs (addr : Nat) (l : List NeighEntry) (x : NeighEntry) (h : findNeigh addr l = some x) : x ∈ l ∧ (x.neighAddr == addr) := by
  induction l <;> first | grind [findNeigh] | grind (splits := 20) [findNeigh, Option.isSome]
theorem findNeigh_gn (addr : Nat) (l : List NeighEntry) (h : findNeigh addr l = none) : ∀ x ∈ l, ¬(x.neighAddr == addr) := by
  induction l <;> first | grind [findNeigh] | grind (splits := 20) [findNeigh, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumNats_app_add  (l m : List Nat) : sumNats  (l ++ m) = sumNats  l + sumNats  m := by
  induction l <;> first | grind [sumNats] | grind (splits := 20) [sumNats, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_neighAddr_ap_id (a : NeighEntry) (l : List NeighEntry) (h : NoDupNat (l.map (·.neighAddr))) (h2 : ∀ x ∈ l, x.neighAddr ≠ a.neighAddr) : NoDupNat ((l ++ [a]).map (·.neighAddr)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem NoDupNat_origAddr_ap_id (a : OrigNode) (l : List OrigNode) (h : NoDupNat (l.map (·.origAddr))) (h2 : ∀ x ∈ l, x.origAddr ≠ a.origAddr) : NoDupNat ((l ++ [a]).map (·.origAddr)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem modOrig_origAddr_s_hh (addr : Nat) (f : OrigNode → OrigNode) (l : List OrigNode) (hf_f : ∀ x, (f x).origAddr = x.origAddr) : ((modOrig addr f l).map (·.origAddr)).Sublist (l.map (·.origAddr)) := by
  induction l with
  | nil => simp [modOrig]
  | cons a0 t ih =>
    simp only [modOrig, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_origAddr_modOrig_id (addr : Nat) (f : OrigNode → OrigNode) (l : List OrigNode) (hf_f : ∀ x, (f x).origAddr = x.origAddr) (h : NoDupNat (l.map (·.origAddr))) : NoDupNat ((modOrig addr f l).map (·.origAddr)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (modOrig_origAddr_s_hh addr f l hf_f)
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
theorem NoDupNat_NeighEntry_neighAddr_uq_hh (l : List NeighEntry) (hn : NoDupNat (l.map (·.neighAddr))) (x y : NeighEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.neighAddr = y.neighAddr) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_NeighEntry_neighAddr_ax_hh (l : List NeighEntry) (a : NeighEntry) (hn : NoDupNat (l.map (·.neighAddr))) (h : ∀ y ∈ l, y.neighAddr ≠ a.neighAddr) : NoDupNat ((l ++ [a]).map (·.neighAddr)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_NeighEntry_tqAvg_uq_hh (l : List NeighEntry) (hn : NoDupNat (l.map (·.tqAvg))) (x y : NeighEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.tqAvg = y.tqAvg) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_NeighEntry_tqAvg_ax_hh (l : List NeighEntry) (a : NeighEntry) (hn : NoDupNat (l.map (·.tqAvg))) (h : ∀ y ∈ l, y.tqAvg ≠ a.tqAvg) : NoDupNat ((l ++ [a]).map (·.tqAvg)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_OrigNode_origAddr_uq_hh (l : List OrigNode) (hn : NoDupNat (l.map (·.origAddr))) (x y : OrigNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.origAddr = y.origAddr) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_OrigNode_origAddr_ax_hh (l : List OrigNode) (a : OrigNode) (hn : NoDupNat (l.map (·.origAddr))) (h : ∀ y ∈ l, y.origAddr ≠ a.origAddr) : NoDupNat ((l ++ [a]).map (·.origAddr)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem modOrig_yw (addr0 : Nat) (f0 : OrigNode → OrigNode) (l : List OrigNode) (x : OrigNode) (h : x ∈ modOrig addr0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.origAddr = addr0 ∧ x = f0 y := by
  induction l with
  | nil => simp [modOrig] at h
  | cons a0 t ih => simp only [modOrig] at h; grind
theorem modOrig_yz_hh (addr0 : Nat) (f0 : OrigNode → OrigNode) (l : List OrigNode) (h : ∀ y ∈ l, y.origAddr ≠ addr0) : modOrig addr0 f0 l = l := by
  induction l with
  | nil => simp [modOrig]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [modOrig, *]
theorem modOrig_origAddr_yk_hh (addr0 : Nat) (f0 : OrigNode → OrigNode) (l : List OrigNode) (hf : ∀ y, (f0 y).origAddr = y.origAddr) (hn : (l.map (·.origAddr)).Nodup) (x : OrigNode) (h : x ∈ modOrig addr0 f0 l) : (x ∈ l ∧ x.origAddr ≠ addr0) ∨ ∃ y ∈ l, y.origAddr = addr0 ∧ x = f0 y := by
  induction l with
  | nil => simp [modOrig] at h
  | cons a0 t ih => have hz := modOrig_yz_hh addr0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [modOrig] at h; grind
theorem modOrig_findOrig_fs (addr0 : Nat) (f0 : OrigNode → OrigNode) (l : List OrigNode) (hf : ∀ y, (f0 y).origAddr = y.origAddr) : findOrig addr0 (modOrig addr0 f0 l) = (findOrig addr0 l).map f0 := by
  induction l with
  | nil => simp [modOrig, findOrig]
  | cons a0 t ih => by_cases c : a0.origAddr = addr0 <;> simp [modOrig, findOrig, c, hf, ih]
theorem modOrig_findOrig_fo (addr0 : Nat) (f0 : OrigNode → OrigNode) (l : List OrigNode) (j : Nat) (hf : ∀ y, (f0 y).origAddr = y.origAddr) (hj : j ≠ addr0) : findOrig j (modOrig addr0 f0 l) = findOrig j l := by
  induction l with
  | nil => simp [modOrig, findOrig]
  | cons a0 t ih => by_cases c : a0.origAddr = addr0 <;> by_cases c2 : a0.origAddr = j <;> first | (simp [modOrig, findOrig, c, c2, hf, ih]; done) | (simp [modOrig, findOrig, c, c2, hf, ih] <;> simp_all; done) | grind [modOrig, findOrig]
theorem modOrig_NoDupNat_yi_hh (addr0 : Nat) (f0 : OrigNode → OrigNode) (l : List OrigNode) (y : OrigNode) (hn : NoDupNat (l.map (·.origAddr))) (h : y ∈ l) : (y ∈ modOrig addr0 f0 l ∧ y.origAddr ≠ addr0) ∨ (f0 y ∈ modOrig addr0 f0 l ∧ y.origAddr = addr0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := modOrig_yz_hh addr0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.origAddr = addr0
      · exact Or.inr ⟨by simp [modOrig, c], c⟩
      · exact Or.inl ⟨by simp [modOrig, c], c⟩
    · by_cases c : a0.origAddr = addr0
      · have e : y.origAddr ≠ addr0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [modOrig, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [modOrig, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [modOrig, c, q.1], q.2⟩
grind_pattern modOrig_NoDupNat_yi_hh => modOrig addr0 f0 l, y ∈ l
theorem modOrig_NoDupNat_ye_hh (addr0 : Nat) (f0 : OrigNode → OrigNode) (l : List OrigNode) (e x : OrigNode) (hf : ∀ y, (f0 y).origAddr = y.origAddr) (hn : NoDupNat (l.map (·.origAddr))) (hm : e ∈ l) (hk : e.origAddr = addr0) (h : x ∈ modOrig addr0 f0 l) : (x ∈ l ∧ x.origAddr ≠ addr0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases modOrig_origAddr_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_OrigNode_origAddr_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern modOrig_NoDupNat_ye_hh => x ∈ modOrig addr0 f0 l, e ∈ l
theorem modOrig_NoDupNat_yk (addr0 : Nat) (f0 : OrigNode → OrigNode) (l : List OrigNode) (hf : ∀ y, (f0 y).origAddr = y.origAddr) (hn : NoDupNat (l.map (·.origAddr))) (x : OrigNode) (h : x ∈ modOrig addr0 f0 l) : (x ∈ l ∧ x.origAddr ≠ addr0) ∨ ∃ y ∈ l, y.origAddr = addr0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact modOrig_origAddr_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem selectBestAux_pk  (l : List NeighEntry) : ∀ (best0 : Option NeighEntry) (e : NeighEntry) (h : selectBestAux best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [selectBestAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [selectBestAux] | (cases o <;> simp only [selectBestAux] at h <;> grind)
theorem findOrig_pk_hh (addr0 : Nat) (l : List OrigNode) (e : OrigNode) (h : findOrig addr0 l = some e) : e ∈ l ∧ (e.origAddr == addr0) := by
  induction l generalizing e with
  | nil => simp [findOrig] at h
  | cons a0 t ih => first | grind [findOrig] | (simp only [findOrig] at h; (repeat' split at h) <;> grind)
grind_pattern findOrig_pk_hh => findOrig addr0 l, some e
theorem findOrig_pk (addr0 : Nat) (l : List OrigNode) (e : OrigNode) (h : findOrig addr0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findOrig] at h
  | cons a0 t ih => first | grind [findOrig] | (simp only [findOrig] at h; (repeat' split at h) <;> grind)
theorem findNeigh_pk_hh (addr0 : Nat) (l : List NeighEntry) (e : NeighEntry) (h : findNeigh addr0 l = some e) : e ∈ l ∧ (e.neighAddr == addr0) := by
  induction l generalizing e with
  | nil => simp [findNeigh] at h
  | cons a0 t ih => first | grind [findNeigh] | (simp only [findNeigh] at h; (repeat' split at h) <;> grind)
grind_pattern findNeigh_pk_hh => findNeigh addr0 l, some e
theorem findNeigh_pk (addr0 : Nat) (l : List NeighEntry) (e : NeighEntry) (h : findNeigh addr0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findNeigh] at h
  | cons a0 t ih => first | grind [findNeigh] | (simp only [findNeigh] at h; (repeat' split at h) <;> grind)
theorem selectBestNeigh_pk (ns0 : List NeighEntry) (e : NeighEntry) (h : selectBestNeigh ns0 = some e) : e ∈ ns0 := by
  grind [selectBestNeigh, selectBestAux_pk, findOrig_pk, findNeigh_pk, List.mem_filter]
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
theorem gn (i : Nat) (l : List OrigNode) (h : findOrig i l = none) : ∀ r ∈ l, r.origAddr ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findOrig] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List OrigNode) (h : findOrig i l = none) : i ∉ l.map (·.origAddr) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
def cn (g : OrigNode → Nat) : List OrigNode → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : OrigNode → Nat) (l : List OrigNode) (x : OrigNode) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : OrigNode → OrigNode) (l : List OrigNode) (p : OrigNode) (h : findOrig i l = some p) (n : NoDupNat (l.map (·.origAddr))) (hk : (f p).origAddr = p.origAddr) : (p ∈ l ∧ p.origAddr = i) ∧ (modOrig i f l).map (·.origAddr) = l.map (·.origAddr) ∧ (∀ x ∈ modOrig i f l, x = f p ∨ (x ∈ l ∧ x.origAddr ≠ i)) ∧ (∀ g : OrigNode → Nat, cn g (modOrig i f l) + g p = cn g l + g (f p)) ∧ findOrig i (modOrig i f l) = some (f p) ∧ f p ∈ modOrig i f l ∧ ∀ y ∈ l, y.origAddr ≠ i → y ∈ modOrig i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findOrig] at h; simp only [modOrig]; split at h
    · rename_i z; cases h; have z' : p.origAddr = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findOrig]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.origAddr ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findOrig]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
def NV (n : NeighEntry) : Prop := n.tqAvg ≤ tqMax ∧ n.tqWindow.length ≤ tqWinSize ∧ (∀ x ∈ n.tqWindow, x ≤ tqMax) ∧ windowAvg n.tqWindow ≤ tqMax
theorem sm (w : List Nat) (h : ∀ x ∈ w, x ≤ tqMax) : sumNats w ≤ w.length * tqMax := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons a t ih => have := ih fun x m => h x (List.mem_cons_of_mem _ m); have := h a List.mem_cons_self; simp only [sumNats, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
theorem wa (w : List Nat) (h : ∀ x ∈ w, x ≤ tqMax) : windowAvg w ≤ tqMax := by
  unfold windowAvg; split
  · exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul (sm w h)
theorem hp (r : Nat) : applyHopPenalty (Nat.min tqMax r) ≤ tqMax := by
  have : Nat.min tqMax r ≤ 255 := Nat.min_le_left _ _
  generalize Nat.min tqMax r = x at *; show x * (255 - 30) / 255 ≤ 255; omega
theorem nw (a t q : Nat) (h : t ≤ tqMax) : NV ⟨a, t, [t], q⟩ := by
  have k : ∀ x ∈ [t], x ≤ tqMax := fun x m => by rw [List.mem_singleton.1 m]; exact h
  exact ⟨h, (by decide : 1 ≤ 5), k, wa _ k⟩
theorem nu (o : NeighEntry) (v : NV o) (t q : Nat) (h : t ≤ tqMax) : NV { o with tqAvg := ewmaStep o.tqAvg t, tqWindow := pushWindow t o.tqWindow, lastSeqno := q } := by
  have k : ∀ x ∈ pushWindow t o.tqWindow, x ≤ tqMax := fun x m => by
    rcases List.mem_cons.1 (List.mem_of_mem_take m) with m | m
    · rw [m]; exact h
    · exact v.2.2.1 x m
  refine ⟨?_, List.length_take_le _ _, k, wa _ k⟩
  have a : o.tqAvg ≤ 255 := v.1; have h : t ≤ 255 := h; show (o.tqAvg * 7 + t) / 8 ≤ 255; omega
theorem un (n : NeighEntry) (l : List NeighEntry) (h : NoDupNat (l.map (·.neighAddr))) : (∀ k ∈ (upsertNeigh n l).map (·.neighAddr), k ∈ l.map (·.neighAddr) ∨ k = n.neighAddr) ∧ NoDupNat ((upsertNeigh n l).map (·.neighAddr)) ∧ ∀ x ∈ upsertNeigh n l, x = n ∨ x ∈ l := by
  induction l with
  | nil => exact ⟨fun k m => Or.inr (List.mem_singleton.1 m), ⟨by simp, trivial⟩, fun x m => Or.inl (List.mem_singleton.1 m)⟩
  | cons a t ih =>
    obtain ⟨i1, i2, i3⟩ := ih h.2; simp only [upsertNeigh]; split
    · rename_i z; have z : a.neighAddr = n.neighAddr := by simpa using z
      refine ⟨fun k m => ?_, ⟨by have w := h.1; (try dsimp only at w ⊢); rw [z] at w; exact w, h.2⟩, fun x m => (List.mem_cons.1 m).imp id (List.mem_cons_of_mem _)⟩
      rcases List.mem_cons.1 m with m | m
      · exact Or.inr m
      · exact Or.inl (List.mem_cons_of_mem _ m)
    · rename_i z; have z : a.neighAddr ≠ n.neighAddr := by simpa using z
      refine ⟨fun k m => ?_, ⟨fun m => (i1 _ m).elim h.1 z, i2⟩, fun x m => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inl List.mem_cons_self
        · exact (i1 k m).imp (List.mem_cons_of_mem _) id
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr List.mem_cons_self
        · exact (i3 x m).imp id (List.mem_cons_of_mem _)
def O (o : OrigNode) : Prop := NoDupNat (o.neighs.map (·.neighAddr)) ∧ o.bestRouter = (selectBestNeigh o.neighs).map (·.neighAddr) ∧ ∀ n ∈ o.neighs, NV n
def Q (l : List OrigNode) : Prop := NoDupNat (l.map (·.origAddr)) ∧ ∀ o ∈ l, O o
theorem mo (l : List OrigNode) (h : Q l) (i : Nat) (o p : OrigNode) (e : findOrig i l = some o) (k : p.origAddr = o.origAddr) (v : O p) : Q (modOrig i (fun _ => p) l) := by
  obtain ⟨-, a2, a3, -⟩ := ku i (fun _ => p) l o e h.1 k
  exact ⟨by rw [a2]; exact h.1, fun x m => (a3 x m).elim (fun q => by rw [q]; exact v) fun q => h.2 x q.1⟩
theorem oo (o : OrigNode) (h : O o) (n : NeighEntry) (v : NV n) : O { o with neighs := upsertNeigh n o.neighs, bestRouter := (selectBestNeigh (upsertNeigh n o.neighs)).map (·.neighAddr) } := by
  obtain ⟨-, i2, i3⟩ := un n _ h.1; exact ⟨i2, rfl, fun x m => (i3 x m).elim (fun q => by rw [q]; exact v) (h.2.2 x)⟩
theorem fn (i : Nat) (l : List NeighEntry) (n : NeighEntry) (h : findNeigh i l = some n) : n ∈ l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findNeigh] at h; split at h
                   · cases h; exact List.mem_cons_self
                   · exact List.mem_cons_of_mem _ (ih h)
theorem ini : ValidBatman initBatman := ⟨trivial, fun o m => (by cases m)⟩
theorem step_ok (s : BatmanState) (o : BatmanOp) (hv : ValidBatman s) : ValidBatman (stepBatman s o) := by
  have h : Q s.origs := hv
  cases o with
  | recvOgm a b q r =>
    have t := hp r; simp only [stepBatman]; split
    · rename_i e; refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h.1 (gk _ _ e), fun x m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact h.2 x m
      · rw [List.mem_singleton.1 m]; exact ⟨⟨by simp, trivial⟩, rfl, fun n m => by rw [List.mem_singleton.1 m]; exact nw _ _ _ t⟩
    · rename_i p e; have v := h.2 p (ku a id _ p e h.1 rfl).1.1
      cases g : findNeigh b p.neighs with
      | none => exact mo _ h _ _ _ e rfl (oo p v _ (nw _ _ _ t))
      | some n => exact mo _ h _ _ _ e rfl (oo p v _ (nu n (v.2.2 n (fn _ _ _ g)) _ _ t))
  | purgeNeigh a b =>
    simp only [stepBatman]; split
    · exact hv
    · rename_i p e; have v := h.2 p (ku a id _ p e h.1 rfl).1.1
      exact mo _ h _ _ _ e rfl ⟨ns _ _ v.1 (List.filter_sublist.map _), rfl, fun n m => v.2.2 n (List.mem_filter.1 m).1⟩
def G (r x : NeighEntry) : Prop := x.tqAvg < r.tqAvg ∨ (x.tqAvg = r.tqAvg ∧ r.neighAddr ≤ x.neighAddr)
theorem gt (a b c : NeighEntry) (h : G a b) (k : G b c) : G a c := by unfold G at *; omega
theorem sb (l : List NeighEntry) : ∀ b, (∀ x, b = some x → x.tqAvg > 0) → (∀ r, selectBestAux b l = some r → (b = some r ∨ r ∈ l) ∧ r.tqAvg > 0 ∧ (∀ x, b = some x → G r x) ∧ ∀ x ∈ l, x.tqAvg > 0 → G r x) ∧ (selectBestAux b l = none → b = none ∧ ∀ x ∈ l, x.tqAvg = 0) := by
  induction l with
  | nil => intro b h; exact ⟨fun r e => (by have e : b = some r := e; exact ⟨Or.inl e, h r e, fun x q => (by rw [e] at q; cases q; exact Or.inr ⟨rfl, Nat.le_refl _⟩), fun x m => (by cases m)⟩), fun e => ⟨e, fun x m => (by cases m)⟩⟩
  | cons a t ih =>
    intro b h; simp only [selectBestAux]; split
    · rename_i z
      have S : ∀ c : NeighEntry, (c = a ∨ b = some c) → c.tqAvg > 0 → G c a → (∀ x, b = some x → G c x) → (∀ r, selectBestAux (some c) t = some r → (b = some r ∨ r ∈ a :: t) ∧ r.tqAvg > 0 ∧ (∀ x, b = some x → G r x) ∧ ∀ x ∈ a :: t, x.tqAvg > 0 → G r x) ∧ (selectBestAux (some c) t = none → b = none ∧ ∀ x ∈ a :: t, x.tqAvg = 0) := fun c c1 c2 c3 c4 => by
        obtain ⟨j1, j2⟩ := ih (some c) (fun x q => by cases q; exact c2)
        refine ⟨fun r e => ?_, fun e => (by cases (j2 e).1)⟩
        obtain ⟨k1, k2, k3, k4⟩ := j1 r e; have k := k3 c rfl; refine ⟨?_, k2, fun x q => gt _ _ _ k (c4 x q), fun x m p => ?_⟩
        · rcases k1 with q | q
          · cases q; exact c1.elim (fun q => Or.inr (by rw [q]; exact List.mem_cons_self)) Or.inl
          · exact Or.inr (List.mem_cons_of_mem _ q)
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact gt _ _ _ k c3
          · exact k4 x m p
      have R : G a a := Or.inr ⟨rfl, Nat.le_refl _⟩
      cases b with
      | none => exact S a (Or.inl rfl) z R (fun x q => (by cases q))
      | some y =>
        (try dsimp only); by_cases w : betterNeigh a y = true
        · rw [if_pos w]; refine S a (Or.inl rfl) z R fun x q => ?_
          cases q; simp [betterNeigh] at w; unfold G; omega
        · rw [if_neg w]; refine S y (Or.inr rfl) (h y rfl) ?_ fun x q => (by cases q; exact Or.inr ⟨rfl, Nat.le_refl _⟩)
          simp [betterNeigh] at w; unfold G; obtain ⟨w1, w2⟩ := w
          by_cases u : a.tqAvg = y.tqAvg
          · exact Or.inr ⟨u, w2 u⟩
          · exact Or.inl (by omega)
    · rename_i z; obtain ⟨j1, j2⟩ := ih b h; refine ⟨fun r e => ?_, fun e => ⟨(j2 e).1, fun x m => ?_⟩⟩
      · obtain ⟨k1, k2, k3, k4⟩ := j1 r e; refine ⟨k1.imp id (List.mem_cons_of_mem _), k2, k3, fun x m p => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m] at p; exact absurd p z
        · exact k4 x m p
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; omega
        · exact (j2 e).2 x m
theorem sn (l : List NeighEntry) : (∀ r, selectBestNeigh l = some r → r ∈ l ∧ r.tqAvg > 0 ∧ ∀ x ∈ l, x.tqAvg > 0 → G r x) ∧ (selectBestNeigh l = none → ∀ x ∈ l, x.tqAvg = 0) := by
  obtain ⟨a, b⟩ := sb l none (fun x q => (by cases q)); exact ⟨fun r e => by obtain ⟨k1, k2, -, k4⟩ := a r e; exact ⟨k1.elim (fun q => (by cases q)) id, k2, k4⟩, fun e => (b e).2⟩
theorem ij (l : List NeighEntry) (h : NoDupNat (l.map (·.neighAddr))) (a b : NeighEntry) (x : a ∈ l) (y : b ∈ l) (e : a.neighAddr = b.neighAddr) : a = b := by
  induction l with
  | nil => cases x
  | cons c t ih =>
    rcases List.mem_cons.1 x with x | x <;> rcases List.mem_cons.1 y with y | y
    · rw [x, y]
    · exact absurd (List.mem_map.2 ⟨b, y, by rw [← e, x]⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, x, by rw [e, y]⟩) h.1
    · exact ih h.2 x y
theorem c8 (l m : List NeighEntry) (h : NoDupNat (m.map (·.neighAddr))) (g : ∀ n, n ∈ l ↔ n ∈ m) : selectBestNeigh l = selectBestNeigh m := by
  obtain ⟨a1, a2⟩ := sn l; obtain ⟨b1, b2⟩ := sn m
  cases e : selectBestNeigh l with
  | none => cases f : selectBestNeigh m with
    | none => rfl
    | some y => obtain ⟨y1, y2, -⟩ := b1 y f; have := a2 e y ((g y).2 y1); omega
  | some x => obtain ⟨x1, x2, x3⟩ := a1 x e; cases f : selectBestNeigh m with
    | none => have := b2 f x ((g x).1 x1); omega
    | some y => obtain ⟨y1, y2, y3⟩ := b1 y f; have p := x3 y ((g y).2 y1) y2; have q := y3 x ((g x).1 x1) x2
                rw [ij m h x y ((g x).1 x1) y1 (by unfold G at p q; omega)]
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint cn
--nohint ca
--nohint ku
--nohint NV
--nohint sm
--nohint wa
--nohint hp
--nohint nw
--nohint nu
--nohint un
--nohint O
--nohint Q
--nohint mo
--nohint oo
--nohint fn
--nohint ini
--nohint G
--nohint gt
--nohint sb
--nohint sn
--nohint ij
--nohint c8



theorem run_ok (ops : List BatmanOp) : ∀ s, ValidBatman s → ValidBatman (runBatman s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidBatman (initBatman ) := by
  first | (simp [ValidBatman, initBatman, tqMax, tqHopPenalty, tqWinSize, NoDupNat, applyHopPenalty, ewmaStep, sumNats, windowAvg, pushWindow, betterNeigh, selectBestAux, selectBestNeigh, findOrig, modOrig, findNeigh, upsertNeigh, findOrig_mem, findOrig_none, findOrig_isNone, modOrig_mem, modOrig_same, modOrig_other, findNeigh_mem, findNeigh_none, findNeigh_isNone, modOrig_length, sumNats_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findOrig_gs, findOrig_gn, findNeigh_gs, findNeigh_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNats_app_add, NoDupNat_neighAddr_ap_id, NoDupNat_origAddr_ap_id, NoDupNat_origAddr_modOrig_id, modOrig_yw, modOrig_findOrig_fs, modOrig_findOrig_fo, modOrig_NoDupNat_yk, selectBestAux_pk, findOrig_pk, findNeigh_pk, selectBestNeigh_pk]; done) | grind [ValidBatman, initBatman, tqMax, tqHopPenalty, tqWinSize, NoDupNat, applyHopPenalty, ewmaStep, sumNats, windowAvg, pushWindow, betterNeigh, selectBestAux, selectBestNeigh, findOrig, modOrig, findNeigh, upsertNeigh, findOrig_mem, findOrig_none, findOrig_isNone, modOrig_mem, modOrig_same, modOrig_other, findNeigh_mem, findNeigh_none, findNeigh_isNone, modOrig_length, sumNats_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findOrig_gs, findOrig_gn, findNeigh_gs, findNeigh_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNats_app_add, NoDupNat_neighAddr_ap_id, NoDupNat_origAddr_ap_id, NoDupNat_origAddr_modOrig_id, modOrig_yw, modOrig_findOrig_fs, modOrig_findOrig_fo, modOrig_NoDupNat_yk, selectBestAux_pk, findOrig_pk, findNeigh_pk, selectBestNeigh_pk] | (simp [ValidBatman, initBatman, tqMax, tqHopPenalty, tqWinSize, NoDupNat, applyHopPenalty, ewmaStep, sumNats, windowAvg, pushWindow, betterNeigh, selectBestAux, selectBestNeigh, findOrig, modOrig, findNeigh, upsertNeigh, findOrig_mem, findOrig_none, findOrig_isNone, modOrig_mem, modOrig_same, modOrig_other, findNeigh_mem, findNeigh_none, findNeigh_isNone, modOrig_length, sumNats_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findOrig_gs, findOrig_gn, findNeigh_gs, findNeigh_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNats_app_add, NoDupNat_neighAddr_ap_id, NoDupNat_origAddr_ap_id, NoDupNat_origAddr_modOrig_id, modOrig_yw, modOrig_findOrig_fs, modOrig_findOrig_fo, modOrig_NoDupNat_yk, selectBestAux_pk, findOrig_pk, findNeigh_pk, selectBestNeigh_pk]; omega)
theorem reach_ok  (ops : List BatmanOp) : ValidBatman (runBatman (initBatman ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runBatman (initBatman ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [ValidBatman, stepBatman, tqMax, tqHopPenalty, tqWinSize, NoDupNat, applyHopPenalty, ewmaStep, sumNats, windowAvg, pushWindow, betterNeigh, selectBestAux, selectBestNeigh, findOrig, modOrig, findNeigh, upsertNeigh, findOrig_mem, findOrig_none, findOrig_isNone, modOrig_mem, modOrig_same, modOrig_other, findNeigh_mem, findNeigh_none, findNeigh_isNone, modOrig_length, sumNats_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findOrig_gs, findOrig_gn, findNeigh_gs, findNeigh_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNats_app_add, NoDupNat_neighAddr_ap_id, NoDupNat_origAddr_ap_id, NoDupNat_origAddr_modOrig_id, modOrig_yw, modOrig_findOrig_fs, modOrig_findOrig_fo, modOrig_NoDupNat_yk, selectBestAux_pk, findOrig_pk, findNeigh_pk, selectBestNeigh_pk]
  · grind [ValidBatman, stepBatman, tqMax, tqHopPenalty, tqWinSize, NoDupNat, applyHopPenalty, ewmaStep, sumNats, windowAvg, pushWindow, betterNeigh, selectBestAux, selectBestNeigh, findOrig, modOrig, findNeigh, upsertNeigh, findOrig_mem, findOrig_none, findOrig_isNone, modOrig_mem, modOrig_same, modOrig_other, findNeigh_mem, findNeigh_none, findNeigh_isNone, modOrig_length, sumNats_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findOrig_gs, findOrig_gn, findNeigh_gs, findNeigh_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNats_app_add, NoDupNat_neighAddr_ap_id, NoDupNat_origAddr_ap_id, NoDupNat_origAddr_modOrig_id, modOrig_yw, modOrig_findOrig_fs, modOrig_findOrig_fo, modOrig_NoDupNat_yk, selectBestAux_pk, findOrig_pk, findNeigh_pk, selectBestNeigh_pk]
  · grind [ValidBatman, stepBatman, tqMax, tqHopPenalty, tqWinSize, NoDupNat, applyHopPenalty, ewmaStep, sumNats, windowAvg, pushWindow, betterNeigh, selectBestAux, selectBestNeigh, findOrig, modOrig, findNeigh, upsertNeigh, findOrig_mem, findOrig_none, findOrig_isNone, modOrig_mem, modOrig_same, modOrig_other, findNeigh_mem, findNeigh_none, findNeigh_isNone, modOrig_length, sumNats_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findOrig_gs, findOrig_gn, findNeigh_gs, findNeigh_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumNats_app_add, NoDupNat_neighAddr_ap_id, NoDupNat_origAddr_ap_id, NoDupNat_origAddr_modOrig_id, modOrig_yw, modOrig_findOrig_fs, modOrig_findOrig_fo, modOrig_NoDupNat_yk, selectBestAux_pk, findOrig_pk, findNeigh_pk, selectBestNeigh_pk]
  · exact run_ok _ _ ini
  · rename_i h; exact ((sn _).1 _ h).1
  · rename_i h; exact ((sn _).1 _ h).2.1
  · rename_i h n m; have a := (sn _).1 _ h; have b := a.2.2 n m; unfold G at b; omega
  · rename_i h n m q; have a := (sn _).1 _ h; have b := a.2.2 n m; unfold G at b; omega
  · rename_i a b c; exact c8 _ _ b c
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
