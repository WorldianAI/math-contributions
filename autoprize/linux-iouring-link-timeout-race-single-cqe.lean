/-
  AutoPrize (autoprize.org), problem linux-iouring-link-timeout-race-single-cqe
  Accepted 2026-12-31, proof id 61210, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getPair_mem (k : Nat) (l : List LinkedPair) (e : LinkedPair) (h : getPair k l = some e) : e ∈ l ∧ e.pairId = k := by
  induction l <;> first | grind [getPair] | grind (splits := 20) [getPair, Option.isSome]
theorem getPair_none (k : Nat) (l : List LinkedPair) (h : getPair k l = none) : ∀ e ∈ l, e.pairId ≠ k := by
  induction l <;> first | grind [getPair] | grind (splits := 20) [getPair, Option.isSome]
theorem getPair_isNone (k : Nat) (l : List LinkedPair) (h : (getPair k l).isSome = false) : getPair k l = none := by
  induction l <;> first | grind [getPair, Option.isSome] | grind (splits := 20) [getPair, Option.isSome, Option.isSome]
theorem updatePair_mem (k : Nat) (fn : LinkedPair → LinkedPair) (l : List LinkedPair) (x : LinkedPair) (h : x ∈ updatePair k fn l) : x ∈ l ∨ ∃ e, getPair k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getPair, updatePair] | grind (splits := 20) [getPair, updatePair, Option.isSome]
theorem updatePair_same (k : Nat) (fn : LinkedPair → LinkedPair) (l : List LinkedPair) (hf : ∀ e, (fn e).pairId = e.pairId) : getPair k (updatePair k fn l) = (getPair k l).map fn := by
  induction l <;> first | grind [getPair, updatePair] | grind (splits := 20) [getPair, updatePair, Option.isSome]
theorem updatePair_other (k j : Nat) (fn : LinkedPair → LinkedPair) (l : List LinkedPair) (hf : ∀ e, (fn e).pairId = e.pairId) (h : j ≠ k) : getPair j (updatePair k fn l) = getPair j l := by
  induction l <;> first | grind [getPair, updatePair] | grind (splits := 20) [getPair, updatePair, Option.isSome]
theorem updatePair_length (k : Nat) (fn : LinkedPair → LinkedPair) (l : List LinkedPair) : (updatePair k fn l).length = l.length := by
  induction l <;> first | grind [updatePair] | grind (splits := 20) [updatePair, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getPair_gs (id : Nat) (l : List LinkedPair) (x : LinkedPair) (h : getPair id l = some x) : x ∈ l ∧ (x.pairId == id) := by
  induction l <;> first | grind [getPair] | grind (splits := 20) [getPair, Option.isSome]
theorem getPair_gn (id : Nat) (l : List LinkedPair) (h : getPair id l = none) : ∀ x ∈ l, ¬(x.pairId == id) := by
  induction l <;> first | grind [getPair] | grind (splits := 20) [getPair, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countTargetCqes_app_add (pid : Nat) (tgt : CqeTarget) (l m : List LinkCqe) : countTargetCqes pid tgt (l ++ m) = countTargetCqes pid tgt l + countTargetCqes pid tgt m := by
  induction l <;> first | grind [countTargetCqes] | grind (splits := 20) [countTargetCqes, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_pairId_ap_id (a : LinkCqe) (l : List LinkCqe) (h : NoDupNat (l.map (·.pairId))) (h2 : ∀ x ∈ l, x.pairId ≠ a.pairId) : NoDupNat ((l ++ [a]).map (·.pairId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updatePair_pairId_s_hh (id : Nat) (f : LinkedPair → LinkedPair) (l : List LinkedPair) (hf_f : ∀ x, (f x).pairId = x.pairId) : ((updatePair id f l).map (·.pairId)).Sublist (l.map (·.pairId)) := by
  induction l with
  | nil => simp [updatePair]
  | cons a0 t ih =>
    simp only [updatePair, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_pairId_updatePair_id (id : Nat) (f : LinkedPair → LinkedPair) (l : List LinkedPair) (hf_f : ∀ x, (f x).pairId = x.pairId) (h : NoDupNat (l.map (·.pairId))) : NoDupNat ((updatePair id f l).map (·.pairId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updatePair_pairId_s_hh id f l hf_f)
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
theorem NoDupNat_LinkCqe_pairId_uq_hh (l : List LinkCqe) (hn : NoDupNat (l.map (·.pairId))) (x y : LinkCqe) (hx : x ∈ l) (hy : y ∈ l) (e : x.pairId = y.pairId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_LinkCqe_pairId_ax_hh (l : List LinkCqe) (a : LinkCqe) (hn : NoDupNat (l.map (·.pairId))) (h : ∀ y ∈ l, y.pairId ≠ a.pairId) : NoDupNat ((l ++ [a]).map (·.pairId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_LinkedPair_pairId_uq_hh (l : List LinkedPair) (hn : NoDupNat (l.map (·.pairId))) (x y : LinkedPair) (hx : x ∈ l) (hy : y ∈ l) (e : x.pairId = y.pairId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_LinkedPair_pairId_ax_hh (l : List LinkedPair) (a : LinkedPair) (hn : NoDupNat (l.map (·.pairId))) (h : ∀ y ∈ l, y.pairId ≠ a.pairId) : NoDupNat ((l ++ [a]).map (·.pairId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updatePair_yw (id0 : Nat) (f0 : LinkedPair → LinkedPair) (l : List LinkedPair) (x : LinkedPair) (h : x ∈ updatePair id0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.pairId = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updatePair] at h
  | cons a0 t ih => simp only [updatePair] at h; grind
theorem updatePair_yz_hh (id0 : Nat) (f0 : LinkedPair → LinkedPair) (l : List LinkedPair) (h : ∀ y ∈ l, y.pairId ≠ id0) : updatePair id0 f0 l = l := by
  induction l with
  | nil => simp [updatePair]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updatePair, *]
theorem updatePair_pairId_yk_hh (id0 : Nat) (f0 : LinkedPair → LinkedPair) (l : List LinkedPair) (hf : ∀ y, (f0 y).pairId = y.pairId) (hn : (l.map (·.pairId)).Nodup) (x : LinkedPair) (h : x ∈ updatePair id0 f0 l) : (x ∈ l ∧ x.pairId ≠ id0) ∨ ∃ y ∈ l, y.pairId = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updatePair] at h
  | cons a0 t ih => have hz := updatePair_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updatePair] at h; grind
theorem updatePair_getPair_fs (id0 : Nat) (f0 : LinkedPair → LinkedPair) (l : List LinkedPair) (hf : ∀ y, (f0 y).pairId = y.pairId) : getPair id0 (updatePair id0 f0 l) = (getPair id0 l).map f0 := by
  induction l with
  | nil => simp [updatePair, getPair]
  | cons a0 t ih => by_cases c : a0.pairId = id0 <;> simp [updatePair, getPair, c, hf, ih]
theorem updatePair_getPair_fo (id0 : Nat) (f0 : LinkedPair → LinkedPair) (l : List LinkedPair) (j : Nat) (hf : ∀ y, (f0 y).pairId = y.pairId) (hj : j ≠ id0) : getPair j (updatePair id0 f0 l) = getPair j l := by
  induction l with
  | nil => simp [updatePair, getPair]
  | cons a0 t ih => by_cases c : a0.pairId = id0 <;> by_cases c2 : a0.pairId = j <;> first | (simp [updatePair, getPair, c, c2, hf, ih]; done) | (simp [updatePair, getPair, c, c2, hf, ih] <;> simp_all; done) | grind [updatePair, getPair]
theorem updatePair_NoDupNat_yi_hh (id0 : Nat) (f0 : LinkedPair → LinkedPair) (l : List LinkedPair) (y : LinkedPair) (hn : NoDupNat (l.map (·.pairId))) (h : y ∈ l) : (y ∈ updatePair id0 f0 l ∧ y.pairId ≠ id0) ∨ (f0 y ∈ updatePair id0 f0 l ∧ y.pairId = id0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updatePair_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pairId = id0
      · exact Or.inr ⟨by simp [updatePair, c], c⟩
      · exact Or.inl ⟨by simp [updatePair, c], c⟩
    · by_cases c : a0.pairId = id0
      · have e : y.pairId ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updatePair, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updatePair, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updatePair, c, q.1], q.2⟩
grind_pattern updatePair_NoDupNat_yi_hh => updatePair id0 f0 l, y ∈ l
theorem updatePair_NoDupNat_ye_hh (id0 : Nat) (f0 : LinkedPair → LinkedPair) (l : List LinkedPair) (e x : LinkedPair) (hf : ∀ y, (f0 y).pairId = y.pairId) (hn : NoDupNat (l.map (·.pairId))) (hm : e ∈ l) (hk : e.pairId = id0) (h : x ∈ updatePair id0 f0 l) : (x ∈ l ∧ x.pairId ≠ id0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updatePair_pairId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_LinkedPair_pairId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updatePair_NoDupNat_ye_hh => x ∈ updatePair id0 f0 l, e ∈ l
theorem updatePair_NoDupNat_yk (id0 : Nat) (f0 : LinkedPair → LinkedPair) (l : List LinkedPair) (hf : ∀ y, (f0 y).pairId = y.pairId) (hn : NoDupNat (l.map (·.pairId))) (x : LinkedPair) (h : x ∈ updatePair id0 f0 l) : (x ∈ l ∧ x.pairId ≠ id0) ∨ ∃ y ∈ l, y.pairId = id0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updatePair_pairId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getPair_pk_hh (id0 : Nat) (l : List LinkedPair) (e : LinkedPair) (h : getPair id0 l = some e) : e ∈ l ∧ (e.pairId == id0) := by
  induction l generalizing e with
  | nil => simp [getPair] at h
  | cons a0 t ih => first | grind [getPair] | (simp only [getPair] at h; (repeat' split at h) <;> grind)
grind_pattern getPair_pk_hh => getPair id0 l, some e
theorem getPair_pk (id0 : Nat) (l : List LinkedPair) (e : LinkedPair) (h : getPair id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getPair] at h
  | cons a0 t ih => first | grind [getPair] | (simp only [getPair] at h; (repeat' split at h) <;> grind)
theorem countTargetCqes_ml_hh (pid0 : Nat) (tgt0 : CqeTarget) (l : List LinkCqe) (e : LinkCqe) (h : e ∈ l) : countTargetCqes pid0 tgt0 [e] ≤ countTargetCqes pid0 tgt0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countTargetCqes]; omega
                    · have := ih g; simp only [countTargetCqes] at *; omega
grind_pattern countTargetCqes_ml_hh => countTargetCqes pid0 tgt0 l, e ∈ l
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
def cn (g : LinkedPair → Nat) : List LinkedPair → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : LinkedPair → Nat) (l : List LinkedPair) (x : LinkedPair) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : LinkedPair → LinkedPair) (l : List LinkedPair) (p : LinkedPair) (h : getPair i l = some p) (n : NoDupNat (l.map (·.pairId))) (hk : (f p).pairId = p.pairId) : (p ∈ l ∧ p.pairId = i) ∧ (updatePair i f l).map (·.pairId) = l.map (·.pairId) ∧ (∀ x ∈ updatePair i f l, x = f p ∨ (x ∈ l ∧ x.pairId ≠ i)) ∧ (∀ g : LinkedPair → Nat, cn g (updatePair i f l) + g p = cn g l + g (f p)) ∧ getPair i (updatePair i f l) = some (f p) ∧ f p ∈ updatePair i f l ∧ ∀ y ∈ l, y.pairId ≠ i → y ∈ updatePair i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getPair] at h; simp only [updatePair]; split at h
    · rename_i z; cases h; have z' : p.pairId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getPair]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.pairId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getPair]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List LinkedPair) (h : getPair i l = none) : ∀ r ∈ l, r.pairId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getPair] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List LinkedPair) (h : getPair i l = none) : i ∉ l.map (·.pairId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List LinkedPair) (h : NoDupNat (l.map (·.pairId))) (d : LinkedPair) (m : d ∈ l) : getPair d.pairId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getPair]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem bp (a b : PairPhase) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem ct (x : Nat) (t : CqeTarget) (l r : List LinkCqe) : countTargetCqes x t (l ++ r) = countTargetCqes x t l + countTargetCqes x t r := by
  induction l with
  | nil => simp [countTargetCqes]
  | cons a t ih => simp only [List.cons_append, countTargetCqes, ih]; omega
theorem ap (x i : Nat) (t : CqeTarget) (l : List LinkCqe) (a b : CqeCode) : countTargetCqes x t (l ++ [⟨i, .mainReq, a⟩, ⟨i, .linkTimeout, b⟩]) = countTargetCqes x t l + if i = x then 1 else 0 := by
  rw [ct]; by_cases z : i = x
  · rw [if_pos z, z]; cases t <;> simp [countTargetCqes] <;> rfl
  · rw [if_neg z]; have : (i == x) = false := by simpa using z
    simp [countTargetCqes, this]
theorem h0 (x : Nat) (t : CqeTarget) (l : List LinkCqe) (h : countTargetCqes x t l = 0) (c : CqeCode) : ¬ hasCqe x t c l := by
  induction l with
  | nil => exact fun m => (by cases m)
  | cons a r ih => simp only [countTargetCqes] at h; intro m; rcases List.mem_cons.1 m with m | m
                   · rw [← m, if_pos (by cases t <;> simp <;> rfl)] at h; omega
                   · exact ih (by omega) m
theorem z0 (x : Nat) (t : CqeTarget) (l : List LinkCqe) (h : ∀ c ∈ l, c.pairId ≠ x) : countTargetCqes x t l = 0 := by
  induction l with
  | nil => rfl
  | cons a r ih => have : (a.pairId == x) = false := by simpa using h a (by simp)
                   simp only [countTargetCqes, this, Bool.false_and, Bool.false_eq_true, if_false]; rw [ih fun c m => h c (List.mem_cons_of_mem _ m)]
def P (now : Nat) (l : List LinkCqe) (p : LinkedPair) : Prop :=
    (p.phase = .armed → countTargetCqes p.pairId .mainReq l = 0 ∧ countTargetCqes p.pairId .linkTimeout l = 0) ∧
    (p.phase = .timerFired → now ≥ p.deadline ∧ countTargetCqes p.pairId .mainReq l = 0 ∧ countTargetCqes p.pairId .linkTimeout l = 0) ∧
    (p.phase = .resolvedMainWon → countTargetCqes p.pairId .mainReq l = 1 ∧ countTargetCqes p.pairId .linkTimeout l = 1 ∧ hasCqe p.pairId .mainReq .ok l ∧ hasCqe p.pairId .linkTimeout .ecanceled l ∧ ¬hasCqe p.pairId .linkTimeout .etime l) ∧
    (p.phase = .resolvedTimeoutWon → countTargetCqes p.pairId .mainReq l = 1 ∧ countTargetCqes p.pairId .linkTimeout l = 1 ∧ hasCqe p.pairId .mainReq .ecanceled l ∧ hasCqe p.pairId .linkTimeout .etime l ∧ ¬hasCqe p.pairId .mainReq .ok l)
theorem ot (n i : Nat) (l : List LinkCqe) (p : LinkedPair) (h : P n l p) (z : p.pairId ≠ i) (a b : CqeCode) : P n (l ++ [⟨i, .mainReq, a⟩, ⟨i, .linkTimeout, b⟩]) p := by
  have H : ∀ t c, hasCqe p.pairId t c (l ++ [⟨i, .mainReq, a⟩, ⟨i, .linkTimeout, b⟩]) ↔ hasCqe p.pairId t c l := fun t c => by
    unfold hasCqe; rw [List.mem_append]; exact ⟨fun h => h.resolve_right fun m => by
      rcases List.mem_cons.1 m with m | m
      · exact z (congrArg LinkCqe.pairId m)
      · exact z (congrArg LinkCqe.pairId (List.mem_singleton.1 m)), Or.inl⟩
  unfold P at *; simp only [H, ap, if_neg (Ne.symm z), Nat.add_zero]; exact h
def K (s : LinkTimeoutState) : Prop := ValidLinkTimeout s ∧ ∀ c ∈ s.cqes, ∃ p ∈ s.pairs, p.pairId = c.pairId
theorem up (s : LinkTimeoutState) (h : K s) (i : Nat) (p : LinkedPair) (e : getPair i s.pairs = some p) (f : LinkedPair → LinkedPair) (hk : (f p).pairId = p.pairId) (a b : CqeCode) (m1 m2 c d : Nat) (hm : m1 + m2 = s.mainWonCount + s.timeoutWonCount + 1) (v : P s.now (s.cqes ++ [⟨i, .mainReq, a⟩, ⟨i, .linkTimeout, b⟩]) (f p)) : K ⟨s.now, updatePair i f s.pairs, s.cqes ++ [⟨i, .mainReq, a⟩, ⟨i, .linkTimeout, b⟩], m1, m2, c, d⟩ := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h1 hk
  refine ⟨⟨by (try dsimp only); rw [a2]; exact h1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun x m => ?_⟩, fun c m => ?_⟩
  · rcases a3 x m with q | q
    · rw [q]; exact v
    · exact ot _ _ _ x (h3 x q.1) q.2 _ _
  · have T : c.pairId = i → ∃ q ∈ updatePair i f s.pairs, q.pairId = c.pairId := fun q => ⟨_, a6, by rw [hk, a0, q]⟩
    rcases List.mem_append.1 m with m | m
    · obtain ⟨x, x1, x2⟩ := h4 c m; by_cases z : x.pairId = i
      · exact T (x2.symm.trans z)
      · exact ⟨x, a7 x x1 z, x2⟩
    · rcases List.mem_cons.1 m with m | m
      · exact T (by rw [m])
      · exact T (by rw [List.mem_singleton.1 m])
theorem sk (s : LinkTimeoutState) (o : LinkTimeoutOp) (h : K s) : K (stepLinkTimeout s o) := by
  have ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have M : ∀ a m, getPair a s.pairs = some m → m ∈ s.pairs ∧ m.pairId = a := fun a m e => (ku a id _ m e h1 rfl).1
  have C1 : ∀ i t, countTargetCqes i t s.cqes = 0 → ∀ a b, countTargetCqes i t (s.cqes ++ [⟨i, .mainReq, a⟩, ⟨i, .linkTimeout, b⟩]) = 1 := fun i t z a b => by rw [ap, z, if_pos rfl]
  cases o with
  | submitLinked i d =>
    simp only [stepLinkTimeout]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or] at z; have g := gk _ _ (oi _ (Bool.eq_false_iff.2 z.2))
      refine ⟨⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 g, h2, fun x m => ?_⟩, fun c m => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact h3 x m
        · rw [List.mem_singleton.1 m]; have := fun t => z0 i t s.cqes fun c m q => by obtain ⟨x, x1, x2⟩ := h4 c m; exact g (List.mem_map.2 ⟨x, x1, x2.trans q⟩)
          exact ⟨fun _ => ⟨this _, this _⟩, fun k => (by cases k), fun k => (by cases k), fun k => (by cases k)⟩
      · obtain ⟨x, x1, x2⟩ := h4 c m; exact ⟨x, List.mem_append_left _ x1, x2⟩
  | advanceClock t =>
    simp only [stepLinkTimeout]; split
    · exact h
    · exact ⟨⟨h1, h2, fun x m => ⟨(h3 x m).1, fun k => ⟨Nat.le_trans ((h3 x m).2.1 k).1 (Nat.le_add_right _ _), ((h3 x m).2.1 k).2⟩, (h3 x m).2.2⟩⟩, h4⟩
  | timerExpire i =>
    simp only [stepLinkTimeout]; split
    · rename_i p e; split
      · rename_i z; simp only [bp, Bool.and_eq_true, decide_eq_true_eq] at z; have w := h3 p (M _ _ e).1
        obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun x => { x with phase := .timerFired }) _ p e h1 rfl
        refine ⟨⟨by (try dsimp only); rw [a2]; exact h1, h2, fun x m => ?_⟩, fun c m => ?_⟩
        · rcases a3 x m with q | q
          · rw [q]; exact ⟨fun k => (by cases k), fun _ => ⟨z.2, w.1 z.1⟩, fun k => (by cases k), fun k => (by cases k)⟩
          · exact h3 x q.1
        · obtain ⟨x, x1, x2⟩ := h4 c m; by_cases y : x.pairId = i
          · exact ⟨_, a6, by (try dsimp only); rw [a0, ← x2, y]⟩
          · exact ⟨x, a7 x x1 y, x2⟩
      · exact h
    · exact h
  | completeMain i =>
    simp only [stepLinkTimeout]; split
    · rename_i p e; split
      · rename_i z; simp only [bp, Bool.or_eq_true, decide_eq_true_eq] at z; have w := h3 p (M _ _ e).1; rw [(M _ _ e).2] at w
        have Z := z.elim w.1 fun k => (w.2.1 k).2
        refine up s h i p e _ (by rfl) _ _ _ _ _ _ (by omega) ⟨fun k => (by cases k), fun k => (by cases k), fun _ => ?_, fun k => (by cases k)⟩
        dsimp only; rw [(M _ _ e).2]; refine ⟨C1 _ _ Z.1 _ _, C1 _ _ Z.2 _ _, List.mem_append_right _ (by simp), List.mem_append_right _ (by simp), fun m => ?_⟩
        rcases List.mem_append.1 m with m | m
        · exact h0 _ _ _ Z.2 _ m
        · simp at m
      · exact h
    · exact h
  | cancelMainByTimeout i =>
    simp only [stepLinkTimeout]; split
    · rename_i p e; split
      · rename_i z; simp only [bp, decide_eq_true_eq] at z; have w := h3 p (M _ _ e).1; rw [(M _ _ e).2] at w
        have Z := (w.2.1 z).2
        refine up s h i p e _ (by rfl) _ _ _ _ _ _ (by omega) ⟨fun k => (by cases k), fun k => (by cases k), fun k => (by cases k), fun _ => ?_⟩
        dsimp only; rw [(M _ _ e).2]; refine ⟨C1 _ _ Z.1 _ _, C1 _ _ Z.2 _ _, List.mem_append_right _ (by simp), List.mem_append_right _ (by simp), fun m => ?_⟩
        rcases List.mem_append.1 m with m | m
        · exact h0 _ _ _ Z.1 _ m
        · simp at m
      · exact h
    · exact h
theorem V (l : List LinkTimeoutOp) (s : LinkTimeoutState) (h : K s) : K (runLinkTimeout s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons o r ih => exact ih _ (sk s o h)
theorem ini : K initLinkTimeout := ⟨⟨trivial, rfl, fun x m => (by cases m)⟩, fun x m => (by cases m)⟩
theorem cA (s : LinkTimeoutState) (p : LinkedPair) (t : CqeTarget) (h : ValidLinkTimeout s) (a : p ∈ s.pairs) : countTargetCqes p.pairId t s.cqes ≤ 1 := by
  obtain ⟨a, b, c, d⟩ := h.2.2 p a; cases e : p.phase with
  | armed => have := a e; cases t <;> omega
  | timerFired => have := b e; cases t <;> omega
  | resolvedMainWon => have := c e; cases t <;> omega
  | resolvedTimeoutWon => have := d e; cases t <;> omega
theorem cB (s : LinkTimeoutState) (p : LinkedPair) (h : ValidLinkTimeout s) (a : p ∈ s.pairs) : ¬(hasCqe p.pairId .mainReq .ok s.cqes ∧ hasCqe p.pairId .linkTimeout .etime s.cqes) := by
  obtain ⟨a, b, c, d⟩ := h.2.2 p a; rintro ⟨u, v⟩; cases e : p.phase with
  | armed => exact h0 _ _ _ (a e).1 _ u
  | timerFired => exact h0 _ _ _ (b e).2.1 _ u
  | resolvedMainWon => exact (c e).2.2.2.2 v
  | resolvedTimeoutWon => exact (d e).2.2.2.2 u
--nostep
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint ku
--nohint gn
--nohint gk
--nohint mf
--nohint bp
--nohint ct
--nohint ap
--nohint h0
--nohint z0
--nohint P
--nohint ot
--nohint K
--nohint up
--nohint sk
--nohint V
--nohint ini
--nohint cA
--nohint cB



theorem run_ok (ops : List LinkTimeoutOp) (s : LinkTimeoutState) (h : ValidLinkTimeout s) (hf : False) : ValidLinkTimeout (runLinkTimeout s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact (V _ _ ini).1
  · rename_i h a; exact cA _ _ _ h a
  · rename_i h a k; exact cB _ _ h a k
  · grind [ValidLinkTimeout, stepLinkTimeout, NoDupNat, getPair, updatePair, countTargetCqes, hasCqe, getPair_mem, getPair_none, getPair_isNone, updatePair_mem, updatePair_same, updatePair_other, updatePair_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPair_gs, getPair_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countTargetCqes_app_add, NoDupNat_pairId_ap_id, NoDupNat_pairId_updatePair_id, updatePair_yw, updatePair_getPair_fs, updatePair_getPair_fo, updatePair_NoDupNat_yk, getPair_pk]
  · grind [ValidLinkTimeout, stepLinkTimeout, NoDupNat, getPair, updatePair, countTargetCqes, hasCqe, getPair_mem, getPair_none, getPair_isNone, updatePair_mem, updatePair_same, updatePair_other, updatePair_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPair_gs, getPair_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countTargetCqes_app_add, NoDupNat_pairId_ap_id, NoDupNat_pairId_updatePair_id, updatePair_yw, updatePair_getPair_fs, updatePair_getPair_fo, updatePair_NoDupNat_yk, getPair_pk]
  · grind [ValidLinkTimeout, stepLinkTimeout, NoDupNat, getPair, updatePair, countTargetCqes, hasCqe, getPair_mem, getPair_none, getPair_isNone, updatePair_mem, updatePair_same, updatePair_other, updatePair_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPair_gs, getPair_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countTargetCqes_app_add, NoDupNat_pairId_ap_id, NoDupNat_pairId_updatePair_id, updatePair_yw, updatePair_getPair_fs, updatePair_getPair_fo, updatePair_NoDupNat_yk, getPair_pk]
  · grind [ValidLinkTimeout, stepLinkTimeout, NoDupNat, getPair, updatePair, countTargetCqes, hasCqe, getPair_mem, getPair_none, getPair_isNone, updatePair_mem, updatePair_same, updatePair_other, updatePair_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPair_gs, getPair_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countTargetCqes_app_add, NoDupNat_pairId_ap_id, NoDupNat_pairId_updatePair_id, updatePair_yw, updatePair_getPair_fs, updatePair_getPair_fo, updatePair_NoDupNat_yk, getPair_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
