/-
  AutoPrize (autoprize.org), problem linux-ipc-msgrcv-type-prio-qbytes-conserve
  Accepted 2026-12-31, proof id 61170, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getMsg_mem (k : Nat) (l : List MsgItem) (e : MsgItem) (h : getMsg k l = some e) : e ∈ l ∧ e.msgId = k := by
  induction l <;> first | grind [getMsg] | grind (splits := 20) [getMsg, Option.isSome]
theorem getMsg_none (k : Nat) (l : List MsgItem) (h : getMsg k l = none) : ∀ e ∈ l, e.msgId ≠ k := by
  induction l <;> first | grind [getMsg] | grind (splits := 20) [getMsg, Option.isSome]
theorem getMsg_isNone (k : Nat) (l : List MsgItem) (h : (getMsg k l).isSome = false) : getMsg k l = none := by
  induction l <;> first | grind [getMsg, Option.isSome] | grind (splits := 20) [getMsg, Option.isSome, Option.isSome]
theorem sumMsgBytes_getMsg_le (k : Nat) (l : List MsgItem) (e : MsgItem) (h : getMsg k l = some e) : (e.msize) ≤ sumMsgBytes l := by
  induction l <;> first | grind [getMsg, sumMsgBytes] | grind (splits := 20) [getMsg, sumMsgBytes, Option.isSome]
theorem sumMsgBytes_removeMsg (k : Nat) (l : List MsgItem) (e : MsgItem) (h : getMsg k l = some e) : sumMsgBytes (removeMsg k l) + (e.msize) = sumMsgBytes l := by
  induction l <;> first | grind [getMsg, removeMsg, sumMsgBytes] | grind (splits := 20) [getMsg, removeMsg, sumMsgBytes, Option.isSome]
theorem removeMsg_len (k : Nat) (l : List MsgItem) (e : MsgItem) (h : getMsg k l = some e) : (removeMsg k l).length + 1 = l.length := by
  induction l <;> first | grind [getMsg, removeMsg] | grind (splits := 20) [getMsg, removeMsg, Option.isSome]
theorem findExact_mem (k : Nat) (l : List MsgItem) (e : MsgItem) (h : findExact k l = some e) : e ∈ l ∧ e.mtype = k := by
  induction l <;> first | grind [findExact] | grind (splits := 20) [findExact, Option.isSome]
theorem findExact_none (k : Nat) (l : List MsgItem) (h : findExact k l = none) : ∀ e ∈ l, e.mtype ≠ k := by
  induction l <;> first | grind [findExact] | grind (splits := 20) [findExact, Option.isSome]
theorem findExact_isNone (k : Nat) (l : List MsgItem) (h : (findExact k l).isSome = false) : findExact k l = none := by
  induction l <;> first | grind [findExact, Option.isSome] | grind (splits := 20) [findExact, Option.isSome, Option.isSome]
theorem sumMsgBytes_findExact_le (k : Nat) (l : List MsgItem) (e : MsgItem) (h : findExact k l = some e) : (e.msize) ≤ sumMsgBytes l := by
  induction l <;> first | grind [findExact, sumMsgBytes] | grind (splits := 20) [findExact, sumMsgBytes, Option.isSome]
theorem removeMsg_mem (k : Nat) (l : List MsgItem) (x : MsgItem) (h : x ∈ removeMsg k l) : x ∈ l := by
  induction l <;> first | grind [removeMsg] | grind (splits := 20) [removeMsg, Option.isSome]
theorem sumMsgBytes_append (l m : List MsgItem) : sumMsgBytes (l ++ m) = sumMsgBytes l + sumMsgBytes m := by
  induction l <;> first | grind [sumMsgBytes] | grind (splits := 20) [sumMsgBytes, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getMsg_gs (mid : Nat) (l : List MsgItem) (x : MsgItem) (h : getMsg mid l = some x) : x ∈ l ∧ (x.msgId == mid) := by
  induction l <;> first | grind [getMsg] | grind (splits := 20) [getMsg, Option.isSome]
theorem getMsg_gn (mid : Nat) (l : List MsgItem) (h : getMsg mid l = none) : ∀ x ∈ l, ¬(x.msgId == mid) := by
  induction l <;> first | grind [getMsg] | grind (splits := 20) [getMsg, Option.isSome]
theorem removeMsg_gm (mid : Nat) (l : List MsgItem) (x : MsgItem) (h : x ∈ removeMsg mid l) : x ∈ l := by
  induction l <;> first | grind [removeMsg] | grind (splits := 20) [removeMsg, Option.isSome]
theorem removeMsg_gk (mid : Nat) (l : List MsgItem) (x : MsgItem) (h : x ∈ l) (hc : ¬(x.msgId == mid)) : x ∈ removeMsg mid l := by
  induction l <;> first | grind [removeMsg] | grind (splits := 20) [removeMsg, Option.isSome]
theorem removeMsg_getMsg_gl (mid : Nat) (l : List MsgItem) (h : (getMsg mid l).isSome = true) : (removeMsg mid l).length + 1 = l.length := by
  induction l <;> first | grind [removeMsg, getMsg, Option.isSome] | grind (splits := 20) [removeMsg, getMsg, Option.isSome, Option.isSome]
theorem findExact_gs (t : Nat) (l : List MsgItem) (x : MsgItem) (h : findExact t l = some x) : x ∈ l ∧ (x.mtype == t) := by
  induction l <;> first | grind [findExact] | grind (splits := 20) [findExact, Option.isSome]
theorem findExact_gn (t : Nat) (l : List MsgItem) (h : findExact t l = none) : ∀ x ∈ l, ¬(x.mtype == t) := by
  induction l <;> first | grind [findExact] | grind (splits := 20) [findExact, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumMsgBytes_app_add  (l m : List MsgItem) : sumMsgBytes  (l ++ m) = sumMsgBytes  l + sumMsgBytes  m := by
  induction l <;> first | grind [sumMsgBytes] | grind (splits := 20) [sumMsgBytes, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_msgId_ap_id (a : MsgItem) (l : List MsgItem) (h : NoDupNat (l.map (·.msgId))) (h2 : ∀ x ∈ l, x.msgId ≠ a.msgId) : NoDupNat ((l ++ [a]).map (·.msgId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeMsg_msgId_s_hh (mid : Nat) (l : List MsgItem) : ((removeMsg mid l).map (·.msgId)).Sublist (l.map (·.msgId)) := by
  induction l with
  | nil => simp [removeMsg]
  | cons a0 t ih =>
    simp only [removeMsg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_msgId_removeMsg_id (mid : Nat) (l : List MsgItem) (h : NoDupNat (l.map (·.msgId))) : NoDupNat ((removeMsg mid l).map (·.msgId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeMsg_msgId_s_hh mid l)
theorem sumMsgBytes_getMsg_fle  (k0 : Nat) (l0 : List MsgItem) (e0 : MsgItem) (h : getMsg k0 l0 = some e0) : e0.msize ≤ sumMsgBytes l0 := by
  induction l0 with
  | nil => simp [getMsg] at h
  | cons a0 t0 ih =>
    simp only [getMsg] at h; split at h
    · cases h; simp only [sumMsgBytes]; omega
    · have := ih h; simp only [sumMsgBytes]; omega
theorem sumMsgBytes_removeMsg_frm  (k0 : Nat) (l0 : List MsgItem) (e0 : MsgItem) (h : getMsg k0 l0 = some e0) : sumMsgBytes (removeMsg k0 l0) + e0.msize = sumMsgBytes l0 := by
  induction l0 with
  | nil => simp [getMsg] at h
  | cons a0 t0 ih =>
    simp only [getMsg] at h; simp only [removeMsg]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumMsgBytes]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumMsgBytes]; omega
theorem sumMsgBytes_findExact_fle  (k0 : Nat) (l0 : List MsgItem) (e0 : MsgItem) (h : findExact k0 l0 = some e0) : e0.msize ≤ sumMsgBytes l0 := by
  induction l0 with
  | nil => simp [findExact] at h
  | cons a0 t0 ih =>
    simp only [findExact] at h; split at h
    · cases h; simp only [sumMsgBytes]; omega
    · have := ih h; simp only [sumMsgBytes]; omega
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
theorem NoDupNat_MsgItem_msgId_uq_hh (l : List MsgItem) (hn : NoDupNat (l.map (·.msgId))) (x y : MsgItem) (hx : x ∈ l) (hy : y ∈ l) (e : x.msgId = y.msgId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_MsgItem_msgId_ax_hh (l : List MsgItem) (a : MsgItem) (hn : NoDupNat (l.map (·.msgId))) (h : ∀ y ∈ l, y.msgId ≠ a.msgId) : NoDupNat ((l ++ [a]).map (·.msgId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getMsg_pk_hh (mid0 : Nat) (l : List MsgItem) (e : MsgItem) (h : getMsg mid0 l = some e) : e ∈ l ∧ (e.msgId == mid0) := by
  induction l generalizing e with
  | nil => simp [getMsg] at h
  | cons a0 t ih => first | grind [getMsg] | (simp only [getMsg] at h; (repeat' split at h) <;> grind)
grind_pattern getMsg_pk_hh => getMsg mid0 l, some e
theorem getMsg_pk (mid0 : Nat) (l : List MsgItem) (e : MsgItem) (h : getMsg mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getMsg] at h
  | cons a0 t ih => first | grind [getMsg] | (simp only [getMsg] at h; (repeat' split at h) <;> grind)
theorem findExact_pk_hh (t0 : Nat) (l : List MsgItem) (e : MsgItem) (h : findExact t0 l = some e) : e ∈ l ∧ (e.mtype == t0) := by
  induction l generalizing e with
  | nil => simp [findExact] at h
  | cons a0 t ih => first | grind [findExact] | (simp only [findExact] at h; (repeat' split at h) <;> grind)
grind_pattern findExact_pk_hh => findExact t0 l, some e
theorem findExact_pk (t0 : Nat) (l : List MsgItem) (e : MsgItem) (h : findExact t0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findExact] at h
  | cons a0 t ih => first | grind [findExact] | (simp only [findExact] at h; (repeat' split at h) <;> grind)
theorem findMinLeAux_pk (bound0 : Nat) (l : List MsgItem) : ∀ (o : Option MsgItem) (e : MsgItem) (h : findMinLeAux bound0 o l = some e), o = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [findMinLeAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [findMinLeAux] | (cases o <;> simp only [findMinLeAux] at h <;> grind)
theorem sumMsgBytes_ml_hh  (l : List MsgItem) (e : MsgItem) (h : e ∈ l) : sumMsgBytes  [e] ≤ sumMsgBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumMsgBytes]; omega
                    · have := ih g; simp only [sumMsgBytes] at *; omega
grind_pattern sumMsgBytes_ml_hh => sumMsgBytes  l, e ∈ l
theorem removeMsg_rz_hh (mid0 : Nat) (l : List MsgItem) (h : ∀ y ∈ l, y.msgId ≠ mid0) : removeMsg mid0 l = l := by
  induction l with
  | nil => simp [removeMsg]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeMsg, *]
theorem removeMsg_rk_hh (mid0 : Nat) (l : List MsgItem) (hn : (l.map (·.msgId)).Nodup) (x : MsgItem) : x ∈ removeMsg mid0 l ↔ x ∈ l ∧ x.msgId ≠ mid0 := by
  induction l with
  | nil => simp [removeMsg]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeMsg_rz_hh mid0 t; have hm : ∀ y ∈ t, y.msgId ≠ a0.msgId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.msgId = mid0
    · have w := hz (by rw [← c]; exact hm); simp [removeMsg, c, w]; grind
    · simp [removeMsg, c, i]; grind
theorem sumMsgBytes_removeMsg_rm_hh  (mid0 : Nat) (l : List MsgItem) (e : MsgItem) (hn : (l.map (·.msgId)).Nodup) (hm : e ∈ l) (hk : e.msgId = mid0) : sumMsgBytes  (removeMsg mid0 l) + sumMsgBytes  [e] = sumMsgBytes  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeMsg_rz_hh mid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeMsg, sumMsgBytes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.msgId = mid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeMsg, sumMsgBytes, c] at *; omega
theorem List_length_removeMsg_rm_hh  (mid0 : Nat) (l : List MsgItem) (e : MsgItem) (hn : (l.map (·.msgId)).Nodup) (hm : e ∈ l) (hk : e.msgId = mid0) : List.length  (removeMsg mid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeMsg_rz_hh mid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeMsg, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.msgId = mid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeMsg, List.length_cons, c] at *; omega
theorem removeMsg_NoDupNat_ri (mid0 : Nat) (l : List MsgItem) (hn : NoDupNat (l.map (·.msgId))) (x : MsgItem) (h : x ∈ removeMsg mid0 l) : x ∈ l ∧ x.msgId ≠ mid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeMsg_rk_hh _ l hn x).1 h
theorem sumMsgBytes_removeMsg_NoDupNat_rp_hh  (mid0 : Nat) (l : List MsgItem) (e : MsgItem) (hn : NoDupNat (l.map (·.msgId))) (hm : e ∈ l) (hk : e.msgId = mid0) : sumMsgBytes  (removeMsg mid0 l) + sumMsgBytes  [e] = sumMsgBytes  l := by
  rw [NoDupNat_n_hh] at hn; exact sumMsgBytes_removeMsg_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumMsgBytes_removeMsg_NoDupNat_rp_hh => sumMsgBytes  (removeMsg mid0 l), e ∈ l
theorem List_length_removeMsg_NoDupNat_rp_hh  (mid0 : Nat) (l : List MsgItem) (e : MsgItem) (hn : NoDupNat (l.map (·.msgId))) (hm : e ∈ l) (hk : e.msgId = mid0) : List.length  (removeMsg mid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeMsg_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeMsg_NoDupNat_rp_hh => List.length  (removeMsg mid0 l), e ∈ l
theorem sumMsgBytes_removeMsg_lx_hh  (mid0 : Nat) (l : List MsgItem) : sumMsgBytes  (removeMsg mid0 l) ≤ sumMsgBytes  l := by
  induction l with
  | nil => simp [removeMsg, sumMsgBytes]
  | cons a0 t ih => simp only [removeMsg, sumMsgBytes]; (repeat' split) <;> simp_all [sumMsgBytes] <;> omega
grind_pattern sumMsgBytes_removeMsg_lx_hh => sumMsgBytes  (removeMsg mid0 l)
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
theorem gn (i : Nat) (l : List MsgItem) (h : getMsg i l = none) : ∀ r ∈ l, r.msgId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getMsg] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List MsgItem) (h : getMsg i l = none) : i ∉ l.map (·.msgId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem rs (i : Nat) (l : List MsgItem) : (removeMsg i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeMsg]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem rm (m : MsgItem) (l : List MsgItem) (h : NoDupNat (l.map (·.msgId))) (g : m ∈ l) : (removeMsg m.msgId l).length + 1 = l.length ∧ sumMsgBytes (removeMsg m.msgId l) + m.msize = sumMsgBytes l := by
  induction l with
  | nil => cases g
  | cons a t ih =>
    simp only [removeMsg]; rcases List.mem_cons.1 g with g | g
    · rw [g, if_pos (by simp)]; exact ⟨rfl, Nat.add_comm _ _⟩
    · rw [if_neg (by simp; intro e; exact h.1 (List.mem_map.2 ⟨m, g, e.symm⟩))]; have := ih h.2 g; simp only [List.length_cons, sumMsgBytes]; omega
theorem sa (l : List MsgItem) (m : MsgItem) : sumMsgBytes (l ++ [m]) = sumMsgBytes l + m.msize := by
  induction l with
  | nil => simp [sumMsgBytes]
  | cons a t ih => simp only [List.cons_append, sumMsgBytes, ih]; omega
theorem fm (b : Nat) (l : List MsgItem) (o : Option MsgItem) (m : MsgItem) (h : findMinLeAux b o l = some m) : (o = some m ∨ (m ∈ l ∧ m.mtype ≤ b)) ∧ (∀ c, o = some c → m.mtype ≤ c.mtype) ∧ ∀ x ∈ l, x.mtype ≤ b → m.mtype ≤ x.mtype := by
  induction l generalizing o with
  | nil => 
    have h : o = some m := by cases o <;> exact h
    exact ⟨Or.inl h, fun c e => by rw [h] at e; cases e; exact Nat.le_refl _, fun x m => (by cases m)⟩
  | cons a t ih =>
    cases o with
    | none =>
      simp only [findMinLeAux] at h; split at h
      · rename_i z; obtain ⟨h1, h2, h3⟩ := ih _ h; refine ⟨Or.inr ?_, fun c e => (by cases e), fun x k y => ?_⟩
        · rcases h1 with q | q
          · cases q; exact ⟨by simp, z⟩
          · exact ⟨List.mem_cons_of_mem _ q.1, q.2⟩
        · rcases List.mem_cons.1 k with k | k
          · rw [k]; exact h2 a rfl
          · exact h3 x k y
      · rename_i z; obtain ⟨h1, h2, h3⟩ := ih _ h; refine ⟨Or.inr ?_, fun c e => (by cases e), fun x k y => ?_⟩
        · rcases h1 with q | q
          · cases q
          · exact ⟨List.mem_cons_of_mem _ q.1, q.2⟩
        · rcases List.mem_cons.1 k with k | k
          · rw [k] at y; exact absurd y z
          · exact h3 x k y
    | some c =>
      simp only [findMinLeAux] at h; split at h
      · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; obtain ⟨h1, h2, h3⟩ := ih _ h; have w := h2 a rfl; refine ⟨Or.inr ?_, fun d e => by cases e; omega, fun x k y => ?_⟩
        · rcases h1 with q | q
          · cases q; exact ⟨by simp, z.1⟩
          · exact ⟨List.mem_cons_of_mem _ q.1, q.2⟩
        · rcases List.mem_cons.1 k with k | k
          · rw [k]; exact w
          · exact h3 x k y
      · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; obtain ⟨h1, h2, h3⟩ := ih _ h; have w := h2 c rfl; refine ⟨h1.imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩, h2, fun x k y => ?_⟩
        rcases List.mem_cons.1 k with k | k
        · rw [k] at y ⊢; omega
        · exact h3 x k y
theorem fe (t : Nat) (l : List MsgItem) (m : MsgItem) (h : findExact t l = some m) : m ∈ l := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findExact] at h; split at h
                   · cases h; simp
                   · exact List.mem_cons_of_mem _ (ih h)
theorem sm (c : MsgSelector) (l : List MsgItem) (m : MsgItem) (h : selectMsg c l = some m) : m ∈ l := by
  cases c with
  | anyFirst => cases l with
                | nil => cases h
                | cons a t => cases h; simp
  | exactType t => exact fe _ _ _ h
  | leMinType b => rcases (fm _ _ _ _ h).1 with q | q
                   · cases q
                   · exact q.1
theorem step_ok (s : MsgQState) (o : MsgOp) (h : ValidMsgQ s) : ValidMsgQ (stepMsgQ s o) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases o with
  | msgsnd i t z =>
    simp only [stepMsgQ]; split
    · exact h
    · rename_i y; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_false_iff_not, beq_eq_false_iff_ne] at y
      refine ⟨by dsimp only; rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ y.1.2)), fun m k => ?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, by dsimp only; omega, by dsimp only; rw [sa, h5], by dsimp only; omega⟩
      rcases List.mem_append.1 k with k | k
      · exact h2 m k
      · rw [List.mem_singleton.1 k]; have := y.1.1; dsimp only; omega
  | msgrcv c =>
    simp only [stepMsgQ]; split
    · exact h
    · rename_i m e; have k := sm _ _ _ e; have q := rm m _ h1 k; have p := (rs m.msgId s.msgs)
      exact ⟨ns _ _ h1 (p.map _), fun x y => h2 x (p.subset y), by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint rs
--nohint rm
--nohint sa
--nohint fm
--nohint fe
--nohint sm



theorem run_ok (ops : List MsgOp) : ∀ s, ValidMsgQ s → ValidMsgQ (runMsgQ s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (qbytes : Nat) : ValidMsgQ (initMsgQ qbytes) := by
  first | (simp [ValidMsgQ, initMsgQ, NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]; done) | grind [ValidMsgQ, initMsgQ, NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri] | (simp [ValidMsgQ, initMsgQ, NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]; omega)
theorem reach_ok (qbytes : Nat) (ops : List MsgOp) : ValidMsgQ (runMsgQ (initMsgQ qbytes) ops) := run_ok ops _ (init_ok qbytes)
grind_pattern reach_ok => runMsgQ (initMsgQ qbytes) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsgQ, initMsgQ, NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]; done) | grind [ValidMsgQ, initMsgQ, NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri] | (simp [ValidMsgQ, initMsgQ, NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]; omega))
  · (simp_all [NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgWitness, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgWitness, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgWitness, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgWitness, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgWitness, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgWitness, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]; done)
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]
  · rename_i h; rcases (fm _ _ _ _ h).1 with q | q
    · cases q
    · exact q.2
  · rename_i h x m k; exact (fm _ _ _ _ h).2.2 _ m k
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, getMsg, removeMsg, sumMsgBytes, findExact, findMinLeAux, selectMsg, getMsg_mem, getMsg_none, getMsg_isNone, sumMsgBytes_getMsg_le, sumMsgBytes_removeMsg, removeMsg_len, findExact_mem, findExact_none, findExact_isNone, sumMsgBytes_findExact_le, removeMsg_mem, sumMsgBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMsg_gs, getMsg_gn, removeMsg_gm, removeMsg_gk, removeMsg_getMsg_gl, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumMsgBytes_app_add, NoDupNat_msgId_ap_id, NoDupNat_msgId_removeMsg_id, sumMsgBytes_getMsg_fle, sumMsgBytes_removeMsg_frm, sumMsgBytes_findExact_fle, getMsg_pk, findExact_pk, findMinLeAux_pk, removeMsg_NoDupNat_ri]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
