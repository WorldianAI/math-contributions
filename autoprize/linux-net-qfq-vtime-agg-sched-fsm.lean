/-
  AutoPrize (autoprize.org), problem linux-net-qfq-vtime-agg-sched-fsm
  Accepted 2026-12-31, proof id 60794, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasId_iff (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_f (k : Nat) (l : List Nat) (h : hasId k l = false) : k ∉ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app (k : Nat) (l m : List Nat) : hasId k (l ++ m) = (hasId k l || hasId k m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem allPos_mem (l : List Nat) (e : Nat) (h : allPos l) (hm : e ∈ l) : 1 ≤ e := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem allAggsValid_mem (l : List QfqAgg) (e : QfqAgg) (h : allAggsValid l) (hm : e ∈ l) : 1 ≤ e.invWeight ∧ e.q ≠ [] ∧ allPos e.q ∧ e.finishTag = e.startTag + headNat e.q * e.invWeight := by
  induction l <;> first | grind [allAggsValid] | grind (splits := 20) [allAggsValid, Option.isSome]
theorem sumNat_append (l m : List Nat) : sumNat (l ++ m) = sumNat l + sumNat m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem sumAggPkts_append (l m : List QfqAgg) : sumAggPkts (l ++ m) = sumAggPkts l + sumAggPkts m := by
  induction l <;> first | grind [sumAggPkts] | grind (splits := 20) [sumAggPkts, Option.isSome]
theorem sumAggBytes_append (l m : List QfqAgg) : sumAggBytes (l ++ m) = sumAggBytes l + sumAggBytes m := by
  induction l <;> first | grind [sumAggBytes] | grind (splits := 20) [sumAggBytes, Option.isSome]
theorem allPos_append (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem allAggsValid_append (l m : List QfqAgg) : allAggsValid (l ++ m) ↔ allAggsValid l ∧ allAggsValid m := by
  induction l <;> first | grind [allAggsValid] | grind (splits := 20) [allAggsValid, Option.isSome]
theorem appendPktAgg_len_le (aid b : Nat) (l : List QfqAgg) : (appendPktAgg aid b l).length ≤ l.length := by
  induction l <;> first | grind [appendPktAgg] | grind (splits := 20) [appendPktAgg, Option.isSome]
theorem appendPktAgg_len_eq (aid b : Nat) (l : List QfqAgg) : (appendPktAgg aid b l).length = l.length := by
  induction l <;> first | grind [appendPktAgg] | grind (splits := 20) [appendPktAgg, Option.isSome]
theorem popAggHead_len_le (aid : Nat) (l : List QfqAgg) : (popAggHead aid l).length ≤ l.length := by
  induction l <;> first | grind [popAggHead] | grind (splits := 20) [popAggHead, Option.isSome]
theorem sumAggPkts_popAggHead_le (aid : Nat) (l : List QfqAgg) : sumAggPkts (popAggHead aid l) ≤ sumAggPkts l := by
  induction l <;> first | grind [popAggHead, sumAggPkts] | grind (splits := 20) [popAggHead, sumAggPkts, Option.isSome]
theorem allPos_cat (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem allAggsValid_cat (l m : List QfqAgg) : allAggsValid (l ++ m) ↔ allAggsValid l ∧ allAggsValid m := by
  induction l <;> first | grind [allAggsValid] | grind (splits := 20) [allAggsValid, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasId_iff] | grind (splits := 20) [noDupNat, hasId_iff, Option.isSome]
theorem hasAgg_ex_aid (k : Nat) (l : List QfqAgg) : hasAgg k l = true ↔ ∃ e ∈ l, e.aid = k := by
  induction l <;> first | grind [hasAgg] | grind (splits := 20) [hasAgg, Option.isSome]
theorem allPos_gp  (l : List Nat) (x : Nat) (h : allPos l) (hm : x ∈ l) : (1 ≤ x) := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem hasAgg_gx (aid : Nat) (l : List QfqAgg) : hasAgg aid l = true ↔ ∃ x ∈ l, (x.aid == aid) := by
  induction l <;> first | grind [hasAgg] | grind (splits := 20) [hasAgg, Option.isSome]
theorem allAggsValid_gp  (l : List QfqAgg) (x : QfqAgg) (h : allAggsValid l) (hm : x ∈ l) : (1 ≤ x.invWeight ∧ x.q ≠ [] ∧ allPos x.q ∧ x.finishTag = x.startTag + headNat x.q * x.invWeight) := by
  induction l <;> first | grind [allAggsValid] | grind (splits := 20) [allAggsValid, Option.isSome]
theorem hasId_mt (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem sumNat_app_add  (l m : List Nat) : sumNat  (l ++ m) = sumNat  l + sumNat  m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem hasId_app_or (x : Nat) (l m : List Nat) : hasId x (l ++ m) = (hasId x l || hasId x m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasAgg_app_or (aid : Nat) (l m : List QfqAgg) : hasAgg aid (l ++ m) = (hasAgg aid l || hasAgg aid m) := by
  induction l <;> first | grind [hasAgg] | grind (splits := 20) [hasAgg, Option.isSome]
theorem sumAggPkts_app_add  (l m : List QfqAgg) : sumAggPkts  (l ++ m) = sumAggPkts  l + sumAggPkts  m := by
  induction l <;> first | grind [sumAggPkts] | grind (splits := 20) [sumAggPkts, Option.isSome]
theorem sumAggBytes_app_add  (l m : List QfqAgg) : sumAggBytes  (l ++ m) = sumAggBytes  l + sumAggBytes  m := by
  induction l <;> first | grind [sumAggBytes] | grind (splits := 20) [sumAggBytes, Option.isSome]
theorem aggIds_i_hh (l : List QfqAgg) : aggIds l = l.map (·.aid) := by
  induction l <;> simp_all [aggIds]
theorem hasId_m_hh (k : Nat) (l : List Nat) : hasId k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a0 t ih => simp only [hasId]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasId_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasId_m_hh]
theorem appendPktAgg_aid_s_hh (aid b : Nat) (l : List QfqAgg) : ((appendPktAgg aid b l).map (·.aid)).Sublist (l.map (·.aid)) := by
  induction l with
  | nil => simp [appendPktAgg]
  | cons a0 t ih =>
    simp only [appendPktAgg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem popAggHead_aid_s_hh (aid : Nat) (l : List QfqAgg) : ((popAggHead aid l).map (·.aid)).Sublist (l.map (·.aid)) := by
  induction l with
  | nil => simp [popAggHead]
  | cons a0 t ih =>
    simp only [popAggHead, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_aggIds_ap_id (a : QfqAgg) (l : List QfqAgg) (h : noDupNat (aggIds l)) (h2 : ∀ x ∈ l, x.aid ≠ a.aid) : noDupNat (aggIds (l ++ [a])) := by
  rw [aggIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem noDupNat_aggIds_appendPktAgg_id (aid b : Nat) (l : List QfqAgg) (h : noDupNat (aggIds l)) : noDupNat (aggIds (appendPktAgg aid b l)) := by
  rw [aggIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (appendPktAgg_aid_s_hh aid b l)
theorem noDupNat_aggIds_popAggHead_id (aid : Nat) (l : List QfqAgg) (h : noDupNat (aggIds l)) : noDupNat (aggIds (popAggHead aid l)) := by
  rw [aggIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (popAggHead_aid_s_hh aid l)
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
theorem noDupNat_QfqAgg_aid_uq_hh (l : List QfqAgg) (hn : noDupNat (l.map (·.aid))) (x y : QfqAgg) (hx : x ∈ l) (hy : y ∈ l) (e : x.aid = y.aid) : x = y := by
  rw [noDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupNat_QfqAgg_aid_ax_hh (l : List QfqAgg) (a : QfqAgg) (hn : noDupNat (l.map (·.aid))) (h : ∀ y ∈ l, y.aid ≠ a.aid) : noDupNat ((l ++ [a]).map (·.aid)) := by
  rw [noDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem appendPktAgg_yw (aid0 b0 : Nat) (l : List QfqAgg) (x : QfqAgg) (h : x ∈ appendPktAgg aid0 b0 l) : x ∈ l ∨ ∃ y ∈ l, y.aid = aid0 ∧ x = (fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) y := by
  induction l with
  | nil => simp [appendPktAgg] at h
  | cons a0 t ih => simp only [appendPktAgg] at h; grind
theorem appendPktAgg_yz_hh (aid0 b0 : Nat) (l : List QfqAgg) (h : ∀ y ∈ l, y.aid ≠ aid0) : appendPktAgg aid0 b0 l = l := by
  induction l with
  | nil => simp [appendPktAgg]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [appendPktAgg, *]
theorem appendPktAgg_aid_yk_hh (aid0 b0 : Nat) (l : List QfqAgg) (hf : ∀ y, ((fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) y).aid = y.aid) (hn : (l.map (·.aid)).Nodup) (x : QfqAgg) (h : x ∈ appendPktAgg aid0 b0 l) : (x ∈ l ∧ x.aid ≠ aid0) ∨ ∃ y ∈ l, y.aid = aid0 ∧ x = (fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) y := by
  induction l with
  | nil => simp [appendPktAgg] at h
  | cons a0 t ih => have hz := appendPktAgg_yz_hh aid0 b0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [appendPktAgg] at h; grind
theorem sumAggPkts_appendPktAgg_ym_hh  (aid0 b0 : Nat) (l : List QfqAgg) (e : QfqAgg) (hn : (l.map (·.aid)).Nodup) (hm : e ∈ l) (hk : e.aid = aid0) : sumAggPkts  (appendPktAgg aid0 b0 l) + sumAggPkts  [e] = sumAggPkts  l + sumAggPkts  [(fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := appendPktAgg_yz_hh aid0 b0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [appendPktAgg, sumAggPkts, w, hk]; try omega
    · have := i g; have c : ¬ (a0.aid = aid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [appendPktAgg, sumAggPkts, c] at *; omega
theorem sumAggPkts_appendPktAgg_noDupNat_yp_hh  (aid0 b0 : Nat) (l : List QfqAgg) (e : QfqAgg) (hn : noDupNat (l.map (·.aid))) (hm : e ∈ l) (hk : e.aid = aid0) : sumAggPkts  (appendPktAgg aid0 b0 l) + sumAggPkts  [e] = sumAggPkts  l + sumAggPkts  [(fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) e] := by
  rw [noDupNat_n_hh] at hn; exact sumAggPkts_appendPktAgg_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumAggPkts_appendPktAgg_noDupNat_yp_hh => sumAggPkts  (appendPktAgg aid0 b0 l), e ∈ l
theorem sumAggBytes_appendPktAgg_ym_hh  (aid0 b0 : Nat) (l : List QfqAgg) (e : QfqAgg) (hn : (l.map (·.aid)).Nodup) (hm : e ∈ l) (hk : e.aid = aid0) : sumAggBytes  (appendPktAgg aid0 b0 l) + sumAggBytes  [e] = sumAggBytes  l + sumAggBytes  [(fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := appendPktAgg_yz_hh aid0 b0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [appendPktAgg, sumAggBytes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.aid = aid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [appendPktAgg, sumAggBytes, c] at *; omega
theorem sumAggBytes_appendPktAgg_noDupNat_yp_hh  (aid0 b0 : Nat) (l : List QfqAgg) (e : QfqAgg) (hn : noDupNat (l.map (·.aid))) (hm : e ∈ l) (hk : e.aid = aid0) : sumAggBytes  (appendPktAgg aid0 b0 l) + sumAggBytes  [e] = sumAggBytes  l + sumAggBytes  [(fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) e] := by
  rw [noDupNat_n_hh] at hn; exact sumAggBytes_appendPktAgg_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumAggBytes_appendPktAgg_noDupNat_yp_hh => sumAggBytes  (appendPktAgg aid0 b0 l), e ∈ l
theorem appendPktAgg_noDupNat_yi_hh (aid0 b0 : Nat) (l : List QfqAgg) (y : QfqAgg) (hn : noDupNat (l.map (·.aid))) (h : y ∈ l) : (y ∈ appendPktAgg aid0 b0 l ∧ y.aid ≠ aid0) ∨ ((fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) y ∈ appendPktAgg aid0 b0 l ∧ y.aid = aid0) := by
  rw [noDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := appendPktAgg_yz_hh aid0 b0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.aid = aid0
      · exact Or.inr ⟨by simp [appendPktAgg, c], c⟩
      · exact Or.inl ⟨by simp [appendPktAgg, c], c⟩
    · by_cases c : a0.aid = aid0
      · have e : y.aid ≠ aid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [appendPktAgg, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [appendPktAgg, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [appendPktAgg, c, q.1], q.2⟩
grind_pattern appendPktAgg_noDupNat_yi_hh => appendPktAgg aid0 b0 l, y ∈ l
theorem appendPktAgg_noDupNat_ye_hh (aid0 b0 : Nat) (l : List QfqAgg) (e x : QfqAgg) (hf : ∀ y, ((fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) y).aid = y.aid) (hn : noDupNat (l.map (·.aid))) (hm : e ∈ l) (hk : e.aid = aid0) (h : x ∈ appendPktAgg aid0 b0 l) : (x ∈ l ∧ x.aid ≠ aid0) ∨ x = (fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) e := by
  have q := hn; rw [noDupNat_n_hh] at q
  rcases appendPktAgg_aid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupNat_QfqAgg_aid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern appendPktAgg_noDupNat_ye_hh => x ∈ appendPktAgg aid0 b0 l, e ∈ l
theorem appendPktAgg_noDupNat_yk (aid0 b0 : Nat) (l : List QfqAgg) (hf : ∀ y, ((fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) y).aid = y.aid) (hn : noDupNat (l.map (·.aid))) (x : QfqAgg) (h : x ∈ appendPktAgg aid0 b0 l) : (x ∈ l ∧ x.aid ≠ aid0) ∨ ∃ y ∈ l, y.aid = aid0 ∧ x = (fun w1 : QfqAgg => { w1 with q := w1.q ++ [b0] }) y := by
  rw [noDupNat_n_hh] at hn; exact appendPktAgg_aid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem pickBestEligible_pk_hh (v0 : Nat) (l : List QfqAgg) (e : QfqAgg) (h : pickBestEligible v0 l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [pickBestEligible] at h
  | cons a0 t ih => first | grind [pickBestEligible] | (simp only [pickBestEligible] at h; (repeat' split at h) <;> grind)
grind_pattern pickBestEligible_pk_hh => pickBestEligible v0 l, some e
theorem pickBestEligible_pk (v0 : Nat) (l : List QfqAgg) (e : QfqAgg) (h : pickBestEligible v0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [pickBestEligible] at h
  | cons a0 t ih => first | grind [pickBestEligible] | (simp only [pickBestEligible] at h; (repeat' split at h) <;> grind)
theorem sumAggPkts_ml_hh  (l : List QfqAgg) (e : QfqAgg) (h : e ∈ l) : sumAggPkts  [e] ≤ sumAggPkts  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumAggPkts]; omega
                    · have := ih g; simp only [sumAggPkts] at *; omega
grind_pattern sumAggPkts_ml_hh => sumAggPkts  l, e ∈ l
theorem sumAggBytes_ml_hh  (l : List QfqAgg) (e : QfqAgg) (h : e ∈ l) : sumAggBytes  [e] ≤ sumAggBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumAggBytes]; omega
                    · have := ih g; simp only [sumAggBytes] at *; omega
grind_pattern sumAggBytes_ml_hh => sumAggBytes  l, e ∈ l
theorem sumAggPkts_popAggHead_lx_hh  (aid0 : Nat) (l : List QfqAgg) : sumAggPkts  (popAggHead aid0 l) ≤ sumAggPkts  l := by
  induction l with
  | nil => simp [popAggHead, sumAggPkts]
  | cons a0 t ih => simp only [popAggHead, sumAggPkts]; (repeat' split) <;> simp_all [sumAggPkts] <;> omega
grind_pattern sumAggPkts_popAggHead_lx_hh => sumAggPkts  (popAggHead aid0 l)
theorem pickBestEligible_bz_hh (v0 : Nat) (l : List QfqAgg) : (pickBestEligible v0 l = none → ∀ x1 ∈ l, ¬ (x1.startTag ≤ v0)) ∧ ∀ b1, pickBestEligible v0 l = some b1 → (∃ x1 ∈ l, (x1.startTag ≤ v0) ∧ b1 = x1) ∧ ∀ x1 ∈ l, (x1.startTag ≤ v0) → b1.finishTag ≤ x1.finishTag := by
  induction l with
  | nil => simp [pickBestEligible]
  | cons a t ih => simp only [pickBestEligible]; constructor <;> grind
theorem pickBestEligible_be (v0 : Nat) (l : List QfqAgg) (b1 : QfqAgg) (h : pickBestEligible v0 l = some b1) : ∃ x1 ∈ l, (x1.startTag ≤ v0) ∧ b1 = x1 := ((pickBestEligible_bz_hh v0 l).2 b1 h).1
theorem pickBestEligible_bl (v0 : Nat) (l : List QfqAgg) (b1 : QfqAgg) (h : pickBestEligible v0 l = some b1) (x1 : QfqAgg) (h1 : x1 ∈ l) (h2 : x1.startTag ≤ v0) : b1.finishTag ≤ x1.finishTag := ((pickBestEligible_bz_hh v0 l).2 b1 h).2 x1 h1 h2
--auto
theorem hi (x : Nat) (l : List Nat) : hasId x l = false ↔ x ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a t ih => simp only [hasId]; split
                   · rename_i z; simp only [beq_iff_eq] at z; simp [z]
                   · rename_i z; simp only [beq_iff_eq] at z; rw [ih, List.mem_cons, not_or]; exact ⟨fun h => ⟨fun e => z e.symm, h⟩, fun h => h.2⟩
theorem ha (x : Nat) (l : List QfqAgg) : hasAgg x l = true ↔ x ∈ aggIds l := by
  induction l with
  | nil => simp [hasAgg, aggIds]
  | cons a t ih => simp only [hasAgg, aggIds]; split
                   · rename_i z; simp only [beq_iff_eq] at z; simp [z]
                   · rename_i z; simp only [beq_iff_eq] at z; rw [ih, List.mem_cons]; exact ⟨Or.inr, fun h => h.resolve_left (fun e => z e.symm)⟩
def V (a : QfqAgg) : Prop := 1 ≤ a.invWeight ∧ a.q ≠ [] ∧ allPos a.q ∧ a.finishTag = a.startTag + headNat a.q * a.invWeight
theorem vi (a : QfqAgg) (l : List QfqAgg) : allAggsValid (a :: l) ↔ V a ∧ allAggsValid l := by simp only [allAggsValid, V, and_assoc]
theorem vm (l : List QfqAgg) (h : allAggsValid l) : ∀ a ∈ l, V a := by
  induction l with
  | nil => intro a m; cases m
  | cons b t ih => rw [vi] at h; intro a m; rcases List.mem_cons.1 m with m | m
                   · rw [m]; exact h.1
                   · exact ih h.2 a m
theorem qa (l : List Nat) (b : Nat) (h : allPos l) (p : 1 ≤ b) : allPos (l ++ [b]) ∧ sumNat (l ++ [b]) = sumNat l + b := by
  induction l with
  | nil => exact ⟨⟨p, trivial⟩, by simp [sumNat]⟩
  | cons a t ih => have i := ih h.2; exact ⟨⟨h.1, i.1⟩, by simp only [List.cons_append, sumNat, i.2]; omega⟩
theorem ap (i b : Nat) (l : List QfqAgg) (h : allAggsValid l) (p : 1 ≤ b) (m : i ∈ aggIds l) : allAggsValid (appendPktAgg i b l) ∧ aggIds (appendPktAgg i b l) = aggIds l ∧ sumAggPkts (appendPktAgg i b l) = sumAggPkts l + 1 ∧ sumAggBytes (appendPktAgg i b l) = sumAggBytes l + b := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    rw [vi] at h; simp only [appendPktAgg]; split
    · have q := qa a.q b h.1.2.2.1 p
      refine ⟨(vi _ _).2 ⟨⟨h.1.1, by simp, q.1, ?_⟩, h.2⟩, rfl, ?_, ?_⟩
      · show a.finishTag = a.startTag + headNat (a.q ++ [b]) * a.invWeight; rw [h.1.2.2.2]
        cases c : a.q with
        | nil => exact absurd c h.1.2.1
        | cons x y => rfl
      · simp only [sumAggPkts, List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [sumAggBytes, q.2]; omega
    · rename_i z; simp only [beq_iff_eq] at z
      have j := ih h.2 ((List.mem_cons.1 m).resolve_left (fun e => z e.symm))
      exact ⟨(vi _ _).2 ⟨h.1, j.1⟩, congrArg (a.aid :: ·) j.2.1, by simp only [sumAggPkts, j.2.2.1]; omega, by simp only [sumAggBytes, j.2.2.2]; omega⟩
theorem an (l : List QfqAgg) (n : QfqAgg) : aggIds (l ++ [n]) = aggIds l ++ [n.aid] ∧ sumAggPkts (l ++ [n]) = sumAggPkts l + n.q.length ∧ sumAggBytes (l ++ [n]) = sumAggBytes l + sumNat n.q ∧ (allAggsValid l → V n → allAggsValid (l ++ [n])) := by
  induction l with
  | nil => exact ⟨rfl, by simp [sumAggPkts], by simp [sumAggBytes], fun _ v => (vi _ _).2 ⟨v, trivial⟩⟩
  | cons a t ih => obtain ⟨a1, a2, a3, a4⟩ := ih
                   exact ⟨congrArg (a.aid :: ·) a1, by simp only [List.cons_append, sumAggPkts, a2]; omega, by simp only [List.cons_append, sumAggBytes, a3]; omega, fun h v => (vi _ _).2 ⟨((vi _ _).1 h).1, a4 ((vi _ _).1 h).2 v⟩⟩
theorem nd (l : List Nat) (x : Nat) (h : noDupNat l) (n : x ∉ l) : noDupNat (l ++ [x]) := by
  induction l with
  | nil => exact ⟨rfl, trivial⟩
  | cons a t ih => refine ⟨(hi _ _).2 (fun m => ?_), ih h.2 (fun m => n (List.mem_cons_of_mem _ m))⟩
                   rcases List.mem_append.1 m with m | m
                   · exact (hi _ _).1 h.1 m
                   · exact n (by rw [← List.mem_singleton.1 m]; simp)
theorem mi (a : QfqAgg) (l : List QfqAgg) (m : a ∈ l) : a.aid ∈ aggIds l := by
  induction l with
  | nil => cases m
  | cons b t ih => rcases List.mem_cons.1 m with m | m
                   · rw [m]; exact List.mem_cons_self
                   · exact List.mem_cons_of_mem _ (ih m)
theorem po (b : QfqAgg) (l : List QfqAgg) (h : allAggsValid l) (n : noDupNat (aggIds l)) (m : b ∈ l) : allAggsValid (popAggHead b.aid l) ∧ (∀ x ∈ aggIds (popAggHead b.aid l), x ∈ aggIds l) ∧ noDupNat (aggIds (popAggHead b.aid l)) ∧ sumAggPkts (popAggHead b.aid l) + 1 = sumAggPkts l ∧ sumAggBytes (popAggHead b.aid l) + headNat b.q = sumAggBytes l := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    rw [vi] at h; simp only [popAggHead]; rcases List.mem_cons.1 m with m | m
    · subst m; rw [if_pos (by simp)]; obtain ⟨v1, v2, v3, v4⟩ := h.1
      split
      · rename_i c; exact absurd c v2
      · rename_i x c; exact ⟨h.2, fun x m => List.mem_cons_of_mem _ m, n.2, by simp only [sumAggPkts, c, List.length_cons, List.length_nil]; omega, by simp only [sumAggBytes, c, sumNat, headNat]; omega⟩
      · rename_i x y r c; rw [c] at v3
        exact ⟨(vi _ _).2 ⟨⟨v1, by simp, v3.2, rfl⟩, h.2⟩, fun x m => m, n, by simp only [sumAggPkts, c, List.length_cons]; omega, by simp only [sumAggBytes, c, sumNat, headNat]; omega⟩
    · have k : ¬ (a.aid == b.aid) = true := by simp only [beq_iff_eq]; intro e; exact (hi _ _).1 n.1 (by rw [e]; exact mi b t m)
      rw [if_neg k]; obtain ⟨a1, a2, a3, a4, a5⟩ := ih h.2 n.2 m
      refine ⟨(vi _ _).2 ⟨h.1, a1⟩, fun x m => ?_, ⟨(hi _ _).2 (fun m => (hi _ _).1 n.1 (a2 _ m)), a3⟩, by simp only [sumAggPkts]; omega, by simp only [sumAggBytes]; omega⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (a2 x m)
theorem pb (v : Nat) (l : List QfqAgg) : (pickBestEligible v l = none → ∀ a ∈ l, ¬ a.startTag ≤ v) ∧ ∀ b, pickBestEligible v l = some b → b ∈ l ∧ b.startTag ≤ v ∧ ∀ a ∈ l, a.startTag ≤ v → b.finishTag ≤ a.finishTag := by
  induction l with
  | nil => exact ⟨fun _ a m => (by cases m), fun b e => (by cases e)⟩
  | cons a t ih =>
    simp only [pickBestEligible]; split
    · rename_i e; have i := ih.1 e; split
      · rename_i z; refine ⟨fun e => (by cases e), fun b e => ?_⟩; cases e
        refine ⟨by simp, z, fun x m k => ?_⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Nat.le_refl _
        · exact absurd k (i x m)
      · rename_i z; refine ⟨fun _ x m => ?_, fun b e => (by cases e)⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact z
        · exact i x m
    · rename_i c e; obtain ⟨i1, i2, i3⟩ := ih.2 c e; split
      · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; refine ⟨fun e => (by cases e), fun b e => ?_⟩; cases e
        refine ⟨by simp, z.1, fun x m k => ?_⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Nat.le_refl _
        · exact Nat.le_trans z.2 (i3 x m k)
      · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at z; refine ⟨fun e => (by cases e), fun b e => ?_⟩; cases e
        refine ⟨List.mem_cons_of_mem _ i1, i2, fun x m k => ?_⟩; rcases List.mem_cons.1 m with m | m
        · subst m; have := z k; omega
        · exact i3 x m k
theorem mn (l : List QfqAgg) (h : l ≠ []) : ∃ a ∈ l, a.startTag ≤ minStartTag l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih => cases t with
    | nil => exact ⟨a, by simp, Nat.le_refl _⟩
    | cons b r => obtain ⟨c, m, k⟩ := ih (by simp); have e : minStartTag (a :: b :: r) = min a.startTag (minStartTag (b :: r)) := rfl
                  by_cases y : a.startTag ≤ minStartTag (b :: r)
                  · exact ⟨a, by simp, by rw [e]; omega⟩
                  · exact ⟨c, List.mem_cons_of_mem _ m, by rw [e]; omega⟩
theorem hp (a : QfqAgg) (h : V a) : 1 ≤ headNat a.q := by
  obtain ⟨h1, h2, h3, h4⟩ := h; cases c : a.q with
  | nil => exact absurd c h2
  | cons x y => rw [c] at h3; exact h3.1
theorem step_ok (s : QfqState) (o : QfqOp) (h : ValidQfq s) : ValidQfq (stepQfq s o) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases o with
  | enqueue i iw b =>
    simp only [stepQfq]; split
    · exact h0
    · rename_i z; have z : 1 ≤ b := Nat.pos_of_ne_zero (by simpa using z); split
      · exact h0
      · rename_i y; split
        · rename_i x; obtain ⟨a1, a2, a3, a4⟩ := ap i b _ h2 z ((ha _ _).1 x)
          exact ⟨h1, a1, by simp only [a2]; exact h3, by simp only [a3, h4], by simp only []; omega, by simp only [a4, h6], by simp only []; omega, by simp only []; omega⟩
        · rename_i x; obtain ⟨a1, a2, a3, a4⟩ := an s.aggs { aid := i, invWeight := max 1 iw, startTag := s.vtime, finishTag := s.vtime + b * max 1 iw, q := [b] }
          refine ⟨h1, a4 h2 ⟨Nat.le_max_left _ _, by simp, ⟨z, trivial⟩, rfl⟩, ?_, ?_, by simp only []; omega, ?_, by simp only []; omega, by simp only []; omega⟩
          · simp only [a1]; exact nd _ _ h3 (fun m => x ((ha _ _).2 m))
          · simp only [a2, h4, List.length_cons, List.length_nil]
          · simp only [a3, h6, sumNat]; omega
  | dequeue =>
    simp only [stepQfq]; split
    · exact h0
    · split
      · exact h0
      · rename_i b e; have m := ((pb _ _).2 b e).1
        obtain ⟨a1, a2, a3, a4, a5⟩ := po b _ h2 h3 m
        exact ⟨h1, a1, a3, by simp only []; omega, by simp only []; omega, by simp only []; omega, by simp only []; omega, by simp only []; omega⟩
  | resetQdisc => exact ⟨h1, trivial, trivial, rfl, Nat.zero_le _, rfl, by simp only [stepQfq]; omega, by simp only [stepQfq]; omega⟩
theorem c2 (s : QfqState) (h : ValidQfq s) (n : s.aggs ≠ []) : ∃ best, pickBestEligible (max s.vtime (minStartTag s.aggs)) s.aggs = some best ∧ best ∈ s.aggs ∧ best.startTag ≤ max s.vtime (minStartTag s.aggs) ∧ (∀ a, a ∈ s.aggs → a.startTag ≤ max s.vtime (minStartTag s.aggs) → best.finishTag ≤ a.finishTag) ∧ s.vtime < (stepQfq s .dequeue).vtime := by
  obtain ⟨a, m, k⟩ := mn _ n
  cases e : pickBestEligible (max s.vtime (minStartTag s.aggs)) s.aggs with
  | none => exact absurd (Nat.le_trans k (Nat.le_max_right _ _)) ((pb _ _).1 e a m)
  | some b =>
    obtain ⟨p1, p2, p3⟩ := (pb _ _).2 b e; refine ⟨b, rfl, p1, p2, p3, ?_⟩
    have g := hp b (vm _ h.2.1 b p1)
    simp only [stepQfq]; split
    · rename_i c; exact absurd c n
    · rw [e]; show s.vtime < max s.vtime (minStartTag s.aggs) + headNat b.q; omega
--nohint hi
--nohint ha
--nohint V
--nohint vi
--nohint vm
--nohint qa
--nohint ap
--nohint an
--nohint nd
--nohint mi
--nohint po
--nohint pb
--nohint mn
--nohint hp
--nohint c2



theorem run_ok (ops : List QfqOp) : ∀ s, ValidQfq s → ValidQfq (runQfq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limIn : Nat) : ValidQfq (initQfq limIn) := by
  first | (simp [ValidQfq, initQfq, headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]; done) | grind [ValidQfq, initQfq, headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl] | (simp [ValidQfq, initQfq, headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]; omega)
theorem reach_ok (limIn : Nat) (ops : List QfqOp) : ValidQfq (runQfq (initQfq limIn) ops) := run_ok ops _ (init_ok limIn)
grind_pattern reach_ok => runQfq (initQfq limIn) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQfq, initQfq, headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]; done) | grind [ValidQfq, initQfq, headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl] | (simp [ValidQfq, initQfq, headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | rfl | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]))
  · exact c2 _ (by assumption) (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | rfl | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | rfl | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | rfl | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | rfl | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | rfl | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | rfl | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQfq]) <;> (repeat' split) <;> first | rfl | grind [headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]))
  · (with_reducible apply run_ok; first | (simp [ValidQfq, initQfq, headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]; done) | grind [ValidQfq, initQfq, headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl] | (simp [ValidQfq, initQfq, headNat, sumNat, allPos, hasId, noDupNat, aggIds, hasAgg, sumAggPkts, sumAggBytes, allAggsValid, appendPktAgg, minStartTag, pickBestEligible, popAggHead, hasId_iff, hasId_f, hasId_app, allPos_mem, allAggsValid_mem, sumNat_append, sumAggPkts_append, sumAggBytes_append, allPos_append, allAggsValid_append, appendPktAgg_len_le, appendPktAgg_len_eq, popAggHead_len_le, sumAggPkts_popAggHead_le, allPos_cat, allAggsValid_cat, noDupNat_cat, hasAgg_ex_aid, allPos_gp, hasAgg_gx, allAggsValid_gp, hasId_mt, sumNat_app_add, hasId_app_or, hasAgg_app_or, sumAggPkts_app_add, sumAggBytes_app_add, noDupNat_aggIds_ap_id, noDupNat_aggIds_appendPktAgg_id, noDupNat_aggIds_popAggHead_id, appendPktAgg_yw, appendPktAgg_noDupNat_yk, pickBestEligible_pk, pickBestEligible_be, pickBestEligible_bl]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
