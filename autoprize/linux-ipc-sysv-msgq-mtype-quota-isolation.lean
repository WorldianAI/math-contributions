/-
  AutoPrize (autoprize.org), problem linux-ipc-sysv-msgq-mtype-quota-isolation
  Accepted 2026-12-31, proof id 59757, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeById_mem (k : Nat) (l : List SysvMsg) (x : SysvMsg) (h : x ∈ removeById k l) : x ∈ l := by
  induction l <;> first | grind [removeById] | grind (splits := 20) [removeById, Option.isSome]
theorem totalBytes_append (l m : List SysvMsg) : totalBytes (l ++ m) = totalBytes l + totalBytes m := by
  induction l <;> first | grind [totalBytes] | grind (splits := 20) [totalBytes, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem removeById_gm (id : Nat) (l : List SysvMsg) (x : SysvMsg) (h : x ∈ removeById id l) : x ∈ l := by
  induction l <;> first | grind [removeById] | grind (splits := 20) [removeById, Option.isSome]
theorem removeById_gk (id : Nat) (l : List SysvMsg) (x : SysvMsg) (h : x ∈ l) (hc : ¬(x.id == id)) : x ∈ removeById id l := by
  induction l <;> first | grind [removeById] | grind (splits := 20) [removeById, Option.isSome]
theorem findFirstMatch_gs (p : SysvMsg → Bool) (l : List SysvMsg) (x : SysvMsg) (h : findFirstMatch p l = some x) : x ∈ l ∧ (p x) := by
  induction l <;> first | grind [findFirstMatch] | grind (splits := 20) [findFirstMatch, Option.isSome]
theorem findFirstMatch_gn (p : SysvMsg → Bool) (l : List SysvMsg) (h : findFirstMatch p l = none) : ∀ x ∈ l, ¬(p x) := by
  induction l <;> first | grind [findFirstMatch] | grind (splits := 20) [findFirstMatch, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem totalBytes_app_add  (l m : List SysvMsg) : totalBytes  (l ++ m) = totalBytes  l + totalBytes  m := by
  induction l <;> first | grind [totalBytes] | grind (splits := 20) [totalBytes, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_id_ap_id (a : SysvMsg) (l : List SysvMsg) (h : NoDupNat (l.map (·.id))) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeById_id_s_hh (id : Nat) (l : List SysvMsg) : ((removeById id l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [removeById]
  | cons a0 t ih =>
    simp only [removeById, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_id_removeById_id (id : Nat) (l : List SysvMsg) (h : NoDupNat (l.map (·.id))) : NoDupNat ((removeById id l).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeById_id_s_hh id l)
--w90
theorem ff (p : SysvMsg → Bool) (l : List SysvMsg) (m : SysvMsg) (h : findFirstMatch p l = some m) : m ∈ l := by
  induction l with
  | nil => simp [findFirstMatch] at h
  | cons a t ih => simp only [findFirstMatch] at h; split at h
                   · cases h; simp
                   · simp [ih h]
theorem fl (k : Nat) (l : List SysvMsg) (m : SysvMsg) : ∀ b, findLeastLeAux k b l = some m → b = some m ∨ m ∈ l := by
  induction l with
  | nil => intro b h; exact Or.inl h
  | cons a t ih =>
    intro b h; simp only [findLeastLeAux] at h; split at h
    · split at h
      · rcases ih _ h with q | q
        · cases q; exact Or.inr (by simp)
        · exact Or.inr (by simp [q])
      · split at h
        · rcases ih _ h with q | q
          · cases q; exact Or.inr (by simp)
          · exact Or.inr (by simp [q])
        · rcases ih _ h with q | q
          · exact Or.inl q
          · exact Or.inr (by simp [q])
    · rcases ih _ h with q | q
      · exact Or.inl q
      · exact Or.inr (by simp [q])
theorem sm (e : MsgSel) (l : List SysvMsg) (m : SysvMsg) (h : selectMsg e l = some m) : m ∈ l := by
  cases e with
  | any => exact List.mem_of_mem_head? h
  | exact t => exact ff _ _ _ h
  | leastLe t => rcases fl _ _ _ _ h with q | q
                 · cases q
                 · exact q
  | except t => exact ff _ _ _ h
theorem rs (k : Nat) (l : List SysvMsg) : ∀ x ∈ removeById k l, x ∈ l := by
  induction l with
  | nil => simp [removeById]
  | cons a t ih => intro x hx; simp only [removeById] at hx; split at hx <;> grind
theorem rn (k : Nat) (l : List SysvMsg) (h : NoDupNat (l.map (fun m => m.id))) : NoDupNat ((removeById k l).map (fun m => m.id)) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [removeById]; split
                   · exact h.2
                   · refine ⟨fun q => h.1 ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := List.mem_map.1 q; exact List.mem_map.2 ⟨y, rs _ _ _ h1, h2⟩
theorem rb (m : SysvMsg) (l : List SysvMsg) (h : NoDupNat (l.map (fun m => m.id))) (hm : m ∈ l) : totalBytes (removeById m.id l) + m.size = totalBytes l ∧ (removeById m.id l).length + 1 = l.length := by
  induction l with
  | nil => simp at hm
  | cons a t ih =>
    simp only [removeById]; rcases List.mem_cons.1 hm with q | q
    · rw [q]; simp [totalBytes]; omega
    · have := ih h.2 q; split
      · rename_i c; simp at c; exact absurd (List.mem_map.2 ⟨m, q, c.symm⟩) h.1
      · simp only [totalBytes, List.length_cons]; omega
theorem rq (e : MsgSel) (s : MsgQState) (m : SysvMsg) (hv : ValidMsgQ s) (h : selectMsg e s.queue = some m) : totalBytes (removeById m.id s.queue) + m.size = totalBytes s.queue ∧ (removeById m.id s.queue).length + 1 = s.queue.length ∧ NoDupNat ((removeById m.id s.queue).map (fun m => m.id)) := by
  have a := rb m _ hv.1 (sm _ _ _ h); exact ⟨a.1, a.2, rn _ _ hv.1⟩
--nohint ff
--nohint fl
--nohint rb
--stepalt have q := rq _ _ _ hv0 (by assumption); omega

theorem step_ok (s : MsgQState) (op : MsgQOp) (h : ValidMsgQ s) : ValidMsgQ (stepMsgQ s op) := by
  have hv0 := h
  simp only [ValidMsgQ] at h
  cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMsgQ]); (repeat' apply And.intro) <;> first | omega | (have q := rq _ _ _ hv0 (by assumption); omega) | grind [ValidMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq] | grind (splits := 20) [ValidMsgQ, Option.isSome, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq, cases MsgSel] | (simp_all; done) | ((cases hq0 : s.lastRecv) <;> simp_all [Option.isSome] <;> grind [ValidMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq, cases MsgSel]) | ((cases hq0 : s.lastRecv) <;> grind [ValidMsgQ, Option.isSome, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq, cases MsgSel]) | (simp_all [Option.isSome]; grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]) | grind (splits := 25) (ematch := 10) [ValidMsgQ, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq, cases MsgSel]))
theorem run_ok (ops : List MsgQOp) : ∀ s, ValidMsgQ s → ValidMsgQ (runMsgQ s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (qbytes : Nat) : ValidMsgQ (initMsgQ qbytes) := by
  first | (simp [ValidMsgQ, initMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]; done) | grind [ValidMsgQ, initMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq] | (simp [ValidMsgQ, initMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]; omega)
theorem reach_ok (qbytes : Nat) (ops : List MsgQOp) : ValidMsgQ (runMsgQ (initMsgQ qbytes) ops) := run_ok ops _ (init_ok qbytes)
grind_pattern reach_ok => runMsgQ (initMsgQ qbytes) ops

theorem lt1 (k : Nat) (l : List SysvMsg) (m : SysvMsg) : ∀ b, (∀ x, b = some x → x.mtype ≤ k) → findLeastLeAux k b l = some m → m.mtype ≤ k ∧ (∀ x, b = some x → m.mtype ≤ x.mtype) ∧ ∀ x ∈ l, x.mtype ≤ k → m.mtype ≤ x.mtype := by
  induction l with
  | nil => intro b hb h; simp only [findLeastLeAux] at h; exact ⟨hb m h, fun x hx => by rw [h] at hx; cases hx; exact Nat.le_refl _, by simp⟩
  | cons a t ih =>
    intro b hb h; simp only [findLeastLeAux] at h; split at h
    · rename_i c; simp at c; split at h
      · have q := ih _ (fun x hx => by cases hx; exact c) h
        refine ⟨q.1, by simp, fun x hx hk => ?_⟩; rcases List.mem_cons.1 hx with e | e
        · rw [e]; exact q.2.1 a rfl
        · exact q.2.2 x e hk
      · rename_i b0; split at h <;> rename_i d <;> simp at d
        · have q := ih _ (fun x hx => by cases hx; exact c) h; have q1 := q.2.1 a rfl
          refine ⟨q.1, fun x hx => by cases hx; omega, fun x hx hk => ?_⟩; rcases List.mem_cons.1 hx with e | e
          · rw [e]; exact q1
          · exact q.2.2 x e hk
        · have q := ih _ hb h; have q1 := q.2.1 b0 rfl
          refine ⟨q.1, q.2.1, fun x hx hk => ?_⟩; rcases List.mem_cons.1 hx with e | e
          · rw [e]; omega
          · exact q.2.2 x e hk
    · rename_i c; simp at c; have q := ih _ hb h; refine ⟨q.1, q.2.1, fun x hx hk => ?_⟩; rcases List.mem_cons.1 hx with e | e
      · rw [e] at hk; omega
      · exact q.2.2 x e hk
--nohint lt1

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsgQ, initMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]; done) | grind [ValidMsgQ, initMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq] | (simp [ValidMsgQ, initMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]; omega))
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]
  · (simp_all [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgQWitnessTrace, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]; done)
  · (simp_all [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgQWitnessTrace, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]; done)
  · (simp_all [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgQWitnessTrace, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]; done)
  · (simp_all [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgQWitnessTrace, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]; done)
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]
  · rename_i l k m h
    exact (lt1 k l m none (by simp) h).1
  · rename_i l k m h x hx hk
    exact (lt1 k l m none (by simp) h).2.2 x hx hk
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalBytes, removeById, findFirstMatch, findLeastLeAux, selectMsg, removeById_mem, totalBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeById_gm, removeById_gk, findFirstMatch_gs, findFirstMatch_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalBytes_app_add, NoDupNat_id_ap_id, NoDupNat_id_removeById_id, sm, rs, rn, rq]))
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
  · decide +kernel
