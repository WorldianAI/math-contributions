/-
  AutoPrize (autoprize.org), problem linux-ipc-sysv-msg-msgtyp-selection-qbytes-quota
  Accepted 2026-12-31, proof id 60098, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem totalBytes_append (l m : List Msg) : totalBytes (l ++ m) = totalBytes l + totalBytes m := by
  induction l <;> first | grind [totalBytes] | grind (splits := 20) [totalBytes, Option.isSome]
theorem StrictlySorted_so (a : Nat) (l : List Nat) : StrictlySorted (a :: l) ↔ (∀ x ∈ l, a < x) ∧ StrictlySorted l := by
  induction l generalizing a <;> first | grind [StrictlySorted] | grind (splits := 20) [StrictlySorted, Option.isSome]
theorem StrictlySorted_st (a : Nat) (l : List Nat) (h : StrictlySorted (a :: l)) : StrictlySorted l := by
  induction l <;> first | grind [StrictlySorted] | grind (splits := 20) [StrictlySorted, Option.isSome]
theorem StrictlySorted_sa (b : Nat) (l : List Nat) (h : StrictlySorted l) (h2 : ∀ x ∈ l, x < b) : StrictlySorted (l ++ [b]) := by
  induction l <;> first | grind [StrictlySorted, StrictlySorted_so] | grind (splits := 20) [StrictlySorted, StrictlySorted_so, Option.isSome]
theorem totalBytes_app_add  (l m : List Msg) : totalBytes  (l ++ m) = totalBytes  l + totalBytes  m := by
  induction l <;> first | grind [totalBytes] | grind (splits := 20) [totalBytes, Option.isSome]
theorem removeBySeq_pm (k : Nat) (l : List Msg) (x : Msg) (h : x ∈ (removeBySeq k l).1) : x ∈ l := by
  induction l <;> first | grind [removeBySeq] | grind (splits := 20) [removeBySeq, Option.isSome]
theorem removeBySeq_pl (k : Nat) (l : List Msg) (h : (removeBySeq k l).2 = true) : (removeBySeq k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeBySeq] | grind (splits := 20) [removeBySeq, Option.isSome]
theorem removeBySeq_pf (k : Nat) (l : List Msg) (h : (removeBySeq k l).2 = false) : (removeBySeq k l).1 = l := by
  induction l <;> first | grind [removeBySeq] | grind (splits := 20) [removeBySeq, Option.isSome]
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
theorem removeBySeq_xs_hh (seq0 : Nat) (l : List Msg) (h : (removeBySeq seq0 l).2 = true) : ∃ x a b, l = a ++ x :: b ∧ (removeBySeq seq0 l).1 = a ++ b ∧ (x.seq == seq0) := by
  induction l with
  | nil => simp [removeBySeq] at h
  | cons a0 t ih =>
    simp only [removeBySeq] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem removeBySeq_xl (seq0 : Nat) (l : List Msg) (h : (removeBySeq seq0 l).2 = true) : (removeBySeq seq0 l).1.length + 1 = l.length := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeBySeq_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeBySeq_xu (seq0 : Nat) (l : List Msg) (h : (removeBySeq seq0 l).2 = true) (y : Msg) (hy : y ∈ (removeBySeq seq0 l).1) : y ∈ l := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeBySeq_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeBySeq_xv (seq0 : Nat) (l : List Msg) (h : (removeBySeq seq0 l).2 = true) (y : Msg) (hy : y ∈ l) (hc : ¬ (y.seq == seq0)) : y ∈ (removeBySeq seq0 l).1 := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeBySeq_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem totalBytes_xa_hh  (l m : List Msg) : totalBytes  (l ++ m) = totalBytes  l + totalBytes  m := by
  induction l with
  | nil => simp [totalBytes]
  | cons a0 t ih => simp only [List.cons_append, totalBytes, ih]; omega
theorem removeBySeq_seq_xn_hh (seq0 : Nat) (l : List Msg) (h : (removeBySeq seq0 l).2 = true) (hn : (l.map (·.seq)).Nodup) : ((removeBySeq seq0 l).1.map (·.seq)).Nodup := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := removeBySeq_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem removeBySeq_xz (seq0 : Nat) (l : List Msg) (h : (removeBySeq seq0 l).2 = false) : (removeBySeq seq0 l).1 = l := by
  induction l with
  | nil => simp [removeBySeq]
  | cons a0 t ih => simp only [removeBySeq] at h ⊢; split <;> simp_all
theorem findMsgLe_pk (k0 : Nat)  (l : List Msg) : ∀ (best0 : Option Msg) (e : Msg) (h : findMsgLe k0 best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [findMsgLe] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [findMsgLe] | (cases o <;> simp only [findMsgLe] at h <;> grind)
theorem totalBytes_ml_hh  (l : List Msg) (e : Msg) (h : e ∈ l) : totalBytes  [e] ≤ totalBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalBytes]; omega
                    · have := ih g; simp only [totalBytes] at *; omega
grind_pattern totalBytes_ml_hh => totalBytes  l, e ∈ l
theorem StrictlySorted_pw_hh (l : List Nat) : StrictlySorted l ↔ l.Pairwise (fun uu vv => uu < vv) := by
  induction l with
  | nil => simp [StrictlySorted]
  | cons a t ih => first | (simp only [StrictlySorted, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [StrictlySorted]
    | cons c u =>
      simp only [StrictlySorted] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem StrictlySorted_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : StrictlySorted l) : StrictlySorted m := by
  rw [StrictlySorted_pw_hh] at *; exact h2.sublist h
theorem StrictlySorted_tail_sq (l : List Nat) (h : StrictlySorted l) : StrictlySorted l.tail := StrictlySorted_sl_hh _ _ (List.tail_sublist _) h
theorem StrictlySorted_dropLast_sq (l : List Nat) (h : StrictlySorted l) : StrictlySorted l.dropLast := StrictlySorted_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem ss (l : List Nat) : StrictlySorted l ↔ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp [StrictlySorted]
  | cons a t ih => cases t with
    | nil => simp [StrictlySorted]
    | cons b u => simp only [StrictlySorted, ih]; rw [List.pairwise_cons (a := a)]; constructor
                  · rintro ⟨h1, h2⟩; refine ⟨fun x hx => ?_, h2⟩; rcases List.mem_cons.1 hx with g | g
                    · omega
                    · have := (List.pairwise_cons.1 h2).1 x g; omega
                  · rintro ⟨h1, h2⟩; exact ⟨h1 b (by simp), h2⟩
theorem fl (k : Nat) (l : List Msg) : ∀ o c, findMsgLe k o l = some c → l.Pairwise (fun a b => a.seq < b.seq) → (∀ b, o = some b → b.mtype ≤ k ∧ ∀ x ∈ l, b.seq ≤ x.seq) → (o = some c ∨ c ∈ l) ∧ c.mtype ≤ k ∧ (∀ b, o = some b → c.mtype < b.mtype ∨ c = b) ∧ ∀ m ∈ l, m.mtype ≤ k → c.mtype < m.mtype ∨ (c.mtype = m.mtype ∧ c.seq ≤ m.seq) := by
  induction l with
  | nil => intro o c h _ hb; simp only [findMsgLe] at h; subst h; exact ⟨Or.inl rfl, (hb _ rfl).1, fun b e => by cases e; exact Or.inr rfl, by simp⟩
  | cons a t ih =>
    intro o c h hp hb; rw [List.pairwise_cons] at hp; simp only [findMsgLe] at h; split at h
    · rename_i u; simp at u
      have key : ∀ b1 : Msg, findMsgLe k (some b1) t = some c → b1 = a → (∀ b, o = some b → a.mtype < b.mtype) → (o = some c ∨ c ∈ a :: t) ∧ c.mtype ≤ k ∧ (∀ b, o = some b → c.mtype < b.mtype ∨ c = b) ∧ ∀ m ∈ a :: t, m.mtype ≤ k → c.mtype < m.mtype ∨ (c.mtype = m.mtype ∧ c.seq ≤ m.seq) := by
        intro b1 hh e hlt; subst e
        have i := ih _ _ hh hp.2 (fun b e => by cases e; exact ⟨u, fun x hx => Nat.le_of_lt (hp.1 x hx)⟩); have j := i.2.2.1 _ rfl
        refine ⟨Or.inr ?_, i.2.1, fun b e => Or.inl ?_, fun m hm hl => ?_⟩
        · rcases i.1 with g | g
          · cases g; simp
          · simp [g]
        · have := hlt b e; rcases j with j | j
          · omega
          · rw [j]; exact this
        · rcases List.mem_cons.1 hm with g | g
          · subst g; rcases j with j | j
            · exact Or.inl j
            · rw [j]; exact Or.inr ⟨rfl, Nat.le_refl _⟩
          · exact i.2.2.2 m g hl
      cases o with
      | none => exact key a h rfl (by simp)
      | some b0 =>
        by_cases v : a.mtype < b0.mtype
        · simp only [v, decide_true, if_true] at h; exact key a h rfl (fun b e => by cases e; exact v)
        · simp only [v, decide_false, Bool.false_eq_true, if_false] at h; have w := hb _ rfl
          have i := ih _ _ h hp.2 (fun b e => by cases e; exact ⟨w.1, fun x hx => w.2 x (by simp [hx])⟩); have j := i.2.2.1 _ rfl
          refine ⟨?_, i.2.1, i.2.2.1, fun m hm hl => ?_⟩
          · rcases i.1 with g | g
            · exact Or.inl g
            · simp [g]
          · rcases List.mem_cons.1 hm with g | g
            · subst g; have z := w.2 m (by simp); rcases j with j | j
              · left; omega
              · rw [j]; omega
            · exact i.2.2.2 m g hl
    · rename_i u; simp at u; have i := ih _ _ h hp.2 (fun b e => ⟨(hb b e).1, fun x hx => (hb b e).2 x (by simp [hx])⟩)
      refine ⟨?_, i.2.1, i.2.2.1, fun m hm hl => ?_⟩
      · rcases i.1 with g | g
        · exact Or.inl g
        · simp [g]
      · rcases List.mem_cons.1 hm with g | g
        · subst g; omega
        · exact i.2.2.2 m g hl
theorem fm (md : RecvMode) (l : List Msg) (b : Msg) (hs : StrictlySorted (l.map (fun m => m.seq))) (h : findMsg md l = some b) : b ∈ l := by
  cases md with
  | any => exact List.mem_of_head? h
  | exact t => exact List.mem_of_find?_eq_some h
  | except t => exact List.mem_of_find?_eq_some h
  | leqMin k => rcases (fl _ _ _ _ h (List.pairwise_map.1 ((ss _).1 hs)) (by simp)).1 with g | g
                · cases g
                · exact g
theorem rs (b : Msg) (l : List Msg) (hp : l.Pairwise (fun a b => a.seq < b.seq)) (h : b ∈ l) : (removeBySeq b.seq l).1.Sublist l ∧ (removeBySeq b.seq l).1.length + 1 = l.length ∧ totalBytes (removeBySeq b.seq l).1 + b.size = totalBytes l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.pairwise_cons] at hp; simp only [removeBySeq]; by_cases c : a.seq = b.seq
    · have : b = a := by
        rcases List.mem_cons.1 h with g | g
        · exact g
        · have := hp.1 b g; omega
      subst this; simp [totalBytes]; omega
    · have i := ih hp.2 (by rcases List.mem_cons.1 h with g | g; subst g; exact absurd rfl c; exact g)
      rw [if_neg (by simpa using c)]; exact ⟨i.1.cons_cons _, by simp only [List.length_cons]; omega, by simp only [totalBytes]; omega⟩
theorem al (md : RecvMode) (l : List Msg) (b : Msg) (hs : StrictlySorted (l.map (fun m => m.seq))) (h : findMsg md l = some b) : StrictlySorted ((removeBySeq b.seq l).1.map (fun m => m.seq)) ∧ (removeBySeq b.seq l).1.length + 1 = l.length ∧ totalBytes (removeBySeq b.seq l).1 + b.size = totalBytes l := by
  have r := rs b l (List.pairwise_map.1 ((ss _).1 hs)) (fm _ _ _ hs h); refine ⟨?_, r.2⟩; rw [ss] at *; exact hs.sublist (r.1.map _)
--nohint ss
--nohint fl
--nohint fm
--nohint rs
--nohint al
--stepalt (have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega)


set_option maxHeartbeats 0 in
theorem step_ok (s : MsgQState) (op : MsgOp) (h : ValidMsgQ s) : ValidMsgQ (stepMsgQ s op) := by
  simp only [ValidMsgQ] at h
  cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMsgQ]); (repeat' apply And.intro)))
  · grind [StrictlySorted, totalBytes, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
  · omega
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
  · grind [totalBytes, totalBytes_append, totalBytes_app_add]
  · ((have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega))
  · grind [removeBySeq, findMsgLe, findMsg, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk]
  · ((have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega))
  · ((have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega))
  · ((have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega))
  · ((have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega))
  · ((have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega))
  · grind [removeBySeq, findMsgLe, findMsg, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk]
  · ((have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega))
  · ((have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega))
  · ((have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega))
  · ((have q := al _ _ _ h.1 (by assumption); have a1 := h.2.2.1; have a2 := h.2.2.2.2.1; have a3 := h.2.2.2.2.2; first | exact q.1 | omega))
theorem run_ok (ops : List MsgOp) : ∀ s, ValidMsgQ s → ValidMsgQ (runMsgQ s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (qbytes : Nat) : ValidMsgQ (initMsgQ qbytes) := by
  first | (simp [ValidMsgQ, initMsgQ, StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]; done) | grind [ValidMsgQ, initMsgQ, StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq] | (simp [ValidMsgQ, initMsgQ, StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]; omega)
theorem reach_ok (qbytes : Nat) (ops : List MsgOp) : ValidMsgQ (runMsgQ (initMsgQ qbytes) ops) := run_ok ops _ (init_ok qbytes)
grind_pattern reach_ok => runMsgQ (initMsgQ qbytes) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsgQ, initMsgQ, StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]; done) | grind [ValidMsgQ, initMsgQ, StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq] | (simp [ValidMsgQ, initMsgQ, StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]; omega))
  · grind [ValidMsgQ, stepMsgQ, StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]
  · exact (fl _ _ _ _ (by assumption) (List.pairwise_map.1 ((ss _).1 (by assumption))) (by simp)).2.1
  · exact (fl _ _ _ _ (by assumption) (List.pairwise_map.1 ((ss _).1 (by assumption))) (by simp)).2.2.2 _ (by assumption) (by assumption)
  · grind [ValidMsgQ, stepMsgQ, StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]
  · grind [ValidMsgQ, stepMsgQ, StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]
  · (simp_all [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgQWitnessTrace, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]; done)
  · (simp_all [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, initMsgQ, stepMsgQ, runMsgQ, ValidMsgQ, msgQWitnessTrace, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [StrictlySorted, totalBytes, removeBySeq, findMsgLe, findMsg, totalBytes_append, StrictlySorted_so, StrictlySorted_st, StrictlySorted_sa, totalBytes_app_add, removeBySeq_pm, removeBySeq_pl, removeBySeq_pf, removeBySeq_xl, removeBySeq_xu, removeBySeq_xv, removeBySeq_xz, findMsgLe_pk, StrictlySorted_tail_sq, StrictlySorted_dropLast_sq]))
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
