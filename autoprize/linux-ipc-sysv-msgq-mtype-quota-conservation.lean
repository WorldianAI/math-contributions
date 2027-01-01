/-
  AutoPrize (autoprize.org), problem linux-ipc-sysv-msgq-mtype-quota-conservation
  Accepted 2026-12-31, proof id 60076, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findExact_mem (k : Nat) (l : List SysvMsg) (e : SysvMsg) (h : findExact k l = some e) : e ∈ l ∧ e.mtype = k := by
  induction l <;> first | grind [findExact] | grind (splits := 20) [findExact, Option.isSome]
theorem findExact_none (k : Nat) (l : List SysvMsg) (h : findExact k l = none) : ∀ e ∈ l, e.mtype ≠ k := by
  induction l <;> first | grind [findExact] | grind (splits := 20) [findExact, Option.isSome]
theorem findExact_isNone (k : Nat) (l : List SysvMsg) (h : (findExact k l).isSome = false) : findExact k l = none := by
  induction l <;> first | grind [findExact, Option.isSome] | grind (splits := 20) [findExact, Option.isSome, Option.isSome]
theorem sumBytes_findExact_le (k : Nat) (l : List SysvMsg) (e : SysvMsg) (h : findExact k l = some e) : (e.size) ≤ sumBytes l := by
  induction l <;> first | grind [findExact, sumBytes] | grind (splits := 20) [findExact, sumBytes, Option.isSome]
theorem sumBytes_append (l m : List SysvMsg) : sumBytes (l ++ m) = sumBytes l + sumBytes m := by
  induction l <;> first | grind [sumBytes] | grind (splits := 20) [sumBytes, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findExact_gs (t : Nat) (l : List SysvMsg) (x : SysvMsg) (h : findExact t l = some x) : x ∈ l ∧ (x.mtype == t) := by
  induction l <;> first | grind [findExact] | grind (splits := 20) [findExact, Option.isSome]
theorem findExact_gn (t : Nat) (l : List SysvMsg) (h : findExact t l = none) : ∀ x ∈ l, ¬(x.mtype == t) := by
  induction l <;> first | grind [findExact] | grind (splits := 20) [findExact, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumBytes_app_add  (l m : List SysvMsg) : sumBytes  (l ++ m) = sumBytes  l + sumBytes  m := by
  induction l <;> first | grind [sumBytes] | grind (splits := 20) [sumBytes, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_id_ap_id (a : SysvMsg) (l : List SysvMsg) (h : NoDupNat (l.map (·.id))) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem sumBytes_findExact_fle  (k0 : Nat) (l0 : List SysvMsg) (e0 : SysvMsg) (h : findExact k0 l0 = some e0) : e0.size ≤ sumBytes l0 := by
  induction l0 with
  | nil => simp [findExact] at h
  | cons a0 t0 ih =>
    simp only [findExact] at h; split at h
    · cases h; simp only [sumBytes]; omega
    · have := ih h; simp only [sumBytes]; omega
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
theorem NoDupNat_SysvMsg_id_uq_hh (l : List SysvMsg) (hn : NoDupNat (l.map (·.id))) (x y : SysvMsg) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SysvMsg_id_ax_hh (l : List SysvMsg) (a : SysvMsg) (hn : NoDupNat (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeMsgById_xs_hh (id0 : Nat) (l : List SysvMsg) (x : SysvMsg) (h : (removeMsgById id0 l).2 = some x) : ∃ a b, l = a ++ x :: b ∧ (removeMsgById id0 l).1 = a ++ b ∧ (x.id == id0) := by
  induction l with
  | nil => simp [removeMsgById] at h
  | cons a0 t ih =>
    simp only [removeMsgById] at h ⊢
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
theorem removeMsgById_xl (id0 : Nat) (l : List SysvMsg) (x : SysvMsg) (h : (removeMsgById id0 l).2 = some x) : (removeMsgById id0 l).1.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeMsgById_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeMsgById_xm (id0 : Nat) (l : List SysvMsg) (x : SysvMsg) (h : (removeMsgById id0 l).2 = some x) : x ∈ l ∧ (x.id == id0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeMsgById_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeMsgById_xu (id0 : Nat) (l : List SysvMsg) (x : SysvMsg) (h : (removeMsgById id0 l).2 = some x) (y : SysvMsg) (hy : y ∈ (removeMsgById id0 l).1) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeMsgById_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeMsgById_xv (id0 : Nat) (l : List SysvMsg) (x : SysvMsg) (h : (removeMsgById id0 l).2 = some x) (y : SysvMsg) (hy : y ∈ l) (hc : ¬ (y.id == id0)) : y ∈ (removeMsgById id0 l).1 := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeMsgById_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem sumBytes_xa_hh  (l m : List SysvMsg) : sumBytes  (l ++ m) = sumBytes  l + sumBytes  m := by
  induction l with
  | nil => simp [sumBytes]
  | cons a0 t ih => simp only [List.cons_append, sumBytes, ih]; omega
theorem sumBytes_removeMsgById_xt_hh  (id0 : Nat) (l : List SysvMsg) (x : SysvMsg) (h : (removeMsgById id0 l).2 = some x) : sumBytes  (removeMsgById id0 l).1 + sumBytes  [x] = sumBytes  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeMsgById_xs_hh (h := h)
  rw [h2, h1, sumBytes_xa_hh, sumBytes_xa_hh, show x :: b = [x] ++ b from rfl, sumBytes_xa_hh]; omega
grind_pattern sumBytes_removeMsgById_xt_hh => sumBytes  (removeMsgById id0 l).1, some x
theorem removeMsgById_id_xn_hh (id0 : Nat) (l : List SysvMsg) (x : SysvMsg) (h : (removeMsgById id0 l).2 = some x) (hn : (l.map (·.id)).Nodup) : ((removeMsgById id0 l).1.map (·.id)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeMsgById_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeMsgById_id_xp (id0 : Nat) (l : List SysvMsg) (x : SysvMsg) (h : (removeMsgById id0 l).2 = some x) (hn : NoDupNat (l.map (·.id))) : NoDupNat ((removeMsgById id0 l).1.map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeMsgById_id_xn_hh (h := h) (hn := hn)
theorem findExact_pk_hh (t0 : Nat) (l : List SysvMsg) (e : SysvMsg) (h : findExact t0 l = some e) : e ∈ l ∧ (e.mtype == t0) := by
  induction l generalizing e with
  | nil => simp [findExact] at h
  | cons a0 t ih => first | grind [findExact] | (simp only [findExact] at h; (repeat' split at h) <;> grind)
grind_pattern findExact_pk_hh => findExact t0 l, some e
theorem findExact_pk (t0 : Nat) (l : List SysvMsg) (e : SysvMsg) (h : findExact t0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findExact] at h
  | cons a0 t ih => first | grind [findExact] | (simp only [findExact] at h; (repeat' split at h) <;> grind)
theorem findLowestAux_pk (bound0 : Nat)  (l : List SysvMsg) : ∀ (best0 : Option SysvMsg) (e : SysvMsg) (h : findLowestAux bound0 best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [findLowestAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [findLowestAux] | (cases o <;> simp only [findLowestAux] at h <;> grind)
theorem findLowestUpTo_pk (bound0 : Nat) (ms0 : List SysvMsg) (e : SysvMsg) (h : findLowestUpTo bound0 ms0 = some e) : e ∈ ms0 := by
  grind [findLowestUpTo, findExact_pk, findLowestAux_pk, List.mem_filter]
theorem sumBytes_ml_hh  (l : List SysvMsg) (e : SysvMsg) (h : e ∈ l) : sumBytes  [e] ≤ sumBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBytes]; omega
                    · have := ih g; simp only [sumBytes] at *; omega
grind_pattern sumBytes_ml_hh => sumBytes  l, e ∈ l
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
theorem rb (b : SysvMsg) (l : List SysvMsg) (hn : (l.map (fun m => m.id)).Nodup) (h : b ∈ l) : ∃ a c, l = a ++ b :: c ∧ (removeMsgById b.id l).1 = a ++ c := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases c : x.id = b.id
    · have : b = x := by
        rcases List.mem_cons.1 h with g | g
        · exact g
        · exact absurd (List.mem_map.2 ⟨b, g, c.symm⟩) hn.1
      subst this; exact ⟨[], t, rfl, by simp [removeMsgById]⟩
    · obtain ⟨a, d, h1, h2⟩ := ih hn.2 (by rcases List.mem_cons.1 h with g | g; subst g; exact absurd rfl c; exact g)
      refine ⟨x :: a, d, by rw [h1]; rfl, ?_⟩; simp only [removeMsgById]; rw [if_neg (by simpa using c)]; simp only [h2]; rfl
theorem fl (bd : Nat) (l : List SysvMsg) : ∀ o c, findLowestAux bd o l = some c → (∀ b, o = some b → b.mtype ≤ bd) → (o = some c ∨ c ∈ l) ∧ c.mtype ≤ bd ∧ (∀ b, o = some b → c.mtype ≤ b.mtype) ∧ ∀ m ∈ l, m.mtype ≤ bd → c.mtype ≤ m.mtype := by
  induction l with
  | nil => intro o c h hb; simp only [findLowestAux] at h; subst h; exact ⟨Or.inl rfl, hb _ rfl, fun b e => by cases e; exact Nat.le_refl _, by simp⟩
  | cons a t ih =>
    intro o c h hb; simp only [findLowestAux] at h; split at h
    · rename_i u; simp at u; split at h
      · have i := ih _ _ h (by intro b e; cases e; exact u); have := i.2.2.1 _ rfl
        refine ⟨?_, i.2.1, by simp, fun m hm hl => ?_⟩
        · rcases i.1 with g | g
          · cases g; simp
          · simp [g]
        · rcases List.mem_cons.1 hm with g | g
          · subst g; exact this
          · exact i.2.2.2 m g hl
      · rename_i b0; split at h
        · rename_i v; simp at v; have i := ih _ _ h (by intro b e; cases e; exact u); have := i.2.2.1 _ rfl
          refine ⟨?_, i.2.1, fun b e => by cases e; omega, fun m hm hl => ?_⟩
          · rcases i.1 with g | g
            · cases g; simp
            · simp [g]
          · rcases List.mem_cons.1 hm with g | g
            · subst g; exact this
            · exact i.2.2.2 m g hl
        · rename_i v; simp at v; have i := ih _ _ h hb; have := i.2.2.1 _ rfl
          refine ⟨?_, i.2.1, i.2.2.1, fun m hm hl => ?_⟩
          · rcases i.1 with g | g
            · exact Or.inl g
            · simp [g]
          · rcases List.mem_cons.1 hm with g | g
            · subst g; omega
            · exact i.2.2.2 m g hl
    · rename_i u; simp at u; have i := ih _ _ h hb
      refine ⟨?_, i.2.1, i.2.2.1, fun m hm hl => ?_⟩
      · rcases i.1 with g | g
        · exact Or.inl g
        · simp [g]
      · rcases List.mem_cons.1 hm with g | g
        · subst g; omega
        · exact i.2.2.2 m g hl
theorem fe (t : Nat) (l : List SysvMsg) (b : SysvMsg) (h : findExact t l = some b) : b ∈ l := by
  induction l with
  | nil => simp [findExact] at h
  | cons a u ih => simp only [findExact] at h; split at h
                   · cases h; simp
                   · simp [ih h]
theorem sm (m : RcvMode) (l : List SysvMsg) (b : SysvMsg) (h : selectMsg m l = some b) : b ∈ l := by
  cases m with
  | anyFirst => exact List.mem_of_head? h
  | exactType t => exact fe _ _ _ h
  | lowestUpTo n => rcases (fl _ _ _ _ h (by simp)).1 with g | g
                    · cases g
                    · exact g
theorem sa (a b : List SysvMsg) : sumBytes (a ++ b) = sumBytes a + sumBytes b := by
  induction a with
  | nil => simp [sumBytes]
  | cons x t ih => simp only [List.cons_append, sumBytes, ih]; omega
theorem al (m : RcvMode) (l : List SysvMsg) (b : SysvMsg) (hn : NoDupNat (l.map (fun m => m.id))) (h : selectMsg m l = some b) : sumBytes (removeMsgById b.id l).1 + b.size = sumBytes l ∧ (∀ x ∈ (removeMsgById b.id l).1, x ∈ l) ∧ NoDupNat ((removeMsgById b.id l).1.map (fun m => m.id)) ∧ (removeMsgById b.id l).1.length + 1 = l.length := by
  rw [nn] at hn; obtain ⟨a, c, h1, h2⟩ := rb b l hn (sm _ _ _ h); rw [h2, nn]; subst h1
  refine ⟨by simp only [sa, sumBytes]; omega, fun x hx => ?_, hn.sublist (List.Sublist.map _ ((List.Sublist.refl a).append (List.sublist_cons_self _ _))), by simp; omega⟩
  rcases List.mem_append.1 hx with g | g <;> simp [g]
--nohint nn
--nohint rb
--nohint fl
--nohint fe
--nohint sm
--nohint sa
--nohint al

set_option maxHeartbeats 0 in
theorem step_ok (s : MsgQState) (op : MsgQOp) (h : ValidMsgQ s) : ValidMsgQ (stepMsgQ s op) := by
  simp only [ValidMsgQ] at h
  cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMsgQ]); (repeat' apply And.intro)))
  · grind [sumBytes, sumBytes_append, sumBytes_app_add]
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]
  · grind []
  · omega
  · grind []
  · have q := al _ _ _ h.2.2.2.1 (by assumption); have := h.1; omega
  · omega
  · have q := al _ _ _ h.2.2.2.1 (by assumption); exact fun x hx => h.2.2.1 x (q.2.1 x hx)
  · have q := al _ _ _ h.2.2.2.1 (by assumption); exact q.2.2.1
  · have q := al _ _ _ h.2.2.2.1 (by assumption); have := h.2.2.2.2.1; omega
  · have q := al _ _ _ h.2.2.2.1 (by assumption); have := h.1; have := h.2.2.2.2.2.1; omega
  · grind [findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, findExact_gs, findExact_gn, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]
  · grind [sumBytes, sumBytes_append, sumBytes_app_add]
  · omega
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]
  · grind []
  · omega
  · grind []
theorem run_ok (ops : List MsgQOp) : ∀ s, ValidMsgQ s → ValidMsgQ (runMsgQ s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (qbytes : Nat) : ValidMsgQ (initMsgQ qbytes) := by
  first | (simp [ValidMsgQ, initMsgQ, NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]; done) | grind [ValidMsgQ, initMsgQ, NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk] | (simp [ValidMsgQ, initMsgQ, NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]; omega)
theorem reach_ok (qbytes : Nat) (ops : List MsgQOp) : ValidMsgQ (runMsgQ (initMsgQ qbytes) ops) := run_ok ops _ (init_ok qbytes)
grind_pattern reach_ok => runMsgQ (initMsgQ qbytes) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsgQ, initMsgQ, NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]; done) | grind [ValidMsgQ, initMsgQ, NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk] | (simp [ValidMsgQ, initMsgQ, NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]; omega))
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]
  · exact (fl _ _ _ _ (by assumption) (by simp)).2.1
  · exact (fl _ _ _ _ (by assumption) (by simp)).2.2.2 _ (by assumption) (by assumption)
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]
  · grind [ValidMsgQ, stepMsgQ, NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]
  · (simp_all [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, initMsgQ, selectMsg, stepMsgQ, runMsgQ, ValidMsgQ, msgqWitnessTrace, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]; done)
  · (simp_all [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, initMsgQ, selectMsg, stepMsgQ, runMsgQ, ValidMsgQ, msgqWitnessTrace, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]; done)
  · (simp_all [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, initMsgQ, selectMsg, stepMsgQ, runMsgQ, ValidMsgQ, msgqWitnessTrace, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]; done)
  · (simp_all [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, initMsgQ, selectMsg, stepMsgQ, runMsgQ, ValidMsgQ, msgqWitnessTrace, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMsgQ]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sumBytes, findExact, findLowestAux, findLowestUpTo, removeMsgById, selectMsg, findExact_mem, findExact_none, findExact_isNone, sumBytes_findExact_le, sumBytes_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findExact_gs, findExact_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBytes_app_add, NoDupNat_id_ap_id, sumBytes_findExact_fle, removeMsgById_xl, removeMsgById_xm, removeMsgById_xu, removeMsgById_xv, NoDupNat_removeMsgById_id_xp, findExact_pk, findLowestAux_pk, findLowestUpTo_pk]))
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
  · decide +kernel
