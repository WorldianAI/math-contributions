/-
  AutoPrize (autoprize.org), problem linux-net-sunrpc-xprt-xid-slot-cwnd-credit-law
  Accepted 2026-12-31, proof id 61195, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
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
def O (v : Option RpcReq) : Nat := match v with | none => 0 | some _ => 1
theorem oc (v : Option RpcReq) (l : List (Option RpcReq)) : occupiedSlots (v :: l) = O v + occupiedSlots l := by cases v <;> simp [occupiedSlots, O]
theorem sb (l : List (Option RpcReq)) (i : Nat) (v : Option RpcReq) (h : i < l.length) : (setSlot l i v).length = l.length ∧ (setSlot l i v).getD i none = v ∧ (∀ j, j ≠ i → (setSlot l i v).getD j none = l.getD j none) ∧ occupiedSlots (setSlot l i v) + O (l.getD i none) = occupiedSlots l + O v := by
  induction l generalizing i with
  | nil => cases h
  | cons a t ih =>
    cases i with
    | zero => refine ⟨rfl, rfl, fun j n => ?_, by simp only [setSlot, oc, List.getD_cons_zero]; omega⟩
              cases j with
              | zero => exact absurd rfl n
              | succ j => rfl
    | succ i =>
      obtain ⟨a1, a2, a3, a4⟩ := ih i (Nat.lt_of_succ_lt_succ h); refine ⟨congrArg (· + 1) a1, a2, fun j n => ?_, by simp only [setSlot, oc, List.getD_cons_succ]; omega⟩
      cases j with
      | zero => rfl
      | succ j => exact a3 j (fun e => n (by rw [e]))
theorem a1 (l : List (Option RpcReq)) (i : Nat) (r : RpcReq) (h : i < l.length) (e : l.getD i none = none) : (activeXids (setSlot l i (some r))).Perm (r.xid :: activeXids l) := by
  induction l generalizing i with
  | nil => cases h
  | cons a t ih =>
    cases i with
    | zero => have e : a = none := e
              rw [e]; exact List.Perm.refl _
    | succ i => have q := ih i (Nat.lt_of_succ_lt_succ h) e; cases a with
                | none => exact q
                | some b => exact (q.cons b.xid).trans (List.Perm.swap _ _ _)
theorem a2 (l : List (Option RpcReq)) (i : Nat) : (activeXids (setSlot l i none)).Sublist (activeXids l) := by
  induction l generalizing i with
  | nil => exact List.Sublist.refl _
  | cons a t ih =>
    cases i with
    | zero => cases a with
              | none => exact List.Sublist.refl _
              | some b => exact List.sublist_cons_self _ _
    | succ i => cases a with
                | none => exact ih i
                | some b => exact (ih i).cons₂ _
theorem a3 (l : List (Option RpcReq)) (x : Nat) (m : x ∈ activeXids l) : ∃ i r, i < l.length ∧ l.getD i none = some r ∧ r.xid = x := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    have T : x ∈ activeXids t → ∃ i r, i < (a :: t).length ∧ (a :: t).getD i none = some r ∧ r.xid = x := fun m => by
      obtain ⟨i, r, p, q, w⟩ := ih m; exact ⟨i + 1, r, Nat.succ_lt_succ p, q, w⟩
    cases a with
    | none => exact T m
    | some b => rcases List.mem_cons.1 m with m | m
                · exact ⟨0, b, Nat.succ_pos _, rfl, m.symm⟩
                · exact T m
theorem ff (l : List (Option RpcReq)) (k i : Nat) (h : firstFreeSlotAux k l = some i) : ∃ j, i = k + j ∧ j < l.length ∧ l.getD j none = none := by
  induction l generalizing k with
  | nil => cases h
  | cons a t ih => cases a with
                   | none => cases h; exact ⟨0, rfl, Nat.succ_pos _, rfl⟩
                   | some b => obtain ⟨j, p, q, w⟩ := ih (k + 1) h; exact ⟨j + 1, by omega, Nat.succ_lt_succ q, w⟩
theorem fx (l : List (Option RpcReq)) (k x i : Nat) (h : findSlotByXidAux k x l = some i) : ∃ j r, i = k + j ∧ j < l.length ∧ l.getD j none = some r := by
  induction l generalizing k with
  | nil => cases h
  | cons a t ih => cases a with
                   | none => obtain ⟨j, r, p, q, w⟩ := ih (k + 1) h; exact ⟨j + 1, r, by omega, Nat.succ_lt_succ q, w⟩
                   | some b => simp only [findSlotByXidAux] at h; split at h
                               · cases h; exact ⟨0, b, rfl, Nat.succ_pos _, rfl⟩
                               · obtain ⟨j, r, p, q, w⟩ := ih (k + 1) h; exact ⟨j + 1, r, by omega, Nat.succ_lt_succ q, w⟩
theorem f1 (l : List (Option RpcReq)) (i : Nat) (h : firstFreeSlot l = some i) : i < l.length ∧ l.getD i none = none := by obtain ⟨j, p, q⟩ := ff _ _ _ h; rw [Nat.zero_add] at p; rw [p]; exact q
theorem f2 (l : List (Option RpcReq)) (x i : Nat) (h : findSlotByXid x l = some i) : i < l.length ∧ ∃ r, l.getD i none = some r := by obtain ⟨j, r, p, q, w⟩ := fx _ _ _ _ h; rw [Nat.zero_add] at p; rw [p]; exact ⟨q, r, w⟩
theorem cw (m c : Nat) (t : Bool) (h : m ≥ 1) (a : rpcCwndScale ≤ c) (b : c ≤ m * rpcCwndScale) (d : c % rpcCwndScale = 0) (w : Nat) (e : w = if t = true then Nat.min (m * rpcCwndScale) (c + rpcCwndScale) else Nat.max rpcCwndScale ((c / (2 * rpcCwndScale)) * rpcCwndScale)) : rpcCwndScale ≤ w ∧ w ≤ m * rpcCwndScale ∧ w % rpcCwndScale = 0 := by
  cases t
  · simp only [Bool.false_eq_true, if_false] at e; rcases Nat.le_total rpcCwndScale (c / (2 * rpcCwndScale) * rpcCwndScale) with k | k
    · rw [show Nat.max rpcCwndScale (c / (2 * rpcCwndScale) * rpcCwndScale) = _ from Nat.max_eq_right k] at e; simp only [rpcCwndScale] at *; omega
    · rw [show Nat.max rpcCwndScale (c / (2 * rpcCwndScale) * rpcCwndScale) = _ from Nat.max_eq_left k] at e; simp only [rpcCwndScale] at *; omega
  · simp only [if_true] at e; rcases Nat.le_total (m * rpcCwndScale) (c + rpcCwndScale) with k | k
    · rw [show Nat.min (m * rpcCwndScale) (c + rpcCwndScale) = _ from Nat.min_eq_left k] at e; simp only [rpcCwndScale] at *; omega
    · rw [show Nat.min (m * rpcCwndScale) (c + rpcCwndScale) = _ from Nat.min_eq_right k] at e; simp only [rpcCwndScale] at *; omega
theorem r1 (n : Nat) : occupiedSlots (List.replicate n none) = 0 ∧ activeXids (List.replicate n none) = [] ∧ ∀ i, (List.replicate n (none : Option RpcReq)).getD i none = none := by
  induction n with
  | zero => exact ⟨rfl, rfl, fun _ => rfl⟩
  | succ n ih => exact ⟨ih.1, ih.2.1, fun i => by cases i with
                                                  | zero => rfl
                                                  | succ i => exact ih.2.2 i⟩
theorem ini (m c : Nat) : ValidXprt (initXprt m c) := by
  have R := r1 (Nat.max 1 m); have A : 1 ≤ Nat.max 1 m := Nat.le_max_left _ _
  refine ⟨A, by simp [initXprt], ?_, ?_, ?_, ?_, ?_, ?_, fun i r _ e => ?_⟩
  · exact Nat.le_mul_of_pos_left _ (Nat.le_max_left _ _)
  · exact Nat.mul_le_mul_right _ (Nat.max_le.2 ⟨A, Nat.min_le_right _ _⟩)
  · exact Nat.mul_mod_left _ _
  · show 0 = occupiedSlots (List.replicate _ none) * _; rw [R.1, Nat.zero_mul]
  · show 0 = occupiedSlots (List.replicate _ none) + 0; rw [R.1]
  · show NoDupNat (activeXids (List.replicate _ none)); rw [R.2.1]; trivial
  · have e : (List.replicate (Nat.max 1 m) (none : Option RpcReq)).getD i none = some r := e
    rw [R.2.2] at e; cases e
theorem fc (s : XprtState) (x i : Nat) (t : Bool) (h : ValidXprt s) (e : findSlotByXid x s.slots = some i) : (setSlot s.slots i none).getD i none = none ∧ s.cong - rpcCwndScale + rpcCwndScale = s.cong ∧ s.cong - rpcCwndScale = occupiedSlots (setSlot s.slots i none) * rpcCwndScale ∧ occupiedSlots (setSlot s.slots i none) + 1 = occupiedSlots s.slots := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h; obtain ⟨p, r, q⟩ := f2 _ _ _ e; have b := sb _ i none p; have o := b.2.2.2; rw [q] at o; simp only [O] at o
  simp only [rpcCwndScale] at *; exact ⟨b.2.1, by omega, by omega, by omega⟩
theorem step_ok (s : XprtState) (o : XprtOp) (h : ValidXprt s) : ValidXprt (stepXprt s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  cases o with
  | allocSlot =>
    simp only [stepXprt]; split
    · exact h
    · split
      · exact h
      · rename_i i e; obtain ⟨p, q⟩ := f1 _ _ e; obtain ⟨b1, b2, b3, b4⟩ := sb s.slots i (some { xid := s.nextXid, slotIdx := i }) p; rw [q] at b4; simp only [O] at b4
        have fr : s.nextXid ∉ activeXids s.slots := fun m => by obtain ⟨j, r, u, v, w⟩ := a3 _ _ m; have := (h9 j r (by omega) v).2; omega
        refine ⟨h1, b1.trans h2, h3, h4, h5, ?_, ?_, ?_, fun j r u v => ?_⟩
        · (try dsimp only); rw [show occupiedSlots (setSlot s.slots i (some { xid := s.nextXid, slotIdx := i })) = occupiedSlots s.slots + 1 by omega, Nat.succ_mul, h6]
        · (try dsimp only); omega
        · exact (nd _).2 (((a1 _ _ _ p q).pairwise_iff (fun h => Ne.symm h)).2 (List.pairwise_cons.2 ⟨fun x m k => fr (by rw [show s.nextXid = x from k]; exact m), (nd _).1 h8⟩))
        · dsimp only at u v ⊢; by_cases z : j = i
          · rw [z, b2] at v; cases v; exact ⟨z.symm, Nat.lt_succ_self _⟩
          · rw [b3 j z] at v; exact ⟨(h9 j r u v).1, Nat.lt_succ_of_lt (h9 j r u v).2⟩
  | freeSlot x t =>
    simp only [stepXprt]; split
    · exact h
    · rename_i i e; obtain ⟨p, r, q⟩ := f2 _ _ _ e; obtain ⟨b1, b2, b3, b4⟩ := sb s.slots i none p; have F := fc s x i t h e; have C := cw _ _ t h1 h3 h4 h5 _ rfl
      refine ⟨h1, b1.trans h2, C.1, C.2.1, C.2.2, F.2.2.1, by have := F.2.2.2; (try dsimp only); omega, ns _ _ h8 (a2 _ _), fun j r u v => ?_⟩
      dsimp only at u v ⊢; by_cases z : j = i
      · rw [z, b2] at v; cases v
      · rw [b3 j z] at v; exact h9 j r u v
theorem c8 (s : XprtState) (i : Nat) (a : s.cong + rpcCwndScale ≤ s.cwnd) (e : firstFreeSlot s.slots = some i) : (stepXprt s .allocSlot).slots = setSlot s.slots i (some { xid := s.nextXid, slotIdx := i }) := by
  simp only [stepXprt]; rw [if_neg (Nat.not_lt.2 a)]; simp only [e]
theorem c10 (s : XprtState) (x i : Nat) (t : Bool) (e : findSlotByXid x s.slots = some i) : (stepXprt s (.freeSlot x t)).slots = setSlot s.slots i none ∧ (stepXprt s (.freeSlot x t)).cong = s.cong - rpcCwndScale := by
  constructor <;> simp only [stepXprt, e]
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint O
--nohint oc
--nohint sb
--nohint a1
--nohint a2
--nohint a3
--nohint ff
--nohint fx
--nohint f1
--nohint f2
--nohint cw
--nohint r1
--nohint ini
--nohint fc
--nohint c8
--nohint c10



theorem run_ok (ops : List XprtOp) : ∀ s, ValidXprt s → ValidXprt (runXprt s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _ _)
  · (simp_all [rpcCwndScale, NoDupNat, occupiedSlots, activeXids, firstFreeSlotAux, firstFreeSlot, setSlot, findSlotByXidAux, findSlotByXid, initXprt, stepXprt, runXprt, ValidXprt, xprtWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [rpcCwndScale, NoDupNat, occupiedSlots, activeXids, firstFreeSlotAux, firstFreeSlot, setSlot, findSlotByXidAux, findSlotByXid, initXprt, stepXprt, runXprt, ValidXprt, xprtWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [rpcCwndScale, NoDupNat, occupiedSlots, activeXids, firstFreeSlotAux, firstFreeSlot, setSlot, findSlotByXidAux, findSlotByXid, initXprt, stepXprt, runXprt, ValidXprt, xprtWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [rpcCwndScale, NoDupNat, occupiedSlots, activeXids, firstFreeSlotAux, firstFreeSlot, setSlot, findSlotByXidAux, findSlotByXid, initXprt, stepXprt, runXprt, ValidXprt, xprtWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · grind [ValidXprt, stepXprt, rpcCwndScale, NoDupNat, occupiedSlots, activeXids, firstFreeSlotAux, firstFreeSlot, setSlot, findSlotByXidAux, findSlotByXid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidXprt, stepXprt, rpcCwndScale, NoDupNat, occupiedSlots, activeXids, firstFreeSlotAux, firstFreeSlot, setSlot, findSlotByXidAux, findSlotByXid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidXprt, stepXprt, rpcCwndScale, NoDupNat, occupiedSlots, activeXids, firstFreeSlotAux, firstFreeSlot, setSlot, findSlotByXidAux, findSlotByXid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · rename_i h a e; rw [c8 _ _ a e]; exact (sb _ _ _ (f1 _ _ e).1).2.1
  · rename_i h a e j p q; rw [c8 _ _ a e]; exact (sb _ _ _ (f1 _ _ e).1).2.2.1 _ q
  · rename_i h e; rw [(c10 _ _ _ _ e).1]; exact (fc _ _ _ true h e).1
  · rename_i h e; rw [(c10 _ _ _ _ e).2]; exact (fc _ _ _ true h e).2.1
  · grind [ValidXprt, stepXprt, rpcCwndScale, NoDupNat, occupiedSlots, activeXids, firstFreeSlotAux, firstFreeSlot, setSlot, findSlotByXidAux, findSlotByXid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidXprt, stepXprt, rpcCwndScale, NoDupNat, occupiedSlots, activeXids, firstFreeSlotAux, firstFreeSlot, setSlot, findSlotByXidAux, findSlotByXid, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
