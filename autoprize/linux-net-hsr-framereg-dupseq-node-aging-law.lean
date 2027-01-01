/-
  AutoPrize (autoprize.org), problem linux-net-hsr-framereg-dupseq-node-aging-law
  Accepted 2026-12-31, proof id 61238, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findNode_mem (k : Nat) (l : List HsrNode) (e : HsrNode) (h : findNode k l = some e) : e ∈ l ∧ e.mac = k := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_none (k : Nat) (l : List HsrNode) (h : findNode k l = none) : ∀ e ∈ l, e.mac ≠ k := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_isNone (k : Nat) (l : List HsrNode) (h : (findNode k l).isSome = false) : findNode k l = none := by
  induction l <;> first | grind [findNode, Option.isSome] | grind (splits := 20) [findNode, Option.isSome, Option.isSome]
theorem updateNode_mem (k : Nat) (fn : HsrNode → HsrNode) (l : List HsrNode) (x : HsrNode) (h : x ∈ updateNode k fn l) : x ∈ l ∨ ∃ e, findNode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findNode, updateNode] | grind (splits := 20) [findNode, updateNode, Option.isSome]
theorem updateNode_same (k : Nat) (fn : HsrNode → HsrNode) (l : List HsrNode) (hf : ∀ e, (fn e).mac = e.mac) : findNode k (updateNode k fn l) = (findNode k l).map fn := by
  induction l <;> first | grind [findNode, updateNode] | grind (splits := 20) [findNode, updateNode, Option.isSome]
theorem updateNode_other (k j : Nat) (fn : HsrNode → HsrNode) (l : List HsrNode) (hf : ∀ e, (fn e).mac = e.mac) (h : j ≠ k) : findNode j (updateNode k fn l) = findNode j l := by
  induction l <;> first | grind [findNode, updateNode] | grind (splits := 20) [findNode, updateNode, Option.isSome]
theorem updateNode_length (k : Nat) (fn : HsrNode → HsrNode) (l : List HsrNode) : (updateNode k fn l).length = l.length := by
  induction l <;> first | grind [updateNode] | grind (splits := 20) [updateNode, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findNode_gs (mac : Nat) (l : List HsrNode) (x : HsrNode) (h : findNode mac l = some x) : x ∈ l ∧ (x.mac == mac) := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_gn (mac : Nat) (l : List HsrNode) (h : findNode mac l = none) : ∀ x ∈ l, ¬(x.mac == mac) := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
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
theorem NoDupNat_mac_ap_id (a : HsrNode) (l : List HsrNode) (h : NoDupNat (l.map (·.mac))) (h2 : ∀ x ∈ l, x.mac ≠ a.mac) : NoDupNat ((l ++ [a]).map (·.mac)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateNode_mac_s_hh (mac : Nat) (f : HsrNode → HsrNode) (l : List HsrNode) (hf_f : ∀ x, (f x).mac = x.mac) : ((updateNode mac f l).map (·.mac)).Sublist (l.map (·.mac)) := by
  induction l with
  | nil => simp [updateNode]
  | cons a0 t ih =>
    simp only [updateNode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_mac_updateNode_id (mac : Nat) (f : HsrNode → HsrNode) (l : List HsrNode) (hf_f : ∀ x, (f x).mac = x.mac) (h : NoDupNat (l.map (·.mac))) : NoDupNat ((updateNode mac f l).map (·.mac)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateNode_mac_s_hh mac f l hf_f)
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
theorem NoDupNat_HsrNode_mac_uq_hh (l : List HsrNode) (hn : NoDupNat (l.map (·.mac))) (x y : HsrNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.mac = y.mac) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_HsrNode_mac_ax_hh (l : List HsrNode) (a : HsrNode) (hn : NoDupNat (l.map (·.mac))) (h : ∀ y ∈ l, y.mac ≠ a.mac) : NoDupNat ((l ++ [a]).map (·.mac)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_HsrNode_lastSeq_uq_hh (l : List HsrNode) (hn : NoDupNat (l.map (·.lastSeq))) (x y : HsrNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.lastSeq = y.lastSeq) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_HsrNode_lastSeq_ax_hh (l : List HsrNode) (a : HsrNode) (hn : NoDupNat (l.map (·.lastSeq))) (h : ∀ y ∈ l, y.lastSeq ≠ a.lastSeq) : NoDupNat ((l ++ [a]).map (·.lastSeq)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateNode_yw (mac0 : Nat) (f0 : HsrNode → HsrNode) (l : List HsrNode) (x : HsrNode) (h : x ∈ updateNode mac0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.mac = mac0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateNode] at h
  | cons a0 t ih => simp only [updateNode] at h; grind
theorem updateNode_yz_hh (mac0 : Nat) (f0 : HsrNode → HsrNode) (l : List HsrNode) (h : ∀ y ∈ l, y.mac ≠ mac0) : updateNode mac0 f0 l = l := by
  induction l with
  | nil => simp [updateNode]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateNode, *]
theorem updateNode_mac_yk_hh (mac0 : Nat) (f0 : HsrNode → HsrNode) (l : List HsrNode) (hf : ∀ y, (f0 y).mac = y.mac) (hn : (l.map (·.mac)).Nodup) (x : HsrNode) (h : x ∈ updateNode mac0 f0 l) : (x ∈ l ∧ x.mac ≠ mac0) ∨ ∃ y ∈ l, y.mac = mac0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateNode] at h
  | cons a0 t ih => have hz := updateNode_yz_hh mac0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateNode] at h; grind
theorem updateNode_findNode_fs (mac0 : Nat) (f0 : HsrNode → HsrNode) (l : List HsrNode) (hf : ∀ y, (f0 y).mac = y.mac) : findNode mac0 (updateNode mac0 f0 l) = (findNode mac0 l).map f0 := by
  induction l with
  | nil => simp [updateNode, findNode]
  | cons a0 t ih => by_cases c : a0.mac = mac0 <;> simp [updateNode, findNode, c, hf, ih]
theorem updateNode_findNode_fo (mac0 : Nat) (f0 : HsrNode → HsrNode) (l : List HsrNode) (j : Nat) (hf : ∀ y, (f0 y).mac = y.mac) (hj : j ≠ mac0) : findNode j (updateNode mac0 f0 l) = findNode j l := by
  induction l with
  | nil => simp [updateNode, findNode]
  | cons a0 t ih => by_cases c : a0.mac = mac0 <;> by_cases c2 : a0.mac = j <;> first | (simp [updateNode, findNode, c, c2, hf, ih]; done) | (simp [updateNode, findNode, c, c2, hf, ih] <;> simp_all; done) | grind [updateNode, findNode]
theorem updateNode_NoDupNat_yi_hh (mac0 : Nat) (f0 : HsrNode → HsrNode) (l : List HsrNode) (y : HsrNode) (hn : NoDupNat (l.map (·.mac))) (h : y ∈ l) : (y ∈ updateNode mac0 f0 l ∧ y.mac ≠ mac0) ∨ (f0 y ∈ updateNode mac0 f0 l ∧ y.mac = mac0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateNode_yz_hh mac0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.mac = mac0
      · exact Or.inr ⟨by simp [updateNode, c], c⟩
      · exact Or.inl ⟨by simp [updateNode, c], c⟩
    · by_cases c : a0.mac = mac0
      · have e : y.mac ≠ mac0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateNode, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateNode, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateNode, c, q.1], q.2⟩
grind_pattern updateNode_NoDupNat_yi_hh => updateNode mac0 f0 l, y ∈ l
theorem updateNode_NoDupNat_ye_hh (mac0 : Nat) (f0 : HsrNode → HsrNode) (l : List HsrNode) (e x : HsrNode) (hf : ∀ y, (f0 y).mac = y.mac) (hn : NoDupNat (l.map (·.mac))) (hm : e ∈ l) (hk : e.mac = mac0) (h : x ∈ updateNode mac0 f0 l) : (x ∈ l ∧ x.mac ≠ mac0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateNode_mac_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_HsrNode_mac_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateNode_NoDupNat_ye_hh => x ∈ updateNode mac0 f0 l, e ∈ l
theorem updateNode_NoDupNat_yk (mac0 : Nat) (f0 : HsrNode → HsrNode) (l : List HsrNode) (hf : ∀ y, (f0 y).mac = y.mac) (hn : NoDupNat (l.map (·.mac))) (x : HsrNode) (h : x ∈ updateNode mac0 f0 l) : (x ∈ l ∧ x.mac ≠ mac0) ∨ ∃ y ∈ l, y.mac = mac0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateNode_mac_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findNode_pk_hh (mac0 : Nat) (l : List HsrNode) (e : HsrNode) (h : findNode mac0 l = some e) : e ∈ l ∧ (e.mac == mac0) := by
  induction l generalizing e with
  | nil => simp [findNode] at h
  | cons a0 t ih => first | grind [findNode] | (simp only [findNode] at h; (repeat' split at h) <;> grind)
grind_pattern findNode_pk_hh => findNode mac0 l, some e
theorem findNode_pk (mac0 : Nat) (l : List HsrNode) (e : HsrNode) (h : findNode mac0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findNode] at h
  | cons a0 t ih => first | grind [findNode] | (simp only [findNode] at h; (repeat' split at h) <;> grind)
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
def cn (g : HsrNode → Nat) : List HsrNode → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : HsrNode → Nat) (l : List HsrNode) (x : HsrNode) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : HsrNode → HsrNode) (l : List HsrNode) (p : HsrNode) (h : findNode i l = some p) (n : NoDupNat (l.map (·.mac))) (hk : (f p).mac = p.mac) : (p ∈ l ∧ p.mac = i) ∧ (updateNode i f l).map (·.mac) = l.map (·.mac) ∧ (∀ x ∈ updateNode i f l, x = f p ∨ (x ∈ l ∧ x.mac ≠ i)) ∧ (∀ g : HsrNode → Nat, cn g (updateNode i f l) + g p = cn g l + g (f p)) ∧ findNode i (updateNode i f l) = some (f p) ∧ f p ∈ updateNode i f l ∧ ∀ y ∈ l, y.mac ≠ i → y ∈ updateNode i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findNode] at h; simp only [updateNode]; split at h
    · rename_i z; cases h; have z' : p.mac = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findNode]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.mac ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findNode]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List HsrNode) (h : findNode i l = none) : ∀ r ∈ l, r.mac ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findNode] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List HsrNode) (h : findNode i l = none) : i ∉ l.map (·.mac) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem up (s : HsrState) (h : ValidHsr s) (i : Nat) (p q : HsrNode) (e : findNode i s.nodes = some p) (hk : q.mac = p.mac) (hq : q.lastSeq < hsrSeqMod ∧ q.lastSeenMs ≤ s.nowMs) (a b c : Nat) (ht : a = b + c) : ValidHsr ⟨s.nowMs, s.forgetTimeoutMs, updateNode i (fun _ => q) s.nodes, a, b, c, s.nodesCreated, s.prunedNodes⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; obtain ⟨-, a2, a3, -⟩ := ku i (fun _ => q) _ p e h2 hk
  have l := congrArg List.length a2; simp only [List.length_map] at l
  refine ⟨h1, by rw [a2]; exact h2, fun x m => ?_, ht, by (try dsimp only); rw [l]; exact h5⟩
  rcases a3 x m with r | r
  · rw [r]; exact hq
  · exact h3 x r.1
theorem ml (a : Nat) : a % hsrSeqMod < hsrSeqMod := Nat.mod_lt _ (by decide)
theorem step_ok (s : HsrState) (o : HsrOp) (h : ValidHsr s) : ValidHsr (stepHsr s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h
  cases o with
  | recvFrame i r p =>
    have G : ∀ a b : Nat, ValidHsr (match findNode i s.nodes with
      | none => { s with nodes := s.nodes ++ [⟨i, r % hsrSeqMod, s.nowMs, a, b⟩], totalFrames := s.totalFrames + 1, forwardedFrames := s.forwardedFrames + 1, nodesCreated := s.nodesCreated + 1 }
      | some nd => if seqNrAfter (r % hsrSeqMod) nd.lastSeq then { s with nodes := updateNode i (fun _ => { nd with lastSeq := r % hsrSeqMod, lastSeenMs := s.nowMs, portAFrames := nd.portAFrames + a, portBFrames := nd.portBFrames + b }) s.nodes, totalFrames := s.totalFrames + 1, forwardedFrames := s.forwardedFrames + 1 }
        else { s with nodes := updateNode i (fun _ => { nd with lastSeenMs := s.nowMs, portAFrames := nd.portAFrames + a, portBFrames := nd.portBFrames + b }) s.nodes, totalFrames := s.totalFrames + 1, dupDiscards := s.dupDiscards + 1 }) := fun a b => by
      split
      · rename_i e; refine ⟨h1, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 (gk _ _ e), fun x m => ?_, by (try dsimp only); omega, by simp only [List.length_append, List.length_singleton]; omega⟩
        rcases List.mem_append.1 m with m | m
        · exact h3 x m
        · rw [List.mem_singleton.1 m]; exact ⟨ml _, Nat.le_refl _⟩
      · rename_i nd e; have w := h3 nd (ku i id _ nd e h2 rfl).1.1; split
        · exact up s h i nd _ e (by rfl) (by exact ⟨ml _, Nat.le_refl _⟩) _ _ _ (by omega)
        · exact up s h i nd _ e (by rfl) (by exact ⟨w.1, Nat.le_refl _⟩) _ _ _ (by omega)
    cases p with
    | portA => exact G 1 0
    | portB => exact G 0 1
  | advanceMs d => exact ⟨h1, h2, fun x m => ⟨(h3 x m).1, Nat.le_trans (h3 x m).2 (Nat.le_add_right _ _)⟩, h4, h5⟩
  | pruneNodes =>
    simp only [stepHsr]; refine ⟨h1, ns _ _ h2 (List.filter_sublist.map _), fun x m => h3 x (List.mem_filter.1 m).1, h4, ?_⟩
    have := List.length_filter_le (fun n : HsrNode => decide (s.nowMs < n.lastSeenMs + s.forgetTimeoutMs)) s.nodes; (try dsimp only); omega
theorem c5 (s : HsrState) (i : Nat) (nd : HsrNode) (p : HsrPort) (h : ValidHsr s) (e : findNode i s.nodes = some nd) : (findNode i (stepHsr s (.recvFrame i nd.lastSeq p)).nodes).map (·.lastSeq) = some nd.lastSeq := by
  have w := (h.2.2.1 nd (ku i id _ nd e h.2.1 rfl).1.1).1
  have z : seqNrAfter (nd.lastSeq % hsrSeqMod) nd.lastSeq = false := by rw [Nat.mod_eq_of_lt w]; simp [seqNrAfter, seqDiff16]
  cases p <;> (simp only [stepHsr, e]; rw [z]; simp only [Bool.false_eq_true, if_false]; rw [(ku i _ _ nd e h.2.1 (by rfl)).2.2.2.2.1]; rfl)
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint ku
--nohint gn
--nohint gk
--nohint up
--nohint ml
--nohint c5



theorem run_ok (ops : List HsrOp) : ∀ s, ValidHsr s → ValidHsr (runHsr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (forgetTimeoutMs : Nat) : ValidHsr (initHsr forgetTimeoutMs) := by
  first | (simp [ValidHsr, initHsr, hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk]; done) | grind [ValidHsr, initHsr, hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk] | (simp [ValidHsr, initHsr, hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk]; omega)
theorem reach_ok (forgetTimeoutMs : Nat) (ops : List HsrOp) : ValidHsr (runHsr (initHsr forgetTimeoutMs) ops) := run_ok ops _ (init_ok forgetTimeoutMs)
grind_pattern reach_ok => runHsr (initHsr forgetTimeoutMs) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (simp_all [hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, initHsr, stepHsr, runHsr, ValidHsr, hsrWitness, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk]; done)
  · grind [ValidHsr, stepHsr, hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk]
  · (with_reducible apply run_ok; first | (simp [ValidHsr, initHsr, hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk]; done) | grind [ValidHsr, initHsr, hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk] | (simp [ValidHsr, initHsr, hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk]; omega))
  · ((try simp only [stepHsr]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidHsr, stepHsr, hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk])
  · ((try simp only [stepHsr]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidHsr, stepHsr, hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk])
  · rename_i h e; exact c5 _ _ _ _ h e
  · (simp_all [hsrSeqMod, hsrSeqHalf, NoDupNat, seqDiff16, seqNrAfter, findNode, updateNode, initHsr, stepHsr, runHsr, ValidHsr, hsrWitness, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, updateNode_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findNode_gs, findNode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mac_ap_id, NoDupNat_mac_updateNode_id, updateNode_yw, updateNode_findNode_fs, updateNode_findNode_fo, updateNode_NoDupNat_yk, findNode_pk]; done)
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
