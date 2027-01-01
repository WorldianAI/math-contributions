/-
  AutoPrize (autoprize.org), problem linux-fs-eventpoll-ovflist-et-lt-rearm-nested-depth-safety
  Accepted 2026-12-31, proof id 59820, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findItem_mem (k : Nat) (l : List EpItem) (e : EpItem) (h : findItem k l = some e) : e ∈ l ∧ e.fd = k := by
  induction l <;> first | grind [findItem] | grind (splits := 20) [findItem, Option.isSome]
theorem findItem_none (k : Nat) (l : List EpItem) (h : findItem k l = none) : ∀ e ∈ l, e.fd ≠ k := by
  induction l <;> first | grind [findItem] | grind (splits := 20) [findItem, Option.isSome]
theorem findItem_isNone (k : Nat) (l : List EpItem) (h : (findItem k l).isSome = false) : findItem k l = none := by
  induction l <;> first | grind [findItem, Option.isSome] | grind (splits := 20) [findItem, Option.isSome, Option.isSome]
theorem findItem_uniq (l : List EpItem) (e : EpItem) (hn : NoDupItems l) (h : e ∈ l) : findItem e.fd l = some e := by
  induction l <;> first | grind [findItem, NoDupItems] | grind (splits := 20) [findItem, NoDupItems, Option.isSome]
theorem findEpNode_mem (k : Nat) (l : List EpNode) (e : EpNode) (h : findEpNode k l = some e) : e ∈ l ∧ e.epId = k := by
  induction l <;> first | grind [findEpNode] | grind (splits := 20) [findEpNode, Option.isSome]
theorem findEpNode_none (k : Nat) (l : List EpNode) (h : findEpNode k l = none) : ∀ e ∈ l, e.epId ≠ k := by
  induction l <;> first | grind [findEpNode] | grind (splits := 20) [findEpNode, Option.isSome]
theorem findEpNode_isNone (k : Nat) (l : List EpNode) (h : (findEpNode k l).isSome = false) : findEpNode k l = none := by
  induction l <;> first | grind [findEpNode, Option.isSome] | grind (splits := 20) [findEpNode, Option.isSome, Option.isSome]
theorem memFd_iff (k : Nat) (l : List Nat) : memFd k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memFd] | grind (splits := 20) [memFd, Option.isSome]
theorem memFd_f (k : Nat) (l : List Nat) (h : memFd k l = false) : k ∉ l := by
  induction l <;> first | grind [memFd] | grind (splits := 20) [memFd, Option.isSome]
theorem memFd_app (k : Nat) (l m : List Nat) : memFd k (l ++ m) = (memFd k l || memFd k m) := by
  induction l <;> first | grind [memFd] | grind (splits := 20) [memFd, Option.isSome]
theorem NoDupItems_append (l : List EpItem) (a : EpItem) (h : NoDupItems l) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupItems (l ++ [a]) := by
  induction l <;> first | grind [NoDupItems] | grind (splits := 20) [NoDupItems, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memFd_iff] | grind (splits := 20) [NoDupNat, memFd_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupItems_cat_fd (l m : List EpItem) : NoDupItems (l ++ m) ↔ NoDupItems l ∧ NoDupItems m ∧ ∀ x ∈ l, ∀ y ∈ m, x.fd ≠ y.fd := by
  induction l <;> first | grind [NoDupItems] | grind (splits := 20) [NoDupItems, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memFd_iff] | grind (splits := 20) [NoDupNat, memFd_iff, Option.isSome]
theorem findItem_gs (fd : Nat) (l : List EpItem) (x : EpItem) (h : findItem fd l = some x) : x ∈ l ∧ (x.fd == fd) := by
  induction l <;> first | grind [findItem] | grind (splits := 20) [findItem, Option.isSome]
theorem findItem_gn (fd : Nat) (l : List EpItem) (h : findItem fd l = none) : ∀ x ∈ l, ¬(x.fd == fd) := by
  induction l <;> first | grind [findItem] | grind (splits := 20) [findItem, Option.isSome]
theorem findEpNode_gs (id : Nat) (l : List EpNode) (x : EpNode) (h : findEpNode id l = some x) : x ∈ l ∧ (x.epId == id) := by
  induction l <;> first | grind [findEpNode] | grind (splits := 20) [findEpNode, Option.isSome]
theorem findEpNode_gn (id : Nat) (l : List EpNode) (h : findEpNode id l = none) : ∀ x ∈ l, ¬(x.epId == id) := by
  induction l <;> first | grind [findEpNode] | grind (splits := 20) [findEpNode, Option.isSome]
theorem memFd_gx (fd : Nat) (l : List Nat) : memFd fd l = true ↔ ∃ x ∈ l, (x == fd) := by
  induction l <;> first | grind [memFd] | grind (splits := 20) [memFd, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memFd_app_or (fd : Nat) (l m : List Nat) : memFd fd (l ++ m) = (memFd fd l || memFd fd m) := by
  induction l <;> first | grind [memFd] | grind (splits := 20) [memFd, Option.isSome]
theorem NoDupItems_n_hh (l : List EpItem) : (NoDupItems l) ↔ (l.map (·.fd)).Nodup := by
  induction l with
  | nil => simp [NoDupItems]
  | cons a0 t ih => simp only [NoDupItems, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupItems_ap_id (a : EpItem) (l : List EpItem) (h : NoDupItems l) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupItems (l ++ [a]) := by
  rw [NoDupItems_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
--w101
theorem mf (k : Nat) (l : List Nat) : memFd k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [memFd]
  | cons a t ih => simp only [memFd]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; rw [ih, List.mem_cons]; exact ⟨Or.inr, fun h => h.resolve_left (fun e => c e.symm)⟩
theorem na (l : List Nat) (x : Nat) (h : NoDupNat l) (hx : x ∉ l) : NoDupNat (l ++ [x]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih => simp at hx; exact ⟨by simp [h.1]; omega, ih h.2 hx.2⟩
theorem pu (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (pushUnique x l) ∧ ∀ y, y ∈ pushUnique x l ↔ y ∈ l ∨ y = x := by
  unfold pushUnique; split
  · rename_i c; rw [mf] at c; exact ⟨h, fun y => ⟨Or.inl, fun q => q.elim id (fun e => e ▸ c)⟩⟩
  · rename_i c; rw [mf] at c; exact ⟨na _ _ h c, fun y => by simp⟩
theorem sp (l : List Nat) : ∀ d, NoDupNat d → NoDupNat (spliceUnique d l) ∧ ∀ y, y ∈ spliceUnique d l ↔ y ∈ d ∨ y ∈ l := by
  induction l with
  | nil => intro d h; exact ⟨h, fun y => by simp [spliceUnique]⟩
  | cons a t ih => intro d h; have q := pu a d h; have r := ih _ q.1; refine ⟨r.1, fun y => ?_⟩; simp only [spliceUnique]; rw [r.2, q.2, List.mem_cons, or_assoc]
theorem sp1 (l d : List Nat) (h : NoDupNat d) : NoDupNat (spliceUnique d l) := (sp l d h).1
theorem sp2 (l d : List Nat) (y : Nat) (h : NoDupNat d) (hy : y ∈ spliceUnique d l) : y ∈ d ∨ y ∈ l := ((sp l d h).2 y).1 hy
theorem ds (l : List EpNode) : ∀ b, DescEpIds b l → ∀ n ∈ l, n.epId < b := by
  induction l with
  | nil => simp
  | cons a t ih => intro b h n hn; rcases List.mem_cons.1 hn with q | q
                   · rw [q]; exact h.1
                   · have := ih _ h.2 n q; have := h.1; omega
theorem fm (k : Nat) (l : List EpNode) (n : EpNode) (h : findEpNode k l = some n) : n ∈ l ∧ n.epId = k := by
  induction l with
  | nil => simp [findEpNode] at h
  | cons a t ih => simp only [findEpNode] at h; split at h
                   · rename_i c; simp at c; cases h; exact ⟨by simp, c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem en (s : EpollState) (k : Nat) (n : EpNode) (hv : ValidEpoll s) (h : findEpNode k s.nodes = some n) (hd : ¬ epMaxDepth ≤ n.depth) : ∀ m, m ∈ ({ epId := s.nextEpId, parent := some k, depth := n.depth + 1 } :: s.nodes : List EpNode) → m.depth ≤ epMaxDepth ∧ (∀ p, m.parent = some p → p < m.epId ∧ ∃ pn, findEpNode p ({ epId := s.nextEpId, parent := some k, depth := n.depth + 1 } :: s.nodes) = some pn ∧ m.depth = pn.depth + 1) := by
  have hx := ds _ _ hv.2.2.2.2.2.2.2.1; have hf := fm _ _ _ h; have hy := hx _ hf.1
  intro m hm; rcases List.mem_cons.1 hm with q | q
  · subst q; refine ⟨by dsimp only; omega, fun p hp => ?_⟩; dsimp only at hp ⊢; cases hp
    refine ⟨by omega, n, ?_, rfl⟩; simp only [findEpNode]; rw [if_neg (by simp; omega)]; exact h
  · have r := hv.2.2.2.2.2.2.2.2 m q; refine ⟨r.1, fun p hp => ?_⟩; obtain ⟨r1, pn, r2, r3⟩ := r.2 p hp; have := hx m q
    refine ⟨r1, pn, ?_, r3⟩; simp only [findEpNode]; rw [if_neg (by simp; omega)]; exact r2
--nohint mf
--nohint pu
--nohint sp
--nohint na
--stepalt exact en _ _ _ hv0 (by assumption) (by assumption)
--stepalt exact en _ _ _ hv0 (by assumption) (by assumption) _ (by assumption)
--stepalt exact (en _ _ _ hv0 (by assumption) (by assumption) _ (by assumption)).1
--stepalt exact (en _ _ _ hv0 (by assumption) (by assumption) _ (by assumption)).2
--stepalt exact (en _ _ _ hv0 (by assumption) (by assumption) _ (by assumption)).2 _ (by assumption)
theorem fi (k : Nat) (l : List EpItem) (h : (findItem k l).isSome ≠ true) : ∀ x, x ∈ l → k ≠ x.fd := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findItem] at h; split at h
                   · simp at h
                   · rename_i c; simp at c; intro x hx; rcases List.mem_cons.1 hx with g | g
                     · rw [g]; exact fun e => c e.symm
                     · exact ih h x g
theorem fc (k : Nat) (a : EpItem) (l : List EpItem) (h : (findItem k l).isSome = true) : (findItem k (a :: l)).isSome = true := by
  simp only [findItem]; split
  · rfl
  · exact h
theorem so (k : Nat) (l : List EpItem) (x : EpItem) (h : findItem k l = some x) : (findItem k l).isSome = true := by rw [h]; rfl
theorem e1 (s : EpollState) (k : Nat) (m : TriggerMode) (b : Bool) (h : ValidEpoll s) (c : ¬ (findItem k s.items).isSome = true) : ValidEpoll { s with items := { fd := k, mode := m, levelActive := b } :: s.items } := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h; exact ⟨⟨fi _ _ c, b1⟩, b2, b3, b4, fun y hy => fc _ _ _ (b5 y hy), b6⟩
theorem e2 (s : EpollState) (k : Nat) (x : EpItem) (h : ValidEpoll s) (c : findItem k s.items = some x) (d : s.scanning = true) : ValidEpoll { s with ovflist := pushUnique k s.ovflist } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; have q := pu k s.ovflist b4
  refine ⟨b1, b2, b3, q.1, fun y hy => ?_, fun g => absurd (g.symm.trans d) (by simp), b7⟩
  rcases hy with g | g | g
  · exact b5 y (Or.inl g)
  · exact b5 y (Or.inr (Or.inl g))
  · rcases (q.2 y).1 g with r | r
    · exact b5 y (Or.inr (Or.inr r))
    · rw [r]; exact so _ _ _ c
theorem e3 (s : EpollState) (k : Nat) (x : EpItem) (h : ValidEpoll s) (c : findItem k s.items = some x) : ValidEpoll { s with rdllist := pushUnique k s.rdllist } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; have q := pu k s.rdllist b2
  refine ⟨b1, q.1, b3, b4, fun y hy => ?_, b6, b7⟩
  rcases hy with g | g
  · rcases (q.2 y).1 g with r | r
    · exact b5 y (Or.inl r)
    · rw [r]; exact so _ _ _ c
  · exact b5 y (Or.inr g)
theorem e0 (s : EpollState) (k : Nat) (r : List Nat) (h : ValidEpoll s) (e : s.txlist = k :: r) : ValidEpoll { s with txlist := r } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; rw [e] at b3 b5 b6
  exact ⟨b1, b2, b3.2, b4, fun y hy => b5 y (hy.imp id (fun g => g.imp (fun z => by simp [z]) id)), fun g => (by have := (b6 g).1; cases this), b7⟩
theorem e5 (s : EpollState) (k : Nat) (r : List Nat) (x : EpItem) (h : ValidEpoll s) (e : s.txlist = k :: r) (c : findItem k s.items = some x) : ValidEpoll { s with txlist := r, rdllist := pushUnique k s.rdllist } := e3 _ k x (e0 s k r h e) c
theorem e6 (s : EpollState) (h : ValidEpoll s) (c : ¬ (!s.scanning || !s.txlist.isEmpty) = true) : ValidEpoll { s with rdllist := spliceUnique s.rdllist s.ovflist, ovflist := [], scanning := false } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; simp at c
  exact ⟨b1, sp1 _ _ b2, b3, trivial, fun y hy => hy.elim (fun g => (sp2 _ _ y b2 g).elim (fun z => b5 y (Or.inl z)) (fun z => b5 y (Or.inr (Or.inr z)))) (fun g => g.elim (fun z => b5 y (Or.inr (Or.inl z))) (fun z => by cases z)), fun _ => ⟨c.2, rfl⟩, b7⟩
theorem e7 (s : EpollState) (h : ValidEpoll s) (c : ¬ s.scanning = true) : ValidEpoll { s with txlist := s.rdllist, rdllist := [], ovflist := [], scanning := true } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h
  exact ⟨b1, trivial, b2, trivial, fun y hy => hy.elim (fun g => by cases g) (fun g => g.elim (fun z => b5 y (Or.inl z)) (fun z => by cases z)), fun g => (by cases g), b7⟩
theorem e8 (s : EpollState) (k : Nat) (n : EpNode) (h : ValidEpoll s) (c : findEpNode k s.nodes = some n) (d : ¬ epMaxDepth ≤ n.depth) : ValidEpoll { s with nodes := { epId := s.nextEpId, parent := some k, depth := n.depth + 1 } :: s.nodes, nextEpId := s.nextEpId + 1 } := by
  have q := en s k n h c d; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h
  exact ⟨b1, b2, b3, b4, b5, b6, Nat.le_add_left _ _, ⟨Nat.lt_succ_self _, b8⟩, q⟩
--nohint fi
--nohint fc
--nohint so
--nohint e0
--nohint e1
--nohint e2
--nohint e3
--nohint e5
--nohint e6
--nohint e7
--nohint e8
--stepalt have q := e1 s _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--stepalt have q := e2 s _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--stepalt have q := e3 s _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--stepalt have q := e5 s _ _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--stepalt have q := e0 s _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--stepalt have q := e6 s hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--stepalt have q := e7 s hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--stepalt have q := e8 s _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--genstep
theorem step_ok (s : EpollState) (op : EpollOp) (h : ValidEpoll s) : ValidEpoll (stepEpoll s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepEpoll]) <;> (repeat' split) <;> first | exact hv0 | (exact e1 s _ _ _ hv0 (by assumption)) | (exact e2 s _ _ hv0 (by assumption) (by assumption)) | (exact e3 s _ _ hv0 (by assumption)) | (exact e5 s _ _ _ hv0 (by assumption) (by assumption)) | (exact e0 s _ _ hv0 (by assumption)) | (exact e6 s hv0 (by assumption)) | (exact e7 s hv0 (by assumption)) | (exact e8 s _ _ hv0 (by assumption) (by assumption)) | (simp only [ValidEpoll] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (exact en _ _ _ hv0 (by assumption) (by assumption)) | (exact en _ _ _ hv0 (by assumption) (by assumption) _ (by assumption)) | (exact (en _ _ _ hv0 (by assumption) (by assumption) _ (by assumption)).1) | (exact (en _ _ _ hv0 (by assumption) (by assumption) _ (by assumption)).2) | (exact (en _ _ _ hv0 (by assumption) (by assumption) _ (by assumption)).2 _ (by assumption)) | (simp_all; done) | (simp_all; omega) | grind [epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, NoDupItems, NoDupNat, DescEpIds, sp1, sp2, ds, fm, en] | simp_all [epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, NoDupItems, NoDupNat, DescEpIds] | skip)
--endgenstep


theorem run_ok (ops : List EpollOp) : ∀ s, ValidEpoll s → ValidEpoll (runEpoll s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEpoll (initEpoll ) := by
  first | (simp [ValidEpoll, initEpoll, epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, NoDupItems, NoDupNat, DescEpIds, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; done) | grind [ValidEpoll, initEpoll, epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, NoDupItems, NoDupNat, DescEpIds, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en] | (simp [ValidEpoll, initEpoll, epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, NoDupItems, NoDupNat, DescEpIds, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; omega)
theorem reach_ok  (ops : List EpollOp) : ValidEpoll (runEpoll (initEpoll ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEpoll (initEpoll ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEpoll, initEpoll, epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, NoDupItems, NoDupNat, DescEpIds, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; done) | grind [ValidEpoll, initEpoll, epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, NoDupItems, NoDupNat, DescEpIds, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en] | (simp [ValidEpoll, initEpoll, epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, NoDupItems, NoDupNat, DescEpIds, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; omega))
  · (simp_all [epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, initEpoll, stepEpoll, runEpoll, NoDupItems, NoDupNat, DescEpIds, ValidEpoll, epollWitnessTrace, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; done)
  · (simp_all [epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, initEpoll, stepEpoll, runEpoll, NoDupItems, NoDupNat, DescEpIds, ValidEpoll, epollWitnessTrace, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; done)
  · rename_i s h h1 h2 k h3
    simp only [stepEpoll, h1, h2]; exact ((sp _ _ h.2.1).2 _).2 (Or.inl h3)
  · rename_i s h h1 h2 k h3
    simp only [stepEpoll, h1, h2]; exact ((sp _ _ h.2.1).2 _).2 (Or.inr h3)
  · (simp_all [epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, initEpoll, stepEpoll, runEpoll, NoDupItems, NoDupNat, DescEpIds, ValidEpoll, epollWitnessTrace, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; done)
  · (simp_all [epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, initEpoll, stepEpoll, runEpoll, NoDupItems, NoDupNat, DescEpIds, ValidEpoll, epollWitnessTrace, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; done)
  · rename_i s k r i h h1 h2 h3 h4 h5
    simp only [stepEpoll, h1, h2, h3, h4, h5]; exact ((pu _ _ h.2.1).2 _).2 (Or.inr rfl)
  · (simp_all [epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, initEpoll, stepEpoll, runEpoll, NoDupItems, NoDupNat, DescEpIds, ValidEpoll, epollWitnessTrace, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; done)
  · (simp_all [epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, initEpoll, stepEpoll, runEpoll, NoDupItems, NoDupNat, DescEpIds, ValidEpoll, epollWitnessTrace, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; done)
  · (simp_all [epMaxDepth, findItem, findEpNode, memFd, pushUnique, spliceUnique, isAncFuel, isAncestor, initEpoll, stepEpoll, runEpoll, NoDupItems, NoDupNat, DescEpIds, ValidEpoll, epollWitnessTrace, findItem_mem, findItem_none, findItem_isNone, findItem_uniq, findEpNode_mem, findEpNode_none, findEpNode_isNone, memFd_iff, memFd_f, memFd_app, NoDupItems_append, NoDupNat_append, NoDupNat_app, NoDupItems_cat_fd, NoDupNat_cat, findItem_gs, findItem_gn, findEpNode_gs, findEpNode_gn, memFd_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memFd_app_or, NoDupItems_ap_id, sp1, sp2, ds, fm, en]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
