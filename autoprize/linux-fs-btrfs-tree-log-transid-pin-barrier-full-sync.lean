/-
  AutoPrize (autoprize.org), problem linux-fs-btrfs-tree-log-transid-pin-barrier-full-sync
  Accepted 2026-12-31, proof id 60014, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findLogInode_mem (k : Nat) (l : List LogInode) (e : LogInode) (h : findLogInode k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l <;> first | grind [findLogInode] | grind (splits := 20) [findLogInode, Option.isSome]
theorem findLogInode_none (k : Nat) (l : List LogInode) (h : findLogInode k l = none) : ∀ e ∈ l, e.ino ≠ k := by
  induction l <;> first | grind [findLogInode] | grind (splits := 20) [findLogInode, Option.isSome]
theorem findLogInode_isNone (k : Nat) (l : List LogInode) (h : (findLogInode k l).isSome = false) : findLogInode k l = none := by
  induction l <;> first | grind [findLogInode, Option.isSome] | grind (splits := 20) [findLogInode, Option.isSome, Option.isSome]
theorem findLogInode_uniq (l : List LogInode) (e : LogInode) (hn : NoDupLogInodes l) (h : e ∈ l) : findLogInode e.ino l = some e := by
  induction l <;> first | grind [findLogInode, NoDupLogInodes] | grind (splits := 20) [findLogInode, NoDupLogInodes, Option.isSome]
theorem updLogInode_mem (k : Nat) (fn : LogInode → LogInode) (l : List LogInode) (x : LogInode) (h : x ∈ updLogInode k fn l) : x ∈ l ∨ ∃ e, findLogInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findLogInode, updLogInode] | grind (splits := 20) [findLogInode, updLogInode, Option.isSome]
theorem updLogInode_same (k : Nat) (fn : LogInode → LogInode) (l : List LogInode) (hf : ∀ e, (fn e).ino = e.ino) : findLogInode k (updLogInode k fn l) = (findLogInode k l).map fn := by
  induction l <;> first | grind [findLogInode, updLogInode] | grind (splits := 20) [findLogInode, updLogInode, Option.isSome]
theorem updLogInode_other (k j : Nat) (fn : LogInode → LogInode) (l : List LogInode) (hf : ∀ e, (fn e).ino = e.ino) (h : j ≠ k) : findLogInode j (updLogInode k fn l) = findLogInode j l := by
  induction l <;> first | grind [findLogInode, updLogInode] | grind (splits := 20) [findLogInode, updLogInode, Option.isSome]
theorem updLogInode_memk (k : Nat) (fn : LogInode → LogInode) (l : List LogInode) (x : LogInode) (hf : ∀ e, (fn e).ino = e.ino) (hn : NoDupLogInodes l) (h : x ∈ updLogInode k fn l) : (x ∈ l ∧ x.ino ≠ k) ∨ ∃ e, findLogInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findLogInode, updLogInode, NoDupLogInodes, updLogInode_mem, findLogInode_mem] | grind (splits := 20) [findLogInode, updLogInode, NoDupLogInodes, updLogInode_mem, findLogInode_mem, Option.isSome]
theorem updLogInode_length (k : Nat) (fn : LogInode → LogInode) (l : List LogInode) : (updLogInode k fn l).length = l.length := by
  induction l <;> first | grind [updLogInode] | grind (splits := 20) [updLogInode, Option.isSome]
theorem NoDupLogInodes_updLogInode (k : Nat) (fn : LogInode → LogInode) (l : List LogInode) (hf : ∀ e, (fn e).ino = e.ino) (h : NoDupLogInodes l) : NoDupLogInodes (updLogInode k fn l) := by
  induction l <;> first | grind [updLogInode, NoDupLogInodes, findLogInode_mem, updLogInode_mem] | grind (splits := 20) [updLogInode, NoDupLogInodes, findLogInode_mem, updLogInode_mem, Option.isSome]
theorem NoDupLogInodes_append (l : List LogInode) (a : LogInode) (h : NoDupLogInodes l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupLogInodes (l ++ [a]) := by
  induction l <;> first | grind [NoDupLogInodes] | grind (splits := 20) [NoDupLogInodes, Option.isSome]
theorem clearAllInodes_len_le  (l : List LogInode) : (clearAllInodes  l).length ≤ l.length := by
  induction l <;> first | grind [clearAllInodes] | grind (splits := 20) [clearAllInodes, Option.isSome]
theorem clearAllInodes_len_eq  (l : List LogInode) : (clearAllInodes  l).length = l.length := by
  induction l <;> first | grind [clearAllInodes] | grind (splits := 20) [clearAllInodes, Option.isSome]
theorem clearAllInodes_key  (l : List LogInode) (x : LogInode) (h : x ∈ clearAllInodes  l) : ∃ y ∈ l, y.ino = x.ino := by
  induction l <;> first | grind [clearAllInodes] | grind (splits := 20) [clearAllInodes, Option.isSome]
theorem NoDupLogInodes_clearAllInodes_p  (l : List LogInode) (h : NoDupLogInodes l) : NoDupLogInodes (clearAllInodes  l) := by
  induction l <;> first | grind [clearAllInodes, NoDupLogInodes, clearAllInodes_key] | grind (splits := 20) [clearAllInodes, NoDupLogInodes, clearAllInodes_key, Option.isSome]
theorem NoDupLogInodes_cat_ino (l m : List LogInode) : NoDupLogInodes (l ++ m) ↔ NoDupLogInodes l ∧ NoDupLogInodes m ∧ ∀ x ∈ l, ∀ y ∈ m, x.ino ≠ y.ino := by
  induction l <;> first | grind [NoDupLogInodes] | grind (splits := 20) [NoDupLogInodes, Option.isSome]
theorem findLogInode_gs (ino : Nat) (l : List LogInode) (x : LogInode) (h : findLogInode ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findLogInode] | grind (splits := 20) [findLogInode, Option.isSome]
theorem findLogInode_gn (ino : Nat) (l : List LogInode) (h : findLogInode ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findLogInode] | grind (splits := 20) [findLogInode, Option.isSome]
theorem NoDupLogInodes_n_hh (l : List LogInode) : (NoDupLogInodes l) ↔ (l.map (·.ino)).Nodup := by
  induction l with
  | nil => simp [NoDupLogInodes]
  | cons a0 t ih => simp only [NoDupLogInodes, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupLogInodes_ap_id (a : LogInode) (l : List LogInode) (h : NoDupLogInodes l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupLogInodes (l ++ [a]) := by
  rw [NoDupLogInodes_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updLogInode_ino_s_hh (ino : Nat) (fn : LogInode → LogInode) (l : List LogInode) (hf_fn : ∀ x, (fn x).ino = x.ino) : ((updLogInode ino fn l).map (·.ino)).Sublist (l.map (·.ino)) := by
  induction l with
  | nil => simp [updLogInode]
  | cons a0 t ih =>
    simp only [updLogInode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLogInodes_updLogInode_id (ino : Nat) (fn : LogInode → LogInode) (l : List LogInode) (hf_fn : ∀ x, (fn x).ino = x.ino) (h : NoDupLogInodes l) : NoDupLogInodes (updLogInode ino fn l) := by
  rw [NoDupLogInodes_n_hh] at h ⊢; exact h.sublist (updLogInode_ino_s_hh ino fn l hf_fn)
theorem clearAllInodes_ino_s_hh  (l : List LogInode) : ((clearAllInodes l).map (·.ino)).Sublist (l.map (·.ino)) := by
  induction l with
  | nil => simp [clearAllInodes]
  | cons a0 t ih =>
    simp only [clearAllInodes, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLogInodes_clearAllInodes_id  (l : List LogInode) (h : NoDupLogInodes l) : NoDupLogInodes (clearAllInodes l) := by
  rw [NoDupLogInodes_n_hh] at h ⊢; exact h.sublist (clearAllInodes_ino_s_hh  l)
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
theorem NoDupLogInodes_LogInode_ino_uq_hh (l : List LogInode) (hn : NoDupLogInodes l) (x y : LogInode) (hx : x ∈ l) (hy : y ∈ l) (e : x.ino = y.ino) : x = y := by
  rw [NoDupLogInodes_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updLogInode_yw (ino0 : Nat) (fn0 : LogInode → LogInode) (l : List LogInode) (x : LogInode) (h : x ∈ updLogInode ino0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updLogInode] at h
  | cons a0 t ih => simp only [updLogInode] at h; grind
theorem updLogInode_yz_hh (ino0 : Nat) (fn0 : LogInode → LogInode) (l : List LogInode) (h : ∀ y ∈ l, y.ino ≠ ino0) : updLogInode ino0 fn0 l = l := by
  induction l with
  | nil => simp [updLogInode]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updLogInode, *]
theorem updLogInode_ino_yk_hh (ino0 : Nat) (fn0 : LogInode → LogInode) (l : List LogInode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : (l.map (·.ino)).Nodup) (x : LogInode) (h : x ∈ updLogInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updLogInode] at h
  | cons a0 t ih => have hz := updLogInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updLogInode] at h; grind
theorem updLogInode_findLogInode_fs (ino0 : Nat) (fn0 : LogInode → LogInode) (l : List LogInode) (hf : ∀ y, (fn0 y).ino = y.ino) : findLogInode ino0 (updLogInode ino0 fn0 l) = (findLogInode ino0 l).map fn0 := by
  induction l with
  | nil => simp [updLogInode, findLogInode]
  | cons a0 t ih => by_cases c : a0.ino = ino0 <;> simp [updLogInode, findLogInode, c, hf, ih]
theorem updLogInode_findLogInode_fo (ino0 : Nat) (fn0 : LogInode → LogInode) (l : List LogInode) (j : Nat) (hf : ∀ y, (fn0 y).ino = y.ino) (hj : j ≠ ino0) : findLogInode j (updLogInode ino0 fn0 l) = findLogInode j l := by
  induction l with
  | nil => simp [updLogInode, findLogInode]
  | cons a0 t ih => by_cases c : a0.ino = ino0 <;> by_cases c2 : a0.ino = j <;> first | (simp [updLogInode, findLogInode, c, c2, hf, ih]; done) | (simp [updLogInode, findLogInode, c, c2, hf, ih] <;> simp_all; done) | grind [updLogInode, findLogInode]
theorem updLogInode_NoDupLogInodes_yi_hh (ino0 : Nat) (fn0 : LogInode → LogInode) (l : List LogInode) (y : LogInode) (hn : NoDupLogInodes l) (h : y ∈ l) : (y ∈ updLogInode ino0 fn0 l ∧ y.ino ≠ ino0) ∨ (fn0 y ∈ updLogInode ino0 fn0 l ∧ y.ino = ino0) := by
  rw [NoDupLogInodes_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updLogInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.ino = ino0
      · exact Or.inr ⟨by simp [updLogInode, c], c⟩
      · exact Or.inl ⟨by simp [updLogInode, c], c⟩
    · by_cases c : a0.ino = ino0
      · have e : y.ino ≠ ino0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updLogInode, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updLogInode, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updLogInode, c, q.1], q.2⟩
grind_pattern updLogInode_NoDupLogInodes_yi_hh => updLogInode ino0 fn0 l, y ∈ l
theorem updLogInode_NoDupLogInodes_ye_hh (ino0 : Nat) (fn0 : LogInode → LogInode) (l : List LogInode) (e x : LogInode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : NoDupLogInodes l) (hm : e ∈ l) (hk : e.ino = ino0) (h : x ∈ updLogInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupLogInodes_n_hh] at q
  rcases updLogInode_ino_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupLogInodes_LogInode_ino_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updLogInode_NoDupLogInodes_ye_hh => x ∈ updLogInode ino0 fn0 l, e ∈ l
theorem updLogInode_NoDupLogInodes_yk (ino0 : Nat) (fn0 : LogInode → LogInode) (l : List LogInode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : NoDupLogInodes l) (x : LogInode) (h : x ∈ updLogInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  rw [NoDupLogInodes_n_hh] at hn; exact updLogInode_ino_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findLogInode_pk_hh (ino0 : Nat) (l : List LogInode) (e : LogInode) (h : findLogInode ino0 l = some e) : e ∈ l ∧ (e.ino == ino0) := by
  induction l generalizing e with
  | nil => simp [findLogInode] at h
  | cons a0 t ih => first | grind [findLogInode] | (simp only [findLogInode] at h; (repeat' split at h) <;> grind)
grind_pattern findLogInode_pk_hh => findLogInode ino0 l, some e
theorem findLogInode_pk (ino0 : Nat) (l : List LogInode) (e : LogInode) (h : findLogInode ino0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findLogInode] at h
  | cons a0 t ih => first | grind [findLogInode] | (simp only [findLogInode] at h; (repeat' split at h) <;> grind)
theorem clearAllInodes_mp_hh  (l : List LogInode) : clearAllInodes l = l.map (fun y => { y with dirty := false, needsFullSync := false }) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [clearAllInodes, List.map_cons, ih]
theorem clearAllInodes_mp_e_hh  (l : List LogInode) (x : LogInode) (h : x ∈ clearAllInodes l) : ∃ y ∈ l, x = { y with dirty := false, needsFullSync := false } := by
  rw [clearAllInodes_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern clearAllInodes_mp_e_hh => x ∈ clearAllInodes l
theorem NoDupLogInodes_pw_hh (l : List LogInode) : NoDupLogInodes l ↔ l.Pairwise (fun uu vv => uu.ino ≠ vv.ino) := by
  induction l with
  | nil => simp [NoDupLogInodes]
  | cons a t ih => first | (simp only [NoDupLogInodes, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupLogInodes]
    | cons c u =>
      simp only [NoDupLogInodes] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupLogInodes_sl_hh (l m : List LogInode) (h : m.Sublist l) (h2 : NoDupLogInodes l) : NoDupLogInodes m := by
  rw [NoDupLogInodes_pw_hh] at *; exact h2.sublist h
theorem NoDupLogInodes_tail_sq (l : List LogInode) (h : NoDupLogInodes l) : NoDupLogInodes l.tail := NoDupLogInodes_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupLogInodes_dropLast_sq (l : List LogInode) (h : NoDupLogInodes l) : NoDupLogInodes l.dropLast := NoDupLogInodes_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem um (k : Nat) (f : LogInode → LogInode) (l : List LogInode) (x : LogInode) (h : x ∈ updLogInode k f l) : x ∈ l ∨ ∃ y ∈ l, x = f y := by
  induction l <;> grind [updLogInode]
theorem un (k : Nat) (f : LogInode → LogInode) (hf : ∀ x, (f x).ino = x.ino) (l : List LogInode) (h : NoDupLogInodes l) : NoDupLogInodes (updLogInode k f l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    simp only [updLogInode]; split
    · exact ⟨fun x hx => by rw [hf]; exact h.1 x hx, h.2⟩
    · refine ⟨fun x hx => ?_, ih h.2⟩
      rcases um k f t x hx with hx | ⟨y, hy, e⟩
      · exact h.1 x hx
      · rw [e, hf]; exact h.1 y hy
theorem cm (l : List LogInode) (x : LogInode) (h : x ∈ clearAllInodes l) : ∃ y ∈ l, x.ino = y.ino ∧ x.loggedTrans = y.loggedTrans := by
  induction l <;> grind [clearAllInodes]
theorem cn (l : List LogInode) (h : NoDupLogInodes l) : NoDupLogInodes (clearAllInodes l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    refine ⟨fun x hx => ?_, ih h.2⟩
    obtain ⟨y, hy, e, _⟩ := cm t x hx
    rw [e]; exact h.1 y hy
theorem fnn (k : Nat) (l : List LogInode) (h : findLogInode k l = none) : ∀ x ∈ l, k ≠ x.ino := by
  induction l <;> grind [findLogInode]
theorem fc (s : TreeLogState) (b : Bool) (h : ValidTreeLog s) : ValidTreeLog (doFullCommit s b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨cn _ h1, Nat.le_refl _, Nat.le_succ _, by simp [doFullCommit], ?_⟩
  intro i hi
  obtain ⟨y, hy, _, e⟩ := cm _ _ hi
  have := h5 y hy
  simp only [doFullCommit]; omega
--nohint um
--nohint un
--nohint cm
--nohint cn
--nohint fnn
--nohint fc


set_option maxHeartbeats 0 in
theorem step_ok (s : TreeLogState) (op : TreeLogOp) (h : ValidTreeLog s) : ValidTreeLog (stepTreeLog s op) := by
  have hv0 := h
  simp only [ValidTreeLog] at h
  cases op <;> (try simp only [stepTreeLog]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTreeLog]); (repeat' apply And.intro)))
  · grind [findLogInode, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_gs, findLogInode_gn, findLogInode_pk]
  · grind [findLogInode, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, NoDupLogInodes_append, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]
  · omega
  · omega
  · grind [findLogInode, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_gs, findLogInode_gn, findLogInode_pk]
  · grind [findLogInode, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_gs, findLogInode_gn, findLogInode_pk]
  · grind [findLogInode, updLogInode, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]
  · omega
  · omega
  · grind [findLogInode, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_gs, findLogInode_gn, findLogInode_pk]
  · grind [findLogInode, updLogInode, findLogInode_mem, findLogInode_none, findLogInode_isNone, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_length, findLogInode_gs, findLogInode_gn, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, findLogInode_pk]
  · grind [findLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_clearAllInodes_id, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]
  · grind [findLogInode, clearAllInodes, doFullCommit, findLogInode_mem, findLogInode_none, findLogInode_isNone, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, findLogInode_gs, findLogInode_gn, findLogInode_pk]
  · grind [findLogInode, clearAllInodes, doFullCommit, findLogInode_mem, findLogInode_none, findLogInode_isNone, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, findLogInode_gs, findLogInode_gn, findLogInode_pk]
  · grind [findLogInode, clearAllInodes, doFullCommit, findLogInode_mem, findLogInode_none, findLogInode_isNone, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, findLogInode_gs, findLogInode_gn, findLogInode_pk]
  · grind [findLogInode, clearAllInodes, doFullCommit, findLogInode_mem, findLogInode_none, findLogInode_isNone, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, findLogInode_gs, findLogInode_gn, findLogInode_pk]
  · grind [findLogInode, updLogInode, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]
  · omega
  · omega
  · grind [findLogInode, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_gs, findLogInode_gn, findLogInode_pk]
  · grind [findLogInode, updLogInode, findLogInode_mem, findLogInode_none, findLogInode_isNone, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_length, findLogInode_gs, findLogInode_gn, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, findLogInode_pk]
  · grind [NoDupLogInodes, NoDupLogInodes_append, NoDupLogInodes_cat_ino, NoDupLogInodes_ap_id, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]
  · grind []
  · omega
  · grind []
  · grind []
  · grind [clearAllInodes, doFullCommit, NoDupLogInodes, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, NoDupLogInodes_ap_id, NoDupLogInodes_clearAllInodes_id, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]
  · grind [clearAllInodes, doFullCommit, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key]
  · grind [clearAllInodes, doFullCommit, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key]
  · grind [clearAllInodes, doFullCommit, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key]
  · grind [clearAllInodes, doFullCommit, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key]
theorem run_ok (ops : List TreeLogOp) : ∀ s, ValidTreeLog s → ValidTreeLog (runTreeLog s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTreeLog (initTreeLog ) := by
  first | (simp [ValidTreeLog, initTreeLog, findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done) | grind [ValidTreeLog, initTreeLog, findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq] | (simp [ValidTreeLog, initTreeLog, findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; omega)
theorem reach_ok  (ops : List TreeLogOp) : ValidTreeLog (runTreeLog (initTreeLog ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTreeLog (initTreeLog ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTreeLog, initTreeLog, findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done) | grind [ValidTreeLog, initTreeLog, findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq] | (simp [ValidTreeLog, initTreeLog, findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; omega))
  · (rename_i s ops h; (try clear h2); (try clear h3); induction ops generalizing s with
       | nil => exact Nat.le_refl _
       | cons op t ih =>
         simp only [runTreeLog]; refine Nat.le_trans ?_ (ih _ (step_ok _ _ h))
         simp only [ValidTreeLog] at h; cases op <;> (try simp only [stepTreeLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | rfl | omega | (dsimp only; omega) | grind [findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq])
  · (rename_i s ops h; (try clear h2); (try clear h3); induction ops generalizing s with
       | nil => exact Nat.le_refl _
       | cons op t ih =>
         simp only [runTreeLog]; refine Nat.le_trans ?_ (ih _ (step_ok _ _ h))
         simp only [ValidTreeLog] at h; cases op <;> (try simp only [stepTreeLog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | rfl | omega | (dsimp only; omega) | grind [findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq])
  · (simp_all [findLogInode, updLogInode, clearAllInodes, initTreeLog, doFullCommit, stepTreeLog, runTreeLog, NoDupLogInodes, ValidTreeLog, treeLogWitnessTrace, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done)
  · (simp_all [findLogInode, updLogInode, clearAllInodes, initTreeLog, doFullCommit, stepTreeLog, runTreeLog, NoDupLogInodes, ValidTreeLog, treeLogWitnessTrace, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done)
  · (simp_all [findLogInode, updLogInode, clearAllInodes, initTreeLog, doFullCommit, stepTreeLog, runTreeLog, NoDupLogInodes, ValidTreeLog, treeLogWitnessTrace, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done)
  · (simp_all [findLogInode, updLogInode, clearAllInodes, initTreeLog, doFullCommit, stepTreeLog, runTreeLog, NoDupLogInodes, ValidTreeLog, treeLogWitnessTrace, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done)
  · (simp_all [findLogInode, updLogInode, clearAllInodes, initTreeLog, doFullCommit, stepTreeLog, runTreeLog, NoDupLogInodes, ValidTreeLog, treeLogWitnessTrace, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done)
  · grind [ValidTreeLog, stepTreeLog, findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]
  · (simp_all [findLogInode, updLogInode, clearAllInodes, initTreeLog, doFullCommit, stepTreeLog, runTreeLog, NoDupLogInodes, ValidTreeLog, treeLogWitnessTrace, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done)
  · (simp_all [findLogInode, updLogInode, clearAllInodes, initTreeLog, doFullCommit, stepTreeLog, runTreeLog, NoDupLogInodes, ValidTreeLog, treeLogWitnessTrace, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done)
  · (simp_all [findLogInode, updLogInode, clearAllInodes, initTreeLog, doFullCommit, stepTreeLog, runTreeLog, NoDupLogInodes, ValidTreeLog, treeLogWitnessTrace, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done)
  · (simp_all [findLogInode, updLogInode, clearAllInodes, initTreeLog, doFullCommit, stepTreeLog, runTreeLog, NoDupLogInodes, ValidTreeLog, treeLogWitnessTrace, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done)
  · (simp_all [findLogInode, updLogInode, clearAllInodes, initTreeLog, doFullCommit, stepTreeLog, runTreeLog, NoDupLogInodes, ValidTreeLog, treeLogWitnessTrace, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]; done)
  · grind [ValidTreeLog, stepTreeLog, findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]
  · grind [ValidTreeLog, stepTreeLog, findLogInode, updLogInode, clearAllInodes, doFullCommit, NoDupLogInodes, findLogInode_mem, findLogInode_none, findLogInode_isNone, findLogInode_uniq, updLogInode_mem, updLogInode_same, updLogInode_other, updLogInode_memk, updLogInode_length, NoDupLogInodes_updLogInode, NoDupLogInodes_append, clearAllInodes_len_le, clearAllInodes_len_eq, clearAllInodes_key, NoDupLogInodes_clearAllInodes_p, NoDupLogInodes_cat_ino, findLogInode_gs, findLogInode_gn, NoDupLogInodes_ap_id, NoDupLogInodes_updLogInode_id, NoDupLogInodes_clearAllInodes_id, updLogInode_yw, updLogInode_findLogInode_fs, updLogInode_findLogInode_fo, updLogInode_NoDupLogInodes_yk, findLogInode_pk, NoDupLogInodes_tail_sq, NoDupLogInodes_dropLast_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
