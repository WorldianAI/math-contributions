/-
  AutoPrize (autoprize.org), problem linux-drivers-md-raid5-xor-parity-rmw-fsm
  Accepted 2026-12-31, proof id 60127, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findStripe_mem (k : Nat) (l : List StripeHead) (e : StripeHead) (h : findStripe k l = some e) : e ∈ l ∧ e.stripeId = k := by
  induction l <;> first | grind [findStripe] | grind (splits := 20) [findStripe, Option.isSome]
theorem findStripe_none (k : Nat) (l : List StripeHead) (h : findStripe k l = none) : ∀ e ∈ l, e.stripeId ≠ k := by
  induction l <;> first | grind [findStripe] | grind (splits := 20) [findStripe, Option.isSome]
theorem findStripe_isNone (k : Nat) (l : List StripeHead) (h : (findStripe k l).isSome = false) : findStripe k l = none := by
  induction l <;> first | grind [findStripe, Option.isSome] | grind (splits := 20) [findStripe, Option.isSome, Option.isSome]
theorem updateStripe_mem (k : Nat) (fn : StripeHead → StripeHead) (l : List StripeHead) (x : StripeHead) (h : x ∈ updateStripe k fn l) : x ∈ l ∨ ∃ e, findStripe k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findStripe, updateStripe] | grind (splits := 20) [findStripe, updateStripe, Option.isSome]
theorem updateStripe_same (k : Nat) (fn : StripeHead → StripeHead) (l : List StripeHead) (hf : ∀ e, (fn e).stripeId = e.stripeId) : findStripe k (updateStripe k fn l) = (findStripe k l).map fn := by
  induction l <;> first | grind [findStripe, updateStripe] | grind (splits := 20) [findStripe, updateStripe, Option.isSome]
theorem updateStripe_other (k j : Nat) (fn : StripeHead → StripeHead) (l : List StripeHead) (hf : ∀ e, (fn e).stripeId = e.stripeId) (h : j ≠ k) : findStripe j (updateStripe k fn l) = findStripe j l := by
  induction l <;> first | grind [findStripe, updateStripe] | grind (splits := 20) [findStripe, updateStripe, Option.isSome]
theorem updateStripe_length (k : Nat) (fn : StripeHead → StripeHead) (l : List StripeHead) : (updateStripe k fn l).length = l.length := by
  induction l <;> first | grind [updateStripe] | grind (splits := 20) [updateStripe, Option.isSome]
theorem findStripe_gs (sid : Nat) (l : List StripeHead) (x : StripeHead) (h : findStripe sid l = some x) : x ∈ l ∧ (x.stripeId == sid) := by
  induction l <;> first | grind [findStripe] | grind (splits := 20) [findStripe, Option.isSome]
theorem findStripe_gn (sid : Nat) (l : List StripeHead) (h : findStripe sid l = none) : ∀ x ∈ l, ¬(x.stripeId == sid) := by
  induction l <;> first | grind [findStripe] | grind (splits := 20) [findStripe, Option.isSome]
theorem noDupStripes_n_hh (l : List StripeHead) : (noDupStripes l) ↔ (l.map (·.stripeId)).Nodup := by
  induction l with
  | nil => simp [noDupStripes]
  | cons a0 t ih => simp only [noDupStripes, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupStripes_ap_id (a : StripeHead) (l : List StripeHead) (h : noDupStripes l) (h2 : ∀ x ∈ l, x.stripeId ≠ a.stripeId) : noDupStripes (l ++ [a]) := by
  rw [noDupStripes_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateStripe_stripeId_s_hh (sid : Nat) (f : StripeHead → StripeHead) (l : List StripeHead) (hf_f : ∀ x, (f x).stripeId = x.stripeId) : ((updateStripe sid f l).map (·.stripeId)).Sublist (l.map (·.stripeId)) := by
  induction l with
  | nil => simp [updateStripe]
  | cons a0 t ih =>
    simp only [updateStripe, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupStripes_updateStripe_id (sid : Nat) (f : StripeHead → StripeHead) (l : List StripeHead) (hf_f : ∀ x, (f x).stripeId = x.stripeId) (h : noDupStripes l) : noDupStripes (updateStripe sid f l) := by
  rw [noDupStripes_n_hh] at h ⊢; exact h.sublist (updateStripe_stripeId_s_hh sid f l hf_f)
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
theorem noDupStripes_StripeHead_stripeId_uq_hh (l : List StripeHead) (hn : noDupStripes l) (x y : StripeHead) (hx : x ∈ l) (hy : y ∈ l) (e : x.stripeId = y.stripeId) : x = y := by
  rw [noDupStripes_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateStripe_yw (sid0 : Nat) (f0 : StripeHead → StripeHead) (l : List StripeHead) (x : StripeHead) (h : x ∈ updateStripe sid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.stripeId = sid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateStripe] at h
  | cons a0 t ih => simp only [updateStripe] at h; grind
theorem updateStripe_yz_hh (sid0 : Nat) (f0 : StripeHead → StripeHead) (l : List StripeHead) (h : ∀ y ∈ l, y.stripeId ≠ sid0) : updateStripe sid0 f0 l = l := by
  induction l with
  | nil => simp [updateStripe]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateStripe, *]
theorem updateStripe_stripeId_yk_hh (sid0 : Nat) (f0 : StripeHead → StripeHead) (l : List StripeHead) (hf : ∀ y, (f0 y).stripeId = y.stripeId) (hn : (l.map (·.stripeId)).Nodup) (x : StripeHead) (h : x ∈ updateStripe sid0 f0 l) : (x ∈ l ∧ x.stripeId ≠ sid0) ∨ ∃ y ∈ l, y.stripeId = sid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateStripe] at h
  | cons a0 t ih => have hz := updateStripe_yz_hh sid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateStripe] at h; grind
theorem updateStripe_findStripe_fs (sid0 : Nat) (f0 : StripeHead → StripeHead) (l : List StripeHead) (hf : ∀ y, (f0 y).stripeId = y.stripeId) : findStripe sid0 (updateStripe sid0 f0 l) = (findStripe sid0 l).map f0 := by
  induction l with
  | nil => simp [updateStripe, findStripe]
  | cons a0 t ih => by_cases c : a0.stripeId = sid0 <;> simp [updateStripe, findStripe, c, hf, ih]
theorem updateStripe_findStripe_fo (sid0 : Nat) (f0 : StripeHead → StripeHead) (l : List StripeHead) (j : Nat) (hf : ∀ y, (f0 y).stripeId = y.stripeId) (hj : j ≠ sid0) : findStripe j (updateStripe sid0 f0 l) = findStripe j l := by
  induction l with
  | nil => simp [updateStripe, findStripe]
  | cons a0 t ih => by_cases c : a0.stripeId = sid0 <;> by_cases c2 : a0.stripeId = j <;> first | (simp [updateStripe, findStripe, c, c2, hf, ih]; done) | (simp [updateStripe, findStripe, c, c2, hf, ih] <;> simp_all; done) | grind [updateStripe, findStripe]
theorem updateStripe_noDupStripes_yi_hh (sid0 : Nat) (f0 : StripeHead → StripeHead) (l : List StripeHead) (y : StripeHead) (hn : noDupStripes l) (h : y ∈ l) : (y ∈ updateStripe sid0 f0 l ∧ y.stripeId ≠ sid0) ∨ (f0 y ∈ updateStripe sid0 f0 l ∧ y.stripeId = sid0) := by
  rw [noDupStripes_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateStripe_yz_hh sid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.stripeId = sid0
      · exact Or.inr ⟨by simp [updateStripe, c], c⟩
      · exact Or.inl ⟨by simp [updateStripe, c], c⟩
    · by_cases c : a0.stripeId = sid0
      · have e : y.stripeId ≠ sid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateStripe, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateStripe, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateStripe, c, q.1], q.2⟩
grind_pattern updateStripe_noDupStripes_yi_hh => updateStripe sid0 f0 l, y ∈ l
theorem updateStripe_noDupStripes_ye_hh (sid0 : Nat) (f0 : StripeHead → StripeHead) (l : List StripeHead) (e x : StripeHead) (hf : ∀ y, (f0 y).stripeId = y.stripeId) (hn : noDupStripes l) (hm : e ∈ l) (hk : e.stripeId = sid0) (h : x ∈ updateStripe sid0 f0 l) : (x ∈ l ∧ x.stripeId ≠ sid0) ∨ x = f0 e := by
  have q := hn; rw [noDupStripes_n_hh] at q
  rcases updateStripe_stripeId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupStripes_StripeHead_stripeId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateStripe_noDupStripes_ye_hh => x ∈ updateStripe sid0 f0 l, e ∈ l
theorem updateStripe_noDupStripes_yk (sid0 : Nat) (f0 : StripeHead → StripeHead) (l : List StripeHead) (hf : ∀ y, (f0 y).stripeId = y.stripeId) (hn : noDupStripes l) (x : StripeHead) (h : x ∈ updateStripe sid0 f0 l) : (x ∈ l ∧ x.stripeId ≠ sid0) ∨ ∃ y ∈ l, y.stripeId = sid0 ∧ x = f0 y := by
  rw [noDupStripes_n_hh] at hn; exact updateStripe_stripeId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findStripe_pk_hh (sid0 : Nat) (l : List StripeHead) (e : StripeHead) (h : findStripe sid0 l = some e) : e ∈ l ∧ (e.stripeId == sid0) := by
  induction l generalizing e with
  | nil => simp [findStripe] at h
  | cons a0 t ih => first | grind [findStripe] | (simp only [findStripe] at h; (repeat' split at h) <;> grind)
grind_pattern findStripe_pk_hh => findStripe sid0 l, some e
theorem findStripe_pk (sid0 : Nat) (l : List StripeHead) (e : StripeHead) (h : findStripe sid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findStripe] at h
  | cons a0 t ih => first | grind [findStripe] | (simp only [findStripe] at h; (repeat' split at h) <;> grind)
--auto
theorem xe (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem x1 (d : List Nat) (i : Nat) (h : i < d.length) : xorList d = xorExcept i d ^^^ d.getD i 0 := by
  induction d generalizing i with
  | nil => simp at h
  | cons a t ih => cases i with
    | zero => simp only [xorList, xorExcept, xe, List.getD_cons_zero]; exact Nat.xor_comm _ _
    | succ n => simp only [xorList, xorExcept, xe, List.getD_cons_succ]; rw [ih n (by simpa using h), Nat.xor_assoc]
theorem x2 (d : List Nat) (i v : Nat) (h : i < d.length) : xorList (setAt i v d) = xorExcept i d ^^^ v := by
  induction d generalizing i with
  | nil => simp at h
  | cons a t ih => cases i with
    | zero => simp only [setAt, xorList, xorExcept, xe]; exact Nat.xor_comm _ _
    | succ n => simp only [setAt, xorList, xorExcept, xe]; rw [ih n (by simpa using h), Nat.xor_assoc]
theorem sl (d : List Nat) (i v : Nat) : (setAt i v d).length = d.length := by
  induction d generalizing i with
  | nil => cases i <;> simp [setAt]
  | cons a t ih => cases i with
    | zero => rfl
    | succ n => simp only [setAt, List.length_cons, ih]
theorem sg (d : List Nat) (i v : Nat) (h : i < d.length) : (setAt i v d).getD i 0 = v := by
  induction d generalizing i with
  | nil => simp at h
  | cons a t ih => cases i with
    | zero => rfl
    | succ n => simp only [setAt, List.getD_cons_succ]; exact ih n (by simpa using h)
theorem rc (d : List Nat) (i : Nat) (h : i < d.length) : reconstructDisk d (xorList d) i = d.getD i 0 := by
  simp only [reconstructDisk, xe]; rw [x1 d i h, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem wp (d : List Nat) (i v : Nat) (h : i < d.length) : Nat.xor (Nat.xor (xorList d) (d.getD i 0)) v = xorList (setAt i v d) := by
  simp only [xe]; rw [x2 d i v h, x1 d i h, Nat.xor_assoc (xorExcept i d), Nat.xor_self, Nat.xor_zero]
theorem rb (d : List Nat) (i : Nat) (h : i < d.length) : xorList d = xorList (setAt i (reconstructDisk d (xorList d) i) d) := by
  rw [rc d i h, x2 d i _ h, ← x1 d i h]
theorem fs (i : Nat) (l : List StripeHead) (c : StripeHead) (h : findStripe i l = some c) : c ∈ l := by
  induction l with
  | nil => simp [findStripe] at h
  | cons a t ih => simp only [findStripe] at h; split at h
                   · cases h; simp
                   · simp [ih h]
theorem us (i : Nat) (f : StripeHead → StripeHead) (l : List StripeHead) (c : StripeHead) (h : findStripe i l = some c) (x : StripeHead) (hx : x ∈ updateStripe i f l) : x = f c ∨ x ∈ l := by
  induction l with
  | nil => simp [updateStripe] at hx
  | cons a t ih => simp only [findStripe] at h; simp only [updateStripe] at hx; split at h
                   · rename_i d; rw [if_pos d] at hx; cases h; rcases List.mem_cons.1 hx with g | g
                     · exact Or.inl g
                     · exact Or.inr (by simp [g])
                   · rename_i d; rw [if_neg d] at hx; rcases List.mem_cons.1 hx with g | g
                     · exact Or.inr (by simp [g])
                     · rcases ih h g with q | q
                       · exact Or.inl q
                       · exact Or.inr (by simp [q])
theorem uf (i : Nat) (f : StripeHead → StripeHead) (hf : ∀ x, (f x).stripeId = x.stripeId) (l : List StripeHead) (c : StripeHead) (h : findStripe i l = some c) : findStripe i (updateStripe i f l) = some (f c) := by
  induction l with
  | nil => simp [findStripe] at h
  | cons a t ih => simp only [findStripe] at h; simp only [updateStripe]; split at h
                   · rename_i d; cases h; rw [if_pos d]; simp only [findStripe, hf]; rw [if_pos d]
                   · rename_i d; rw [if_neg d]; simp only [findStripe]; rw [if_neg d]; exact ih h
--nohint xe
--nohint x1
--nohint x2
--nohint sl
--nohint sg
--nohint rc
--nohint wp
--nohint rb
--nohint fs
--nohint us
--nohint uf

set_option maxHeartbeats 0 in
theorem step_ok (s : Raid5State) (op : Raid5Op) (h : ValidRaid5 s) : ValidRaid5 (stepRaid5 s op) := by
  simp only [ValidRaid5] at h
  cases op <;> (try simp only [stepRaid5]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRaid5]); (repeat' apply And.intro)))
  · grind [xorList, findStripe, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_gs, findStripe_gn, findStripe_pk]
  · grind [findStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_gs, findStripe_gn, noDupStripes_ap_id, findStripe_pk]
  · grind [xorList, findStripe, findStripe_mem, findStripe_none, findStripe_isNone, findStripe_gs, findStripe_gn, findStripe_pk]
  · grind [findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]
  · grind [xorList, findStripe, updateStripe, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, findStripe_pk]
  · grind [setAt, findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]
  · intro x hx
    rename_i c e k
    have v := h.2 c (fs _ _ _ e); have k' : c.lockedBy ≠ none := by intro z; rw [z] at k; simp at k
    have w := v.2.2.2 k'
    rcases us _ _ _ _ e x hx with g | g
    · subst g; refine ⟨by simp only [sl]; exact v.1, ?_, ?_, fun z => absurd rfl z⟩
      · simp only; rw [v.2.1]; exact wp _ _ _ w.1
      · intro i z; simp only [w.2] at z; cases z
    · exact h.2 x g
  · grind [findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]
  · grind [xorList, findStripe, updateStripe, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, findStripe_pk]
  · grind [xorExcept, setAt, reconstructDisk, findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]
  · intro x hx
    rename_i j e2 k
    rename_i c e _
    have v := h.2 c (fs _ _ _ e); have w := v.2.2.1 _ e2
    have k' : c.lockedBy = none := by simpa using k
    rcases us _ _ _ _ e x hx with g | g
    · subst g; refine ⟨by simp only [sl]; exact v.1, ?_, ?_, fun z => absurd k' z⟩
      · simp only; rw [v.2.1]; exact rb _ _ w
      · intro i z; cases z
    · exact h.2 x g
theorem run_ok (ops : List Raid5Op) : ∀ s, ValidRaid5 s → ValidRaid5 (runRaid5 s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRaid5 (initRaid5 ) := by
  first | (simp [ValidRaid5, initRaid5, xorList, xorExcept, setAt, reconstructDisk, findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]; done) | grind [ValidRaid5, initRaid5, xorList, xorExcept, setAt, reconstructDisk, findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk] | (simp [ValidRaid5, initRaid5, xorList, xorExcept, setAt, reconstructDisk, findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]; omega)
theorem reach_ok  (ops : List Raid5Op) : ValidRaid5 (runRaid5 (initRaid5 ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRaid5 (initRaid5 ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRaid5, initRaid5, xorList, xorExcept, setAt, reconstructDisk, findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]; done) | grind [ValidRaid5, initRaid5, xorList, xorExcept, setAt, reconstructDisk, findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk] | (simp [ValidRaid5, initRaid5, xorList, xorExcept, setAt, reconstructDisk, findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]; omega))
  · rename_i s c i v m l
    rw [(v.2 c m).2.1]; exact rc _ _ l
  · (simp_all [xorList, xorExcept, setAt, reconstructDisk, findStripe, updateStripe, noDupStripes, initRaid5, stepRaid5, runRaid5, ValidRaid5, raid5WitnessTrace, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]; done)
  · (simp_all [xorList, xorExcept, setAt, reconstructDisk, findStripe, updateStripe, noDupStripes, initRaid5, stepRaid5, runRaid5, ValidRaid5, raid5WitnessTrace, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]; done)
  · grind [ValidRaid5, stepRaid5, xorList, xorExcept, setAt, reconstructDisk, findStripe, updateStripe, noDupStripes, findStripe_mem, findStripe_none, findStripe_isNone, updateStripe_mem, updateStripe_same, updateStripe_other, updateStripe_length, findStripe_gs, findStripe_gn, noDupStripes_ap_id, noDupStripes_updateStripe_id, updateStripe_yw, updateStripe_findStripe_fs, updateStripe_findStripe_fo, updateStripe_noDupStripes_yk, findStripe_pk]
  · rename_i s i w c v e k
    have q := v.2 c (fs _ _ _ e); have z := q.2.2.2 (by rw [k]; simp)
    simp only [stepRaid5, e, k]; rw [if_pos (by simp)]
    exact ⟨_, uf _ _ (fun _ => by rfl) _ _ e, rfl, (by (try simp only); rw [q.2.1]; exact wp _ _ _ z.1), sg _ _ _ z.1⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
