/-
  AutoPrize (autoprize.org), problem linux-bpf-token-delegation-lattice-fsm
  Accepted 2026-12-31, proof id 60186, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findToken_mem (k : Nat) (l : List TokenEntry) (e : TokenEntry) (h : findToken k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [findToken] | grind (splits := 20) [findToken, Option.isSome]
theorem findToken_none (k : Nat) (l : List TokenEntry) (h : findToken k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [findToken] | grind (splits := 20) [findToken, Option.isSome]
theorem findToken_isNone (k : Nat) (l : List TokenEntry) (h : (findToken k l).isSome = false) : findToken k l = none := by
  induction l <;> first | grind [findToken, Option.isSome] | grind (splits := 20) [findToken, Option.isSome, Option.isSome]
theorem countActive_findToken_le (k : Nat) (l : List TokenEntry) (e : TokenEntry) (h : findToken k l = some e) : ((if e.revoked then 0 else 1)) ≤ countActive l := by
  induction l <;> first | grind [findToken, countActive] | grind (splits := 20) [findToken, countActive, Option.isSome]
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem countActive_append (l m : List TokenEntry) : countActive (l ++ m) = countActive l + countActive m := by
  induction l <;> first | grind [countActive] | grind (splits := 20) [countActive, Option.isSome]
theorem revokeById_len_le (tid : Nat) (l : List TokenEntry) : (revokeById tid l).length ≤ l.length := by
  induction l <;> first | grind [revokeById] | grind (splits := 20) [revokeById, Option.isSome]
theorem revokeById_len_eq (tid : Nat) (l : List TokenEntry) : (revokeById tid l).length = l.length := by
  induction l <;> first | grind [revokeById] | grind (splits := 20) [revokeById, Option.isSome]
theorem countActive_revokeById_le (tid : Nat) (l : List TokenEntry) : countActive (revokeById tid l) ≤ countActive l := by
  induction l <;> first | grind [revokeById, countActive] | grind (splits := 20) [revokeById, countActive, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem allLtNat_cat (k : Nat) (l m : List Nat) : allLtNat k (l ++ m) ↔ allLtNat k l ∧ allLtNat k m := by
  induction l <;> first | grind [allLtNat] | grind (splits := 20) [allLtNat, Option.isSome]
theorem allLtNat_mono (k j : Nat) (l : List Nat) (h : allLtNat k l) (hj : k ≤ j) : allLtNat j l := by
  induction l <;> first | grind [allLtNat] | grind (splits := 20) [allLtNat, Option.isSome]
theorem allLtNat_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLtNat k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLtNat] | grind (splits := 20) [allLtNat, Option.isSome]
theorem allLtNat_gp (bound : Nat) (l : List Nat) : allLtNat bound l ↔ ∀ x ∈ l, (x < bound) := by
  induction l <;> first | grind [allLtNat] | grind (splits := 20) [allLtNat, Option.isSome]
theorem findToken_gs (tid : Nat) (l : List TokenEntry) (x : TokenEntry) (h : findToken tid l = some x) : x ∈ l ∧ (x.id == tid) := by
  induction l <;> first | grind [findToken] | grind (splits := 20) [findToken, Option.isSome]
theorem findToken_gn (tid : Nat) (l : List TokenEntry) (h : findToken tid l = none) : ∀ x ∈ l, ¬(x.id == tid) := by
  induction l <;> first | grind [findToken] | grind (splits := 20) [findToken, Option.isSome]
theorem allBoundedByRoot_gp (root : CapMask) (l : List TokenEntry) : allBoundedByRoot root l ↔ ∀ x ∈ l, (maskSub x.caps root) := by
  induction l <;> first | grind [allBoundedByRoot] | grind (splits := 20) [allBoundedByRoot, Option.isSome]
theorem allParentsValid_gp (all : List TokenEntry) (l : List TokenEntry) : allParentsValid all l ↔ ∀ x ∈ l, ((match x.parentId with | none => True | some pid => pid < x.id ∧ ∃ p, findToken pid all = some p ∧ maskSub x.caps p.caps)) := by
  induction l <;> first | grind [allParentsValid] | grind (splits := 20) [allParentsValid, Option.isSome]
theorem hasNat_mt (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem countActive_app_add  (l m : List TokenEntry) : countActive  (l ++ m) = countActive  l + countActive  m := by
  induction l <;> first | grind [countActive] | grind (splits := 20) [countActive, Option.isSome]
theorem hasNat_m_hh (k : Nat) (l : List Nat) : hasNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a0 t ih => simp only [hasNat]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasNat_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasNat_m_hh]
theorem tokenIds_i_hh (l : List TokenEntry) : tokenIds l = l.map (·.id) := by
  induction l <;> simp_all [tokenIds]
theorem noDupNat_tokenIds_ap_id (a : TokenEntry) (l : List TokenEntry) (h : noDupNat (tokenIds l)) (h2 : ∀ x ∈ l, x.id ≠ a.id) : noDupNat (tokenIds (l ++ [a])) := by
  rw [tokenIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem revokeById_id_s_hh (tid : Nat) (l : List TokenEntry) : ((revokeById tid l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [revokeById]
  | cons a0 t ih =>
    simp only [revokeById, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_tokenIds_revokeById_id (tid : Nat) (l : List TokenEntry) (h : noDupNat (tokenIds l)) : noDupNat (tokenIds (revokeById tid l)) := by
  rw [tokenIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (revokeById_id_s_hh tid l)
theorem countActive_findToken_fle  (k0 : Nat) (l0 : List TokenEntry) (e0 : TokenEntry) (h : findToken k0 l0 = some e0) : (if e0.revoked then 0 else 1) ≤ countActive l0 := by
  induction l0 with
  | nil => simp [findToken] at h
  | cons a0 t0 ih =>
    simp only [findToken] at h; split at h
    · cases h; simp only [countActive]; omega
    · have := ih h; simp only [countActive]; omega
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
theorem noDupNat_TokenEntry_id_uq_hh (l : List TokenEntry) (hn : noDupNat (l.map (·.id))) (x y : TokenEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [noDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupNat_TokenEntry_id_ax_hh (l : List TokenEntry) (a : TokenEntry) (hn : noDupNat (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ a.id) : noDupNat ((l ++ [a]).map (·.id)) := by
  rw [noDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem revokeById_yw (tid0 : Nat) (l : List TokenEntry) (x : TokenEntry) (h : x ∈ revokeById tid0 l) : x ∈ l ∨ ∃ y ∈ l, y.id = tid0 ∧ x = (fun w1 : TokenEntry => { w1 with revoked := true }) y := by
  induction l with
  | nil => simp [revokeById] at h
  | cons a0 t ih => simp only [revokeById] at h; grind
theorem revokeById_yz_hh (tid0 : Nat) (l : List TokenEntry) (h : ∀ y ∈ l, y.id ≠ tid0) : revokeById tid0 l = l := by
  induction l with
  | nil => simp [revokeById]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [revokeById, *]
theorem revokeById_id_yk_hh (tid0 : Nat) (l : List TokenEntry) (hf : ∀ y, ((fun w1 : TokenEntry => { w1 with revoked := true }) y).id = y.id) (hn : (l.map (·.id)).Nodup) (x : TokenEntry) (h : x ∈ revokeById tid0 l) : (x ∈ l ∧ x.id ≠ tid0) ∨ ∃ y ∈ l, y.id = tid0 ∧ x = (fun w1 : TokenEntry => { w1 with revoked := true }) y := by
  induction l with
  | nil => simp [revokeById] at h
  | cons a0 t ih => have hz := revokeById_yz_hh tid0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [revokeById] at h; grind
theorem countActive_revokeById_ym_hh  (tid0 : Nat) (l : List TokenEntry) (e : TokenEntry) (hn : (l.map (·.id)).Nodup) (hm : e ∈ l) (hk : e.id = tid0) : countActive  (revokeById tid0 l) + countActive  [e] = countActive  l + countActive  [(fun w1 : TokenEntry => { w1 with revoked := true }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := revokeById_yz_hh tid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [revokeById, countActive, w, hk]; try omega
    · have := i g; have c : ¬ (a0.id = tid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [revokeById, countActive, c] at *; omega
theorem countActive_revokeById_noDupNat_yp_hh  (tid0 : Nat) (l : List TokenEntry) (e : TokenEntry) (hn : noDupNat (l.map (·.id))) (hm : e ∈ l) (hk : e.id = tid0) : countActive  (revokeById tid0 l) + countActive  [e] = countActive  l + countActive  [(fun w1 : TokenEntry => { w1 with revoked := true }) e] := by
  rw [noDupNat_n_hh] at hn; exact countActive_revokeById_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countActive_revokeById_noDupNat_yp_hh => countActive  (revokeById tid0 l), e ∈ l
theorem revokeById_findToken_fs (tid0 : Nat) (l : List TokenEntry) (hf : ∀ y, ((fun w1 : TokenEntry => { w1 with revoked := true }) y).id = y.id) : findToken tid0 (revokeById tid0 l) = (findToken tid0 l).map (fun w1 : TokenEntry => { w1 with revoked := true }) := by
  induction l with
  | nil => simp [revokeById, findToken]
  | cons a0 t ih => by_cases c : a0.id = tid0 <;> simp [revokeById, findToken, c, hf, ih]
theorem revokeById_findToken_fo (tid0 : Nat) (l : List TokenEntry) (j : Nat) (hf : ∀ y, ((fun w1 : TokenEntry => { w1 with revoked := true }) y).id = y.id) (hj : j ≠ tid0) : findToken j (revokeById tid0 l) = findToken j l := by
  induction l with
  | nil => simp [revokeById, findToken]
  | cons a0 t ih => by_cases c : a0.id = tid0 <;> by_cases c2 : a0.id = j <;> first | (simp [revokeById, findToken, c, c2, hf, ih]; done) | (simp [revokeById, findToken, c, c2, hf, ih] <;> simp_all; done) | grind [revokeById, findToken]
theorem revokeById_noDupNat_yi_hh (tid0 : Nat) (l : List TokenEntry) (y : TokenEntry) (hn : noDupNat (l.map (·.id))) (h : y ∈ l) : (y ∈ revokeById tid0 l ∧ y.id ≠ tid0) ∨ ((fun w1 : TokenEntry => { w1 with revoked := true }) y ∈ revokeById tid0 l ∧ y.id = tid0) := by
  rw [noDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := revokeById_yz_hh tid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.id = tid0
      · exact Or.inr ⟨by simp [revokeById, c], c⟩
      · exact Or.inl ⟨by simp [revokeById, c], c⟩
    · by_cases c : a0.id = tid0
      · have e : y.id ≠ tid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [revokeById, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [revokeById, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [revokeById, c, q.1], q.2⟩
grind_pattern revokeById_noDupNat_yi_hh => revokeById tid0 l, y ∈ l
theorem revokeById_noDupNat_ye_hh (tid0 : Nat) (l : List TokenEntry) (e x : TokenEntry) (hf : ∀ y, ((fun w1 : TokenEntry => { w1 with revoked := true }) y).id = y.id) (hn : noDupNat (l.map (·.id))) (hm : e ∈ l) (hk : e.id = tid0) (h : x ∈ revokeById tid0 l) : (x ∈ l ∧ x.id ≠ tid0) ∨ x = (fun w1 : TokenEntry => { w1 with revoked := true }) e := by
  have q := hn; rw [noDupNat_n_hh] at q
  rcases revokeById_id_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupNat_TokenEntry_id_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern revokeById_noDupNat_ye_hh => x ∈ revokeById tid0 l, e ∈ l
theorem revokeById_noDupNat_yk (tid0 : Nat) (l : List TokenEntry) (hf : ∀ y, ((fun w1 : TokenEntry => { w1 with revoked := true }) y).id = y.id) (hn : noDupNat (l.map (·.id))) (x : TokenEntry) (h : x ∈ revokeById tid0 l) : (x ∈ l ∧ x.id ≠ tid0) ∨ ∃ y ∈ l, y.id = tid0 ∧ x = (fun w1 : TokenEntry => { w1 with revoked := true }) y := by
  rw [noDupNat_n_hh] at hn; exact revokeById_id_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findToken_pk_hh (tid0 : Nat) (l : List TokenEntry) (e : TokenEntry) (h : findToken tid0 l = some e) : e ∈ l ∧ (e.id == tid0) := by
  induction l generalizing e with
  | nil => simp [findToken] at h
  | cons a0 t ih => first | grind [findToken] | (simp only [findToken] at h; (repeat' split at h) <;> grind)
grind_pattern findToken_pk_hh => findToken tid0 l, some e
theorem findToken_pk (tid0 : Nat) (l : List TokenEntry) (e : TokenEntry) (h : findToken tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findToken] at h
  | cons a0 t ih => first | grind [findToken] | (simp only [findToken] at h; (repeat' split at h) <;> grind)
theorem countActive_ml_hh  (l : List TokenEntry) (e : TokenEntry) (h : e ∈ l) : countActive  [e] ≤ countActive  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countActive]; omega
                    · have := ih g; simp only [countActive] at *; omega
grind_pattern countActive_ml_hh => countActive  l, e ∈ l
theorem countActive_revokeById_lx_hh  (tid0 : Nat) (l : List TokenEntry) : countActive  (revokeById tid0 l) ≤ countActive  l := by
  induction l with
  | nil => simp [revokeById, countActive]
  | cons a0 t ih => simp only [revokeById, countActive]; (repeat' split) <;> simp_all [countActive] <;> omega
grind_pattern countActive_revokeById_lx_hh => countActive  (revokeById tid0 l)
--auto
theorem u1 (p q r : UInt64) (h : p &&& r = p) : (p &&& q) &&& r = p &&& q := by rw [UInt64.and_assoc, UInt64.and_comm q r, ← UInt64.and_assoc, h]
theorem hb (x y : UInt64) (b : Nat) (h : x &&& y = x) (g : hasBit64 x b = true) : hasBit64 y b = true := by
  simp only [hasBit64, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at g ⊢
  refine ⟨g.1, fun z => g.2 ?_⟩; rw [← h, UInt64.and_assoc, z, UInt64.and_zero]
theorem hn (n : Nat) (l : List Nat) (h : allLtNat n l) : hasNat n l = false := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [hasNat]; have := h.1; rw [if_neg (by simp only [beq_iff_eq]; omega)]; exact ih h.2
theorem lm (n : Nat) (l : List TokenEntry) (h : allLtNat n (tokenIds l)) : ∀ t ∈ l, t.id < n := by
  induction l with
  | nil => intro t m; cases m
  | cons a t ih => exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩
theorem bm (r : CapMask) (l : List TokenEntry) : allBoundedByRoot r l ↔ ∀ t ∈ l, maskSub t.caps r := by
  induction l with
  | nil => simp [allBoundedByRoot]
  | cons a t ih => simp only [allBoundedByRoot, ih, List.forall_mem_cons]
theorem fm (k : Nat) (l : List TokenEntry) (p : TokenEntry) (h : findToken k l = some p) : p ∈ l ∧ p.id = k := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findToken] at h; split at h
    · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
def PP (all : List TokenEntry) (t : TokenEntry) : Prop := ∀ k, t.parentId = some k → k < t.id ∧ ∃ p, findToken k all = some p ∧ maskSub t.caps p.caps
theorem pm (all l : List TokenEntry) : allParentsValid all l ↔ ∀ t ∈ l, PP all t := by
  induction l with
  | nil => simp [allParentsValid]
  | cons a t ih =>
    simp only [allParentsValid, ih, List.forall_mem_cons]; refine and_congr_left (fun _ => ?_); unfold PP; split
    · rename_i e; rw [e]; exact ⟨fun _ k z => (by cases z), fun _ => trivial⟩
    · rename_i k e; rw [e]; exact ⟨fun z j q => (by cases q; exact z), fun z => z k rfl⟩
theorem pc (s : TokenState) (h : ValidTokenTable s) (n : TokenEntry) (e : n.id = s.nextId) : allParentsValid (n :: s.tokens) s.tokens := by
  have q := h.2.2.2.1; rw [pm] at q ⊢; intro t m k z; obtain ⟨a, p, p1, p2⟩ := q t m k z; have := lm _ _ h.2.1 t m
  refine ⟨a, p, ?_, p2⟩; simp only [findToken]; rw [if_neg (by simp only [beq_iff_eq]; omega)]; exact p1
theorem rm (k : Nat) (l : List TokenEntry) : ∀ t ∈ revokeById k l, ∃ x ∈ l, t.id = x.id ∧ t.parentId = x.parentId ∧ t.caps = x.caps := by
  induction l with
  | nil => intro t m; cases m
  | cons a r ih =>
    intro t m; simp only [revokeById] at m; split at m <;> rcases List.mem_cons.1 m with g | g
    · subst g; exact ⟨a, by simp, rfl, rfl, rfl⟩
    · exact ⟨t, List.mem_cons_of_mem _ g, rfl, rfl, rfl⟩
    · subst g; exact ⟨t, by simp, rfl, rfl, rfl⟩
    · obtain ⟨x, x1, x2⟩ := ih t g; exact ⟨x, List.mem_cons_of_mem _ x1, x2⟩
theorem rf (k j : Nat) (l : List TokenEntry) (p : TokenEntry) (h : findToken j l = some p) : ∃ p', findToken j (revokeById k l) = some p' ∧ p'.caps = p.caps := by
  induction l with
  | nil => cases h
  | cons a r ih =>
    simp only [findToken] at h; simp only [revokeById]; split at h
    · rename_i c; cases h; split
      · exact ⟨_, if_pos c, rfl⟩
      · exact ⟨_, if_pos c, rfl⟩
    · rename_i c; split
      · exact ⟨p, by simp only [findToken]; rw [if_neg c]; exact h, rfl⟩
      · simp only [findToken]; rw [if_neg c]; exact ih h
theorem rg (k j : Nat) (n : j ≠ k) (l : List TokenEntry) : findToken j (revokeById k l) = findToken j l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [revokeById]; split
    · rename_i c; have c : a.id = k := by simpa using c
      simp only [findToken]; rw [if_neg (by simp only [beq_iff_eq]; omega), if_neg (by simp only [beq_iff_eq]; omega)]
    · simp only [findToken, ih]
theorem ri (k : Nat) (l : List TokenEntry) : tokenIds (revokeById k l) = tokenIds l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [revokeById]; split
                   · rfl
                   · simp only [tokenIds, ih]
theorem ra (k : Nat) (l : List TokenEntry) (p : TokenEntry) (h : findToken k l = some p) (q : ¬ p.revoked = true) : countActive (revokeById k l) + 1 = countActive l := by
  induction l with
  | nil => cases h
  | cons a r ih =>
    simp only [findToken] at h; simp only [revokeById]; split at h
    · rename_i c; cases h; rw [if_pos c]; simp only [countActive, if_true]; rw [if_neg q]; omega
    · rename_i c; rw [if_neg c]; simp only [countActive]; have := ih h; omega
--nohint u1
--nohint hb
--nohint hn
--nohint lm
--nohint bm
--nohint fm
--nohint PP
--nohint pm
--nohint pc
--nohint rm
--nohint rf
--nohint rg
--nohint ri
--nohint ra

set_option maxHeartbeats 0 in
theorem step_ok (s : TokenState) (op : TokenOp) (h : ValidTokenTable s) : ValidTokenTable (stepToken s op) := by
  have hv0 := h
  simp only [ValidTokenTable] at h
  cases op <;> (try simp only [stepToken]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTokenTable]); (repeat' apply And.intro)))
  · exact hn _ _ h.2.1
  · grind [noDupNat, tokenIds, noDupNat_cat, noDupNat_tokenIds_ap_id]
  · grind [maskAnd]
  · grind [allLtNat, tokenIds, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp]
  · grind [maskAnd]
  · grind [maskAnd]
  · grind [maskAnd]
  · grind [maskAnd]
  · grind [allBoundedByRoot]
  · grind [maskAnd, maskSub, findToken, findToken_mem, findToken_none, findToken_isNone, findToken_gs, findToken_gn, findToken_pk]
  · exact pc s h _ rfl
  · grind [maskAnd, countActive, countActive_append, countActive_app_add]
  · exact hn _ _ h.2.1
  · grind [noDupNat, tokenIds, findToken, findToken_mem, findToken_none, findToken_isNone, noDupNat_cat, findToken_gs, findToken_gn, noDupNat_tokenIds_ap_id, findToken_pk]
  · grind [maskAnd, findToken, findToken_mem, findToken_none, findToken_isNone, findToken_gs, findToken_gn, findToken_pk]
  · grind [allLtNat, tokenIds, findToken, findToken_mem, findToken_none, findToken_isNone, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, findToken_pk]
  · rename_i f _; exact u1 _ _ _ ((bm _ _).1 h.2.2.1 _ (fm _ _ _ f).1).1
  · rename_i f _; exact u1 _ _ _ ((bm _ _).1 h.2.2.1 _ (fm _ _ _ f).1).2.1
  · rename_i f _; exact u1 _ _ _ ((bm _ _).1 h.2.2.1 _ (fm _ _ _ f).1).2.2.1
  · rename_i f _; exact u1 _ _ _ ((bm _ _).1 h.2.2.1 _ (fm _ _ _ f).1).2.2.2
  · grind [findToken, allBoundedByRoot, findToken_mem, findToken_none, findToken_isNone, findToken_gs, findToken_gn, findToken_pk]
  · rename_i f _; have q := fm _ _ _ f; have := lm _ _ h.2.1 _ q.1; dsimp only; omega
  · grind [maskAnd, maskSub, findToken, findToken_mem, findToken_none, findToken_isNone, findToken_gs, findToken_gn, findToken_pk]
  · exact pc s h _ rfl
  · grind [maskAnd, findToken, countActive, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, countActive_append, findToken_gs, findToken_gn, countActive_app_add, countActive_findToken_fle, findToken_pk]
  · grind [noDupNat, tokenIds, findToken, revokeById, findToken_mem, findToken_none, findToken_isNone, revokeById_len_le, revokeById_len_eq, noDupNat_cat, findToken_gs, findToken_gn, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · rw [ri]; exact h.2.1
  · rw [bm]; intro t m; obtain ⟨x, x1, _, _, x4⟩ := rm _ _ t m; rw [x4]; exact (bm _ _).1 h.2.2.1 x x1
  · rw [pm]; intro t m j z; obtain ⟨x, x1, x2, x3, x4⟩ := rm _ _ t m; rw [x3] at z; obtain ⟨a, p, p1, p2⟩ := (pm _ _).1 h.2.2.2.1 x x1 j z
    obtain ⟨p', q1, q2⟩ := rf _ _ _ _ p1; rw [x2, x4]; exact ⟨a, p', q1, by rw [q2]; exact p2⟩
  · rename_i f c; have := ra _ _ _ f c; have := h.2.2.2.2; omega
theorem run_ok (ops : List TokenOp) : ∀ s, ValidTokenTable s → ValidTokenTable (runToken s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (root : CapMask) : ValidTokenTable (initToken root) := by
  first | (simp [ValidTokenTable, initToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; done) | grind [ValidTokenTable, initToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk] | (simp [ValidTokenTable, initToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; omega)
theorem reach_ok (root : CapMask) (ops : List TokenOp) : ValidTokenTable (runToken (initToken root) ops) := run_ok ops _ (init_ok root)
grind_pattern reach_ok => runToken (initToken root) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (simp_all [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, initToken, stepToken, runToken, tokenAllows, ValidTokenTable, wRootCaps, wReq1, wReq2, tokenWitnessOps, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; done)
  · (simp_all [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, initToken, stepToken, runToken, tokenAllows, ValidTokenTable, wRootCaps, wReq1, wReq2, tokenWitnessOps, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; done)
  · (simp_all [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, initToken, stepToken, runToken, tokenAllows, ValidTokenTable, wRootCaps, wReq1, wReq2, tokenWitnessOps, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; done)
  · (simp_all [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, initToken, stepToken, runToken, tokenAllows, ValidTokenTable, wRootCaps, wReq1, wReq2, tokenWitnessOps, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; done)
  · rename_i a b h g; cases a; cases b; simp only [maskSub] at h g; simp only [CapMask.mk.injEq]
    exact ⟨by rw [← h.1, UInt64.and_comm, g.1], by rw [← h.2.1, UInt64.and_comm, g.2.1], by rw [← h.2.2.1, UInt64.and_comm, g.2.2.1], by rw [← h.2.2.2, UInt64.and_comm, g.2.2.2]⟩
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · grind [ValidTokenTable, stepToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]
  · (with_reducible apply run_ok; first | (simp [ValidTokenTable, initToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; done) | grind [ValidTokenTable, initToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk] | (simp [ValidTokenTable, initToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; omega))
  · rename_i s k t _ _ _ _ h f q; have m := (bm _ _).1 h.2.2.1 _ (fm _ _ _ f).1; simp only [tokenAllows, allowsCap, Bool.and_eq_true] at q ⊢
    exact ⟨⟨⟨hb _ _ _ m.1 q.2.1.1.1, hb _ _ _ m.2.1 q.2.1.1.2⟩, hb _ _ _ m.2.2.1 q.2.1.2⟩, hb _ _ _ m.2.2.2 q.2.2⟩
  · (simp_all [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, initToken, stepToken, runToken, tokenAllows, ValidTokenTable, wRootCaps, wReq1, wReq2, tokenWitnessOps, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; done)
  · simp only [stepToken]; split
    · rfl
    · split
      · rfl
      · exact rg _ _ (by assumption) _
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepToken]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepToken]) <;> (repeat' split) <;> first | rfl | grind [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepToken]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepToken]) <;> (repeat' split) <;> first | rfl | grind [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepToken]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepToken]) <;> (repeat' split) <;> first | rfl | grind [maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]))
  · (with_reducible apply run_ok; first | (simp [ValidTokenTable, initToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; done) | grind [ValidTokenTable, initToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk] | (simp [ValidTokenTable, initToken, maskAnd, maskSub, hasBit64, allowsCap, hasNat, noDupNat, allLtNat, tokenIds, findToken, revokeById, countActive, allBoundedByRoot, allParentsValid, tokenAllows, wRootCaps, wReq1, wReq2, findToken_mem, findToken_none, findToken_isNone, countActive_findToken_le, hasNat_iff, hasNat_f, hasNat_app, countActive_append, revokeById_len_le, revokeById_len_eq, countActive_revokeById_le, noDupNat_cat, allLtNat_cat, allLtNat_mono, allLtNat_lt, allLtNat_gp, findToken_gs, findToken_gn, allBoundedByRoot_gp, allParentsValid_gp, hasNat_mt, hasNat_app_or, countActive_app_add, noDupNat_tokenIds_ap_id, noDupNat_tokenIds_revokeById_id, countActive_findToken_fle, revokeById_yw, revokeById_findToken_fs, revokeById_findToken_fo, revokeById_noDupNat_yk, findToken_pk]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
