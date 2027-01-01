/-
  AutoPrize (autoprize.org), problem linux-drivers-dmabuf-fence-order-chain-dag-fsm
  Accepted 2026-12-31, proof id 60173, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFence_mem (k : Nat) (l : List DmaFence) (e : DmaFence) (h : findFence k l = some e) : e ∈ l ∧ e.fid = k := by
  induction l <;> first | grind [findFence] | grind (splits := 20) [findFence, Option.isSome]
theorem findFence_none (k : Nat) (l : List DmaFence) (h : findFence k l = none) : ∀ e ∈ l, e.fid ≠ k := by
  induction l <;> first | grind [findFence] | grind (splits := 20) [findFence, Option.isSome]
theorem findFence_isNone (k : Nat) (l : List DmaFence) (h : (findFence k l).isSome = false) : findFence k l = none := by
  induction l <;> first | grind [findFence, Option.isSome] | grind (splits := 20) [findFence, Option.isSome, Option.isSome]
theorem updateFence_mem (k : Nat) (fn : DmaFence → DmaFence) (l : List DmaFence) (x : DmaFence) (h : x ∈ updateFence k fn l) : x ∈ l ∨ ∃ e, findFence k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFence, updateFence] | grind (splits := 20) [findFence, updateFence, Option.isSome]
theorem updateFence_same (k : Nat) (fn : DmaFence → DmaFence) (l : List DmaFence) (hf : ∀ e, (fn e).fid = e.fid) : findFence k (updateFence k fn l) = (findFence k l).map fn := by
  induction l <;> first | grind [findFence, updateFence] | grind (splits := 20) [findFence, updateFence, Option.isSome]
theorem updateFence_other (k j : Nat) (fn : DmaFence → DmaFence) (l : List DmaFence) (hf : ∀ e, (fn e).fid = e.fid) (h : j ≠ k) : findFence j (updateFence k fn l) = findFence j l := by
  induction l <;> first | grind [findFence, updateFence] | grind (splits := 20) [findFence, updateFence, Option.isSome]
theorem countSignaled_updateFence (k : Nat) (fn : DmaFence → DmaFence) (l : List DmaFence) (e : DmaFence) (h : findFence k l = some e) : countSignaled (updateFence k fn l) + ((if e.status == .signaled then 1 else 0)) = countSignaled l + ((if (fn e).status == .signaled then 1 else 0)) := by
  induction l <;> first | grind [findFence, updateFence, countSignaled] | grind (splits := 20) [findFence, updateFence, countSignaled, Option.isSome]
theorem countSignaled_findFence_le (k : Nat) (l : List DmaFence) (e : DmaFence) (h : findFence k l = some e) : ((if e.status == .signaled then 1 else 0)) ≤ countSignaled l := by
  induction l <;> first | grind [findFence, countSignaled] | grind (splits := 20) [findFence, countSignaled, Option.isSome]
theorem updateFence_length (k : Nat) (fn : DmaFence → DmaFence) (l : List DmaFence) : (updateFence k fn l).length = l.length := by
  induction l <;> first | grind [updateFence] | grind (splits := 20) [updateFence, Option.isSome]
theorem countSignaled_append (l m : List DmaFence) : countSignaled (l ++ m) = countSignaled l + countSignaled m := by
  induction l <;> first | grind [countSignaled] | grind (splits := 20) [countSignaled, Option.isSome]
theorem findFence_gs (fid : Nat) (l : List DmaFence) (x : DmaFence) (h : findFence fid l = some x) : x ∈ l ∧ (x.fid == fid) := by
  induction l <;> first | grind [findFence] | grind (splits := 20) [findFence, Option.isSome]
theorem findFence_gn (fid : Nat) (l : List DmaFence) (h : findFence fid l = none) : ∀ x ∈ l, ¬(x.fid == fid) := by
  induction l <;> first | grind [findFence] | grind (splits := 20) [findFence, Option.isSome]
theorem countSignaled_app_add  (l m : List DmaFence) : countSignaled  (l ++ m) = countSignaled  l + countSignaled  m := by
  induction l <;> first | grind [countSignaled] | grind (splits := 20) [countSignaled, Option.isSome]
theorem noDupFid_n_hh (l : List DmaFence) : (noDupFid l) ↔ (l.map (·.fid)).Nodup := by
  induction l with
  | nil => simp [noDupFid]
  | cons a0 t ih => simp only [noDupFid, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupFid_ap_id (a : DmaFence) (l : List DmaFence) (h : noDupFid l) (h2 : ∀ x ∈ l, x.fid ≠ a.fid) : noDupFid (l ++ [a]) := by
  rw [noDupFid_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateFence_fid_s_hh (fid : Nat) (f : DmaFence → DmaFence) (l : List DmaFence) (hf_f : ∀ x, (f x).fid = x.fid) : ((updateFence fid f l).map (·.fid)).Sublist (l.map (·.fid)) := by
  induction l with
  | nil => simp [updateFence]
  | cons a0 t ih =>
    simp only [updateFence, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupFid_updateFence_id (fid : Nat) (f : DmaFence → DmaFence) (l : List DmaFence) (hf_f : ∀ x, (f x).fid = x.fid) (h : noDupFid l) : noDupFid (updateFence fid f l) := by
  rw [noDupFid_n_hh] at h ⊢; exact h.sublist (updateFence_fid_s_hh fid f l hf_f)
theorem countSignaled_findFence_fle  (k0 : Nat) (l0 : List DmaFence) (e0 : DmaFence) (h : findFence k0 l0 = some e0) : (if e0.status == .signaled then 1 else 0) ≤ countSignaled l0 := by
  induction l0 with
  | nil => simp [findFence] at h
  | cons a0 t0 ih =>
    simp only [findFence] at h; split at h
    · cases h; simp only [countSignaled]; omega
    · have := ih h; simp only [countSignaled]; omega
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
theorem noDupFid_DmaFence_fid_uq_hh (l : List DmaFence) (hn : noDupFid l) (x y : DmaFence) (hx : x ∈ l) (hy : y ∈ l) (e : x.fid = y.fid) : x = y := by
  rw [noDupFid_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateFence_yw (fid0 : Nat) (f0 : DmaFence → DmaFence) (l : List DmaFence) (x : DmaFence) (h : x ∈ updateFence fid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.fid = fid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateFence] at h
  | cons a0 t ih => simp only [updateFence] at h; grind
theorem updateFence_yz_hh (fid0 : Nat) (f0 : DmaFence → DmaFence) (l : List DmaFence) (h : ∀ y ∈ l, y.fid ≠ fid0) : updateFence fid0 f0 l = l := by
  induction l with
  | nil => simp [updateFence]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateFence, *]
theorem updateFence_fid_yk_hh (fid0 : Nat) (f0 : DmaFence → DmaFence) (l : List DmaFence) (hf : ∀ y, (f0 y).fid = y.fid) (hn : (l.map (·.fid)).Nodup) (x : DmaFence) (h : x ∈ updateFence fid0 f0 l) : (x ∈ l ∧ x.fid ≠ fid0) ∨ ∃ y ∈ l, y.fid = fid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateFence] at h
  | cons a0 t ih => have hz := updateFence_yz_hh fid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateFence] at h; grind
theorem countSignaled_updateFence_ym_hh  (fid0 : Nat) (f0 : DmaFence → DmaFence) (l : List DmaFence) (e : DmaFence) (hn : (l.map (·.fid)).Nodup) (hm : e ∈ l) (hk : e.fid = fid0) : countSignaled  (updateFence fid0 f0 l) + countSignaled  [e] = countSignaled  l + countSignaled  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateFence_yz_hh fid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateFence, countSignaled, w, hk]; try omega
    · have := i g; have c : ¬ (a0.fid = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateFence, countSignaled, c] at *; omega
theorem countSignaled_updateFence_noDupFid_yp_hh  (fid0 : Nat) (f0 : DmaFence → DmaFence) (l : List DmaFence) (e : DmaFence) (hn : noDupFid l) (hm : e ∈ l) (hk : e.fid = fid0) : countSignaled  (updateFence fid0 f0 l) + countSignaled  [e] = countSignaled  l + countSignaled  [f0 e] := by
  rw [noDupFid_n_hh] at hn; exact countSignaled_updateFence_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countSignaled_updateFence_noDupFid_yp_hh => countSignaled  (updateFence fid0 f0 l), e ∈ l
theorem updateFence_findFence_fs (fid0 : Nat) (f0 : DmaFence → DmaFence) (l : List DmaFence) (hf : ∀ y, (f0 y).fid = y.fid) : findFence fid0 (updateFence fid0 f0 l) = (findFence fid0 l).map f0 := by
  induction l with
  | nil => simp [updateFence, findFence]
  | cons a0 t ih => by_cases c : a0.fid = fid0 <;> simp [updateFence, findFence, c, hf, ih]
theorem updateFence_findFence_fo (fid0 : Nat) (f0 : DmaFence → DmaFence) (l : List DmaFence) (j : Nat) (hf : ∀ y, (f0 y).fid = y.fid) (hj : j ≠ fid0) : findFence j (updateFence fid0 f0 l) = findFence j l := by
  induction l with
  | nil => simp [updateFence, findFence]
  | cons a0 t ih => by_cases c : a0.fid = fid0 <;> by_cases c2 : a0.fid = j <;> first | (simp [updateFence, findFence, c, c2, hf, ih]; done) | (simp [updateFence, findFence, c, c2, hf, ih] <;> simp_all; done) | grind [updateFence, findFence]
theorem updateFence_noDupFid_yi_hh (fid0 : Nat) (f0 : DmaFence → DmaFence) (l : List DmaFence) (y : DmaFence) (hn : noDupFid l) (h : y ∈ l) : (y ∈ updateFence fid0 f0 l ∧ y.fid ≠ fid0) ∨ (f0 y ∈ updateFence fid0 f0 l ∧ y.fid = fid0) := by
  rw [noDupFid_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateFence_yz_hh fid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.fid = fid0
      · exact Or.inr ⟨by simp [updateFence, c], c⟩
      · exact Or.inl ⟨by simp [updateFence, c], c⟩
    · by_cases c : a0.fid = fid0
      · have e : y.fid ≠ fid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateFence, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateFence, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateFence, c, q.1], q.2⟩
grind_pattern updateFence_noDupFid_yi_hh => updateFence fid0 f0 l, y ∈ l
theorem updateFence_noDupFid_ye_hh (fid0 : Nat) (f0 : DmaFence → DmaFence) (l : List DmaFence) (e x : DmaFence) (hf : ∀ y, (f0 y).fid = y.fid) (hn : noDupFid l) (hm : e ∈ l) (hk : e.fid = fid0) (h : x ∈ updateFence fid0 f0 l) : (x ∈ l ∧ x.fid ≠ fid0) ∨ x = f0 e := by
  have q := hn; rw [noDupFid_n_hh] at q
  rcases updateFence_fid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupFid_DmaFence_fid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateFence_noDupFid_ye_hh => x ∈ updateFence fid0 f0 l, e ∈ l
theorem updateFence_noDupFid_yk (fid0 : Nat) (f0 : DmaFence → DmaFence) (l : List DmaFence) (hf : ∀ y, (f0 y).fid = y.fid) (hn : noDupFid l) (x : DmaFence) (h : x ∈ updateFence fid0 f0 l) : (x ∈ l ∧ x.fid ≠ fid0) ∨ ∃ y ∈ l, y.fid = fid0 ∧ x = f0 y := by
  rw [noDupFid_n_hh] at hn; exact updateFence_fid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findFence_pk_hh (fid0 : Nat) (l : List DmaFence) (e : DmaFence) (h : findFence fid0 l = some e) : e ∈ l ∧ (e.fid == fid0) := by
  induction l generalizing e with
  | nil => simp [findFence] at h
  | cons a0 t ih => first | grind [findFence] | (simp only [findFence] at h; (repeat' split at h) <;> grind)
grind_pattern findFence_pk_hh => findFence fid0 l, some e
theorem findFence_pk (fid0 : Nat) (l : List DmaFence) (e : DmaFence) (h : findFence fid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findFence] at h
  | cons a0 t ih => first | grind [findFence] | (simp only [findFence] at h; (repeat' split at h) <;> grind)
theorem countSignaled_ml_hh  (l : List DmaFence) (e : DmaFence) (h : e ∈ l) : countSignaled  [e] ≤ countSignaled  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countSignaled]; omega
                    · have := ih g; simp only [countSignaled] at *; omega
grind_pattern countSignaled_ml_hh => countSignaled  l, e ∈ l
--auto
def ky (f : DmaFence) : Nat × Option Nat := (f.fid, f.prevChainFid)
def C4 (l : List DmaFence) : Prop := ∀ f p, f ∈ l → f.prevChainFid = some p → p < f.fid ∧ ∃ pf, pf ∈ l ∧ pf.fid = p
def D4 (k : List (Nat × Option Nat)) : Prop := ∀ f p, f ∈ k → f.2 = some p → p < f.1 ∧ ∃ g, g ∈ k ∧ g.1 = p
theorem cd4 (l : List DmaFence) : C4 l ↔ D4 (l.map ky) := by
  constructor
  · intro h f p m e; obtain ⟨x, x1, x2⟩ := List.mem_map.1 m; subst x2; obtain ⟨a, g, g1, g2⟩ := h x p x1 e; exact ⟨a, ky g, List.mem_map.2 ⟨g, g1, rfl⟩, g2⟩
  · intro h f p m e; obtain ⟨a, g, g1, g2⟩ := h (ky f) p (List.mem_map.2 ⟨f, m, rfl⟩) e; obtain ⟨x, x1, x2⟩ := List.mem_map.1 g1; subst x2; exact ⟨a, x, x1, g2⟩
theorem c4k (l m : List DmaFence) (e : m.map ky = l.map ky) (h : C4 l) : C4 m := (cd4 _).2 (by rw [e]; exact (cd4 _).1 h)
theorem ndk (l : List DmaFence) : noDupFid l ↔ ((l.map ky).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [noDupFid]
  | cons a t ih =>
    simp only [noDupFid, List.map_cons, List.nodup_cons, ← ih]; refine and_congr_left (fun _ => ⟨fun h m => ?_, fun h x hx e => h ?_⟩)
    · obtain ⟨k, k1, k2⟩ := List.mem_map.1 m; obtain ⟨x, x1, x2⟩ := List.mem_map.1 k1; subst x2; exact h x x1 k2
    · exact List.mem_map.2 ⟨ky x, List.mem_map.2 ⟨x, hx, rfl⟩, e⟩
theorem uk (k : Nat) (g : DmaFence → DmaFence) (hg : ∀ f, ky (g f) = ky f) (l : List DmaFence) : (updateFence k g l).map ky = l.map ky := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateFence]; split <;> simp only [List.map_cons, hg, ih]
theorem mk' (g : DmaFence → DmaFence) (hg : ∀ f, ky (g f) = ky f) (l : List DmaFence) : (l.map g).map ky = l.map ky := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, hg, ih]
theorem ff (k : Nat) (l : List DmaFence) (h : ∃ f, f ∈ l ∧ f.fid = k) : ∃ f, findFence k l = some f ∧ f ∈ l ∧ f.fid = k := by
  induction l with
  | nil => obtain ⟨f, f1, _⟩ := h; cases f1
  | cons a t ih =>
    simp only [findFence]; by_cases c : a.fid = k
    · rw [if_pos (by simpa using c)]; exact ⟨a, rfl, by simp, c⟩
    · rw [if_neg (by simpa using c)]; obtain ⟨f, f1, f2⟩ := h; rcases List.mem_cons.1 f1 with g | g
      · rw [g] at f2; exact absurd f2 c
      · obtain ⟨p, p1, p2, p3⟩ := ih ⟨f, g, f2⟩; exact ⟨p, p1, List.mem_cons_of_mem _ p2, p3⟩
theorem fm (k : Nat) (l : List DmaFence) (p : DmaFence) (h : findFence k l = some p) : p ∈ l ∧ p.fid = k := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findFence] at h; split at h
    · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
def cn (k : Nat) : List DmaFence → Nat
  | [] => 0
  | f :: t => (if f.fid < k then 1 else 0) + cn k t
theorem cl (k : Nat) (l : List DmaFence) : cn k l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => simp only [cn, List.length_cons]; split <;> omega
theorem cm (j k : Nat) (h : j < k) (l : List DmaFence) : cn j l ≤ cn k l ∧ ((∃ f, f ∈ l ∧ f.fid = j) → cn j l + 1 ≤ cn k l) := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, fun ⟨f, f1, _⟩ => (by cases f1)⟩
  | cons a t ih =>
    simp only [cn]; refine ⟨?_, fun ⟨f, f1, f2⟩ => ?_⟩
    · have := ih.1; split <;> split <;> omega
    · rcases List.mem_cons.1 f1 with g | g
      · rw [g] at f2; have := ih.1; split <;> split <;> omega
      · have := ih.2 ⟨f, g, f2⟩; split <;> split <;> omega
theorem wk (l : List DmaFence) (h : C4 l) : ∀ n k, (∃ f, f ∈ l ∧ f.fid = k) → cn k l < n → chainWalkTerminates l n k := by
  intro n; induction n with
  | zero => intro k _ c; omega
  | succ n ih =>
    intro k m c; obtain ⟨f, f1, f2, f3⟩ := ff k l m; simp only [chainWalkTerminates, f1]; cases e : f.prevChainFid with
    | none => trivial
    | some p => obtain ⟨a, b⟩ := h f p f2 e; rw [f3] at a; have := (cm p k a l).2 b; exact ih p b (by omega)
theorem wl (l : List DmaFence) (h : C4 l) : ∀ f, f ∈ l → chainWalkTerminates l (l.length + 1) f.fid := fun f m => wk l h _ _ ⟨f, m, rfl⟩ (Nat.lt_succ_of_le (cl _ _))
theorem rch (l : List DmaFence) (h : C4 l) (t : Nat) : ∀ n k, k < t → chainReachable l n k t = false := by
  intro n; induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k c; simp only [chainReachable]; rw [if_neg (by simp; omega)]; cases e : findFence k l with
    | none => rfl
    | some f => dsimp only; have m := fm _ _ _ e; cases q : f.prevChainFid with
      | none => rfl
      | some p => have := (h f p m.1 q).1; exact ih p (by omega)
theorem mx (c : Nat) (l : List DmaFence) : ∀ f ∈ l, f.ctxId = c → ∃ m, maxCtxSeqno c l = some m ∧ f.seqno ≤ m := by
  induction l with
  | nil => intro f h; cases h
  | cons a t ih =>
    intro f h e; simp only [maxCtxSeqno]; rcases List.mem_cons.1 h with g | g
    · rw [← g, if_pos (by simpa using e)]; refine ⟨_, rfl, ?_⟩; split
      · exact Nat.le_refl _
      · exact Nat.le_max_left _ _
    · obtain ⟨m, m1, m2⟩ := ih f g e; rw [m1]; split
      · exact ⟨_, rfl, Nat.le_trans m2 (Nat.le_max_right _ _)⟩
      · exact ⟨m, rfl, m2⟩
theorem fr (c q : Nat) (l : List DmaFence) (h : seqnoStrictlyFresh c q l = true) : ∀ f ∈ l, f.ctxId = c → f.seqno < q := by
  intro f m e; obtain ⟨x, x1, x2⟩ := mx c l f m e; simp only [seqnoStrictlyFresh, x1, decide_eq_true_eq] at h; omega
theorem c3 (s : FenceState) (h : ValidFenceState s) (n : DmaFence) (fre : seqnoStrictlyFresh n.ctxId n.seqno s.fences = true) : ∀ f1 f2, f1 ∈ n :: s.fences → f2 ∈ n :: s.fences → f1.ctxId = f2.ctxId → f1.seqno = f2.seqno → f1.fid = f2.fid := by
  intro a b ha hb e1 e2; rcases List.mem_cons.1 ha with g | g <;> rcases List.mem_cons.1 hb with k | k
  · rw [g, k]
  · rw [g] at e1 e2; have := fr _ _ _ fre b k e1.symm; omega
  · rw [k] at e1 e2; have := fr _ _ _ fre a g e1; omega
  · exact h.2.2.1 a b g k e1 e2
theorem cc (s : FenceState) (h : ValidFenceState s) (n : DmaFence) (hn : ∀ p, n.prevChainFid = some p → p < n.fid ∧ ∃ x, x ∈ s.fences ∧ x.fid = p) : C4 (n :: s.fences) := by
  intro f p m e; rcases List.mem_cons.1 m with g | g
  · rw [g] at e ⊢; obtain ⟨a, x, x1, x2⟩ := hn p e; exact ⟨a, x, List.mem_cons_of_mem _ x1, x2⟩
  · obtain ⟨a, x, x1, x2⟩ := h.2.2.2.1 f p g e; exact ⟨a, x, List.mem_cons_of_mem _ x1, x2⟩
theorem pv (s : FenceState) (h : ValidFenceState s) (c q k : Nat) (e : (seqnoStrictlyFresh c q s.fences && findFence k s.fences != none) = true) : k < s.nextFid ∧ ∃ x, x ∈ s.fences ∧ x.fid = k := by
  simp only [Bool.and_eq_true] at e; cases z : findFence k s.fences with
  | none => rw [z] at e; exact absurd e.2 (by decide)
  | some x => have m := fm _ _ _ z; exact ⟨m.2 ▸ h.2.1 x m.1, x, m⟩
def gc (c m : Nat) (f : DmaFence) : DmaFence := if f.ctxId == c && f.seqno ≤ m && f.status == .unsignaled then { f with status := .signaled } else f
theorem gk (c m : Nat) (f : DmaFence) : ky (gc c m f) = ky f := by unfold gc; split <;> rfl
theorem gf (c m : Nat) (l : List DmaFence) : ∀ a, a + countSignaled l + (l.foldl (fun acc f => if f.ctxId == c && f.seqno ≤ m && f.status == .unsignaled then acc + 1 else acc) 0) = a + countSignaled (l.map (gc c m)) ∧ l.foldl (fun acc f => if f.ctxId == c && f.seqno ≤ m && f.status == .unsignaled then acc + 1 else acc) a = a + l.foldl (fun acc f => if f.ctxId == c && f.seqno ≤ m && f.status == .unsignaled then acc + 1 else acc) 0 := by
  induction l with
  | nil => intro a; exact ⟨rfl, rfl⟩
  | cons f t ih =>
    intro a; simp only [List.foldl_cons, List.map_cons, countSignaled]; by_cases z : (f.ctxId == c && decide (f.seqno ≤ m) && f.status == .unsignaled) = true
    · have e : gc c m f = { f with status := .signaled } := if_pos z
      have e2 : (f.status == FenceStatus.signaled) = false := by simp only [Bool.and_eq_true] at z; cases q : f.status <;> rw [q] at z <;> first | rfl | exact absurd z.2 (by decide)
      have e3 : (FenceStatus.signaled == FenceStatus.signaled) = true := rfl
      rw [e, if_pos z, if_pos z, e2]; simp only [e3, if_true, Bool.false_eq_true, if_false]; have i1 := (ih a).1; have i2 := (ih (a + 1)).2; have i3 := (ih (0 + 1)).2; omega
    · have e : gc c m f = f := if_neg z
      rw [e, if_neg z, if_neg z]; have i1 := (ih a).1; have i2 := (ih a).2; omega
theorem fg (g : DmaFence → DmaFence) (hg : ∀ f, ky (g f) = ky f) (k : Nat) (l : List DmaFence) : findFence k (l.map g) = (findFence k l).map g := by
  induction l with
  | nil => rfl
  | cons a t ih => have e : (g a).fid = a.fid := congrArg Prod.fst (hg a)
                   simp only [List.map_cons, findFence, e, ih]; split <;> rfl
theorem fu (j k : Nat) (n : k ≠ j) (g : DmaFence → DmaFence) (hg : ∀ f, ky (g f) = ky f) (l : List DmaFence) : findFence k (updateFence j g l) = findFence k l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have e : (g a).fid = a.fid := congrArg Prod.fst (hg a)
    simp only [updateFence]; split
    · rename_i c; simp only [findFence, e]; have c : a.fid = j := by simpa using c
      rw [if_neg (by simp; omega), if_neg (by simp; omega)]
    · simp only [findFence, ih]
theorem st (s : FenceState) (h : ValidFenceState s) (op : FenceOp) (k : Nat) (f : DmaFence) (e : findFence k s.fences = some f) (sg : f.status = .signaled) : findFence k (stepFence s op).fences = some f := by
  have m := fm _ _ _ e; have lt := h.2.1 f m.1; rw [m.2] at lt
  have q : (FenceStatus.signaled == FenceStatus.unsignaled) = false := rfl
  cases op with
  | createFence c q => simp only [stepFence]; split
                       · simp only [findFence]; rw [if_neg (by simp; omega)]; exact e
                       · exact e
  | createChainNode c q p => simp only [stepFence]; split
                             · simp only [findFence]; rw [if_neg (by simp; omega)]; exact e
                             · exact e
  | signalFence j err =>
    simp only [stepFence]; split
    · rename_i x hx; split
      · rename_i u; by_cases z : k = j
        · rw [← z, e] at hx; cases hx; rw [sg, q] at u; cases u
        · dsimp only; exact (fu j k z _ (by intro f; rfl) _).trans e
      · exact e
    · exact e
  | signalContextUpTo c x =>
    show findFence k (s.fences.map (gc c x)) = some f; rw [fg _ (gk c x), e]; show some (gc c x f) = some f
    rw [show gc c x f = f from if_neg (by rw [sg, q, Bool.and_false]; exact Bool.false_ne_true)]
--nohint ky
--nohint C4
--nohint D4
--nohint cd4
--nohint c4k
--nohint ndk
--nohint uk
--nohint mk
--nohint ff
--nohint fm
--nohint cn
--nohint cl
--nohint cm
--nohint wk
--nohint wl
--nohint rch
--nohint mx
--nohint fr
--nohint c3
--nohint cc
--nohint pv
--nohint gc
--nohint gk
--nohint gf
--nohint fg
--nohint fu
--nohint st

set_option maxHeartbeats 0 in
theorem step_ok (s : FenceState) (op : FenceOp) (h : ValidFenceState s) : ValidFenceState (stepFence s op) := by
  have hv0 := h
  simp only [ValidFenceState] at h
  cases op <;> (try simp only [stepFence]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFenceState]); (repeat' apply And.intro)))
  · grind [maxCtxSeqno, seqnoStrictlyFresh]
  · grind [noDupFid, maxCtxSeqno, seqnoStrictlyFresh, noDupFid_ap_id]
  · grind [maxCtxSeqno, seqnoStrictlyFresh]
  · exact c3 s h ⟨_, _, _, _, _, _⟩ (by assumption)
  · grind [maxCtxSeqno, seqnoStrictlyFresh]
  · exact wl _ (cc s h _ (fun p e => (by cases e)))
  · grind [maxCtxSeqno, seqnoStrictlyFresh]
  · grind [maxCtxSeqno, seqnoStrictlyFresh, countSignaled, countSignaled_append, countSignaled_app_add]
  · grind [findFence, maxCtxSeqno, seqnoStrictlyFresh, findFence_mem, findFence_none, findFence_isNone, findFence_gs, findFence_gn, findFence_pk]
  · grind [findFence, noDupFid, maxCtxSeqno, seqnoStrictlyFresh, findFence_mem, findFence_none, findFence_isNone, findFence_gs, findFence_gn, noDupFid_ap_id, findFence_pk]
  · grind [findFence, maxCtxSeqno, seqnoStrictlyFresh, findFence_mem, findFence_none, findFence_isNone, findFence_gs, findFence_gn, findFence_pk]
  · rename_i e; exact c3 s h ⟨_, _, _, _, _, _⟩ (Bool.and_eq_true _ _ ▸ e).1
  · rename_i e; exact cc s h _ (fun p q => (by cases q; exact pv s h _ _ _ e))
  · rename_i e; exact wl _ (cc s h _ (fun p q => (by cases q; exact pv s h _ _ _ e)))
  · grind [findFence, maxCtxSeqno, seqnoStrictlyFresh, findFence_mem, findFence_none, findFence_isNone, findFence_gs, findFence_gn, findFence_pk]
  · grind [findFence, maxCtxSeqno, seqnoStrictlyFresh, countSignaled, findFence_mem, findFence_none, findFence_isNone, countSignaled_findFence_le, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, countSignaled_findFence_fle, findFence_pk]
  · grind [findFence, updateFence, noDupFid, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, updateFence_length, findFence_gs, findFence_gn, noDupFid_ap_id, noDupFid_updateFence_id, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, updateFence_noDupFid_yk, findFence_pk]
  · grind [findFence, updateFence, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, updateFence_length, findFence_gs, findFence_gn, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, findFence_pk]
  · grind [findFence, updateFence, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, updateFence_length, findFence_gs, findFence_gn, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, findFence_pk]
  · grind [findFence, updateFence, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, updateFence_length, findFence_gs, findFence_gn, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, findFence_pk]
  · exact wl _ (c4k _ _ (uk _ _ (by intro f; rfl) _) h.2.2.2.1)
  · grind [findFence, updateFence, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, updateFence_length, findFence_gs, findFence_gn, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, findFence_pk]
  · grind [findFence, updateFence, countSignaled, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, countSignaled_updateFence, countSignaled_findFence_le, updateFence_length, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, countSignaled_findFence_fle, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, findFence_pk]
  · rename_i c m; have q : noDupFid (s.fences.map (gc c m)) := (ndk _).2 (by rw [mk' _ (gk c m)]; exact (ndk _).1 h.1)
    exact q
  · grind []
  · grind []
  · (simp_all [Option.isSome] <;> grind [countSignaled_updateFence, countSignaled_findFence_le, countSignaled_findFence_fle])
  · exact wl _ (c4k _ _ (mk' _ (gk _ _) _) h.2.2.2.1)
  · grind []
  · rename_i c m; have q := (gf c m s.fences 0).1; have a := h.2.2.2.2.2.2; refine Eq.trans ?_ (Eq.trans q ?_)
    · rw [a, Nat.zero_add]
    · rw [Nat.zero_add]; rfl
theorem run_ok (ops : List FenceOp) : ∀ s, ValidFenceState s → ValidFenceState (runFence s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFenceState (initFence ) := by
  first | (simp [ValidFenceState, initFence, isLater, findFence, updateFence, noDupFid, maxCtxSeqno, seqnoStrictlyFresh, chainWalkTerminates, chainReachable, countSignaled, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, countSignaled_updateFence, countSignaled_findFence_le, updateFence_length, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, noDupFid_ap_id, noDupFid_updateFence_id, countSignaled_findFence_fle, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, updateFence_noDupFid_yk, findFence_pk]; done) | grind [ValidFenceState, initFence, isLater, findFence, updateFence, noDupFid, maxCtxSeqno, seqnoStrictlyFresh, chainWalkTerminates, chainReachable, countSignaled, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, countSignaled_updateFence, countSignaled_findFence_le, updateFence_length, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, noDupFid_ap_id, noDupFid_updateFence_id, countSignaled_findFence_fle, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, updateFence_noDupFid_yk, findFence_pk] | (simp [ValidFenceState, initFence, isLater, findFence, updateFence, noDupFid, maxCtxSeqno, seqnoStrictlyFresh, chainWalkTerminates, chainReachable, countSignaled, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, countSignaled_updateFence, countSignaled_findFence_le, updateFence_length, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, noDupFid_ap_id, noDupFid_updateFence_id, countSignaled_findFence_fle, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, updateFence_noDupFid_yk, findFence_pk]; omega)
theorem reach_ok  (ops : List FenceOp) : ValidFenceState (runFence (initFence ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFence (initFence ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFenceState, initFence, isLater, findFence, updateFence, noDupFid, maxCtxSeqno, seqnoStrictlyFresh, chainWalkTerminates, chainReachable, countSignaled, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, countSignaled_updateFence, countSignaled_findFence_le, updateFence_length, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, noDupFid_ap_id, noDupFid_updateFence_id, countSignaled_findFence_fle, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, updateFence_noDupFid_yk, findFence_pk]; done) | grind [ValidFenceState, initFence, isLater, findFence, updateFence, noDupFid, maxCtxSeqno, seqnoStrictlyFresh, chainWalkTerminates, chainReachable, countSignaled, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, countSignaled_updateFence, countSignaled_findFence_le, updateFence_length, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, noDupFid_ap_id, noDupFid_updateFence_id, countSignaled_findFence_fle, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, updateFence_noDupFid_yk, findFence_pk] | (simp [ValidFenceState, initFence, isLater, findFence, updateFence, noDupFid, maxCtxSeqno, seqnoStrictlyFresh, chainWalkTerminates, chainReachable, countSignaled, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, countSignaled_updateFence, countSignaled_findFence_le, updateFence_length, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, noDupFid_ap_id, noDupFid_updateFence_id, countSignaled_findFence_fle, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, updateFence_noDupFid_yk, findFence_pk]; omega))
  · rename_i s ops k f h e g; refine ⟨f, ?_, g, rfl⟩
    induction ops generalizing s with
    | nil => exact e
    | cons a t ih => exact ih _ (step_ok s a h) (st s h a k f e g)
  · grind [ValidFenceState, stepFence, isLater, findFence, updateFence, noDupFid, maxCtxSeqno, seqnoStrictlyFresh, chainWalkTerminates, chainReachable, countSignaled, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, countSignaled_updateFence, countSignaled_findFence_le, updateFence_length, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, noDupFid_ap_id, noDupFid_updateFence_id, countSignaled_findFence_fle, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, updateFence_noDupFid_yk, findFence_pk]
  · grind [ValidFenceState, stepFence, isLater, findFence, updateFence, noDupFid, maxCtxSeqno, seqnoStrictlyFresh, chainWalkTerminates, chainReachable, countSignaled, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, countSignaled_updateFence, countSignaled_findFence_le, updateFence_length, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, noDupFid_ap_id, noDupFid_updateFence_id, countSignaled_findFence_fle, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, updateFence_noDupFid_yk, findFence_pk]
  · grind [ValidFenceState, stepFence, isLater, findFence, updateFence, noDupFid, maxCtxSeqno, seqnoStrictlyFresh, chainWalkTerminates, chainReachable, countSignaled, findFence_mem, findFence_none, findFence_isNone, updateFence_mem, updateFence_same, updateFence_other, countSignaled_updateFence, countSignaled_findFence_le, updateFence_length, countSignaled_append, findFence_gs, findFence_gn, countSignaled_app_add, noDupFid_ap_id, noDupFid_updateFence_id, countSignaled_findFence_fle, updateFence_yw, updateFence_findFence_fs, updateFence_findFence_fo, updateFence_noDupFid_yk, findFence_pk]
  · rename_i s f p h m e; exact rch _ h.2.2.2.1 _ _ _ (h.2.2.2.1 f p m e).1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
