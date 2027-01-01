/-
  AutoPrize (autoprize.org), problem linux-s390-kvm-gaccess-dat-skey-auth
  Accepted 2026-12-31, proof id 61220, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getPage_mem (k : Nat) (l : List GuestPage) (e : GuestPage) (h : getPage k l = some e) : e ∈ l ∧ e.gfn = k := by
  induction l <;> first | grind [getPage] | grind (splits := 20) [getPage, Option.isSome]
theorem getPage_none (k : Nat) (l : List GuestPage) (h : getPage k l = none) : ∀ e ∈ l, e.gfn ≠ k := by
  induction l <;> first | grind [getPage] | grind (splits := 20) [getPage, Option.isSome]
theorem getPage_isNone (k : Nat) (l : List GuestPage) (h : (getPage k l).isSome = false) : getPage k l = none := by
  induction l <;> first | grind [getPage, Option.isSome] | grind (splits := 20) [getPage, Option.isSome, Option.isSome]
theorem updatePage_mem (k : Nat) (fn : GuestPage → GuestPage) (l : List GuestPage) (x : GuestPage) (h : x ∈ updatePage k fn l) : x ∈ l ∨ ∃ e, getPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getPage, updatePage] | grind (splits := 20) [getPage, updatePage, Option.isSome]
theorem updatePage_same (k : Nat) (fn : GuestPage → GuestPage) (l : List GuestPage) (hf : ∀ e, (fn e).gfn = e.gfn) : getPage k (updatePage k fn l) = (getPage k l).map fn := by
  induction l <;> first | grind [getPage, updatePage] | grind (splits := 20) [getPage, updatePage, Option.isSome]
theorem updatePage_other (k j : Nat) (fn : GuestPage → GuestPage) (l : List GuestPage) (hf : ∀ e, (fn e).gfn = e.gfn) (h : j ≠ k) : getPage j (updatePage k fn l) = getPage j l := by
  induction l <;> first | grind [getPage, updatePage] | grind (splits := 20) [getPage, updatePage, Option.isSome]
theorem updatePage_length (k : Nat) (fn : GuestPage → GuestPage) (l : List GuestPage) : (updatePage k fn l).length = l.length := by
  induction l <;> first | grind [updatePage] | grind (splits := 20) [updatePage, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getPage_gs (gfn : Nat) (l : List GuestPage) (x : GuestPage) (h : getPage gfn l = some x) : x ∈ l ∧ (x.gfn == gfn) := by
  induction l <;> first | grind [getPage] | grind (splits := 20) [getPage, Option.isSome]
theorem getPage_gn (gfn : Nat) (l : List GuestPage) (h : getPage gfn l = none) : ∀ x ∈ l, ¬(x.gfn == gfn) := by
  induction l <;> first | grind [getPage] | grind (splits := 20) [getPage, Option.isSome]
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
theorem NoDupNat_gfn_ap_id (a : GuestPage) (l : List GuestPage) (h : NoDupNat (l.map (·.gfn))) (h2 : ∀ x ∈ l, x.gfn ≠ a.gfn) : NoDupNat ((l ++ [a]).map (·.gfn)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updatePage_gfn_s_hh (gfn : Nat) (f : GuestPage → GuestPage) (l : List GuestPage) (hf_f : ∀ x, (f x).gfn = x.gfn) : ((updatePage gfn f l).map (·.gfn)).Sublist (l.map (·.gfn)) := by
  induction l with
  | nil => simp [updatePage]
  | cons a0 t ih =>
    simp only [updatePage, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_gfn_updatePage_id (gfn : Nat) (f : GuestPage → GuestPage) (l : List GuestPage) (hf_f : ∀ x, (f x).gfn = x.gfn) (h : NoDupNat (l.map (·.gfn))) : NoDupNat ((updatePage gfn f l).map (·.gfn)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updatePage_gfn_s_hh gfn f l hf_f)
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
theorem NoDupNat_GuestPage_gfn_uq_hh (l : List GuestPage) (hn : NoDupNat (l.map (·.gfn))) (x y : GuestPage) (hx : x ∈ l) (hy : y ∈ l) (e : x.gfn = y.gfn) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_GuestPage_gfn_ax_hh (l : List GuestPage) (a : GuestPage) (hn : NoDupNat (l.map (·.gfn))) (h : ∀ y ∈ l, y.gfn ≠ a.gfn) : NoDupNat ((l ++ [a]).map (·.gfn)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updatePage_yw (gfn0 : Nat) (f0 : GuestPage → GuestPage) (l : List GuestPage) (x : GuestPage) (h : x ∈ updatePage gfn0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.gfn = gfn0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updatePage] at h
  | cons a0 t ih => simp only [updatePage] at h; grind
theorem updatePage_yz_hh (gfn0 : Nat) (f0 : GuestPage → GuestPage) (l : List GuestPage) (h : ∀ y ∈ l, y.gfn ≠ gfn0) : updatePage gfn0 f0 l = l := by
  induction l with
  | nil => simp [updatePage]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updatePage, *]
theorem updatePage_gfn_yk_hh (gfn0 : Nat) (f0 : GuestPage → GuestPage) (l : List GuestPage) (hf : ∀ y, (f0 y).gfn = y.gfn) (hn : (l.map (·.gfn)).Nodup) (x : GuestPage) (h : x ∈ updatePage gfn0 f0 l) : (x ∈ l ∧ x.gfn ≠ gfn0) ∨ ∃ y ∈ l, y.gfn = gfn0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updatePage] at h
  | cons a0 t ih => have hz := updatePage_yz_hh gfn0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updatePage] at h; grind
theorem updatePage_getPage_fs (gfn0 : Nat) (f0 : GuestPage → GuestPage) (l : List GuestPage) (hf : ∀ y, (f0 y).gfn = y.gfn) : getPage gfn0 (updatePage gfn0 f0 l) = (getPage gfn0 l).map f0 := by
  induction l with
  | nil => simp [updatePage, getPage]
  | cons a0 t ih => by_cases c : a0.gfn = gfn0 <;> simp [updatePage, getPage, c, hf, ih]
theorem updatePage_getPage_fo (gfn0 : Nat) (f0 : GuestPage → GuestPage) (l : List GuestPage) (j : Nat) (hf : ∀ y, (f0 y).gfn = y.gfn) (hj : j ≠ gfn0) : getPage j (updatePage gfn0 f0 l) = getPage j l := by
  induction l with
  | nil => simp [updatePage, getPage]
  | cons a0 t ih => by_cases c : a0.gfn = gfn0 <;> by_cases c2 : a0.gfn = j <;> first | (simp [updatePage, getPage, c, c2, hf, ih]; done) | (simp [updatePage, getPage, c, c2, hf, ih] <;> simp_all; done) | grind [updatePage, getPage]
theorem updatePage_NoDupNat_yi_hh (gfn0 : Nat) (f0 : GuestPage → GuestPage) (l : List GuestPage) (y : GuestPage) (hn : NoDupNat (l.map (·.gfn))) (h : y ∈ l) : (y ∈ updatePage gfn0 f0 l ∧ y.gfn ≠ gfn0) ∨ (f0 y ∈ updatePage gfn0 f0 l ∧ y.gfn = gfn0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updatePage_yz_hh gfn0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.gfn = gfn0
      · exact Or.inr ⟨by simp [updatePage, c], c⟩
      · exact Or.inl ⟨by simp [updatePage, c], c⟩
    · by_cases c : a0.gfn = gfn0
      · have e : y.gfn ≠ gfn0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updatePage, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updatePage, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updatePage, c, q.1], q.2⟩
grind_pattern updatePage_NoDupNat_yi_hh => updatePage gfn0 f0 l, y ∈ l
theorem updatePage_NoDupNat_ye_hh (gfn0 : Nat) (f0 : GuestPage → GuestPage) (l : List GuestPage) (e x : GuestPage) (hf : ∀ y, (f0 y).gfn = y.gfn) (hn : NoDupNat (l.map (·.gfn))) (hm : e ∈ l) (hk : e.gfn = gfn0) (h : x ∈ updatePage gfn0 f0 l) : (x ∈ l ∧ x.gfn ≠ gfn0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updatePage_gfn_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_GuestPage_gfn_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updatePage_NoDupNat_ye_hh => x ∈ updatePage gfn0 f0 l, e ∈ l
theorem updatePage_NoDupNat_yk (gfn0 : Nat) (f0 : GuestPage → GuestPage) (l : List GuestPage) (hf : ∀ y, (f0 y).gfn = y.gfn) (hn : NoDupNat (l.map (·.gfn))) (x : GuestPage) (h : x ∈ updatePage gfn0 f0 l) : (x ∈ l ∧ x.gfn ≠ gfn0) ∨ ∃ y ∈ l, y.gfn = gfn0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updatePage_gfn_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getPage_pk_hh (gfn0 : Nat) (l : List GuestPage) (e : GuestPage) (h : getPage gfn0 l = some e) : e ∈ l ∧ (e.gfn == gfn0) := by
  induction l generalizing e with
  | nil => simp [getPage] at h
  | cons a0 t ih => first | grind [getPage] | (simp only [getPage] at h; (repeat' split at h) <;> grind)
grind_pattern getPage_pk_hh => getPage gfn0 l, some e
theorem getPage_pk (gfn0 : Nat) (l : List GuestPage) (e : GuestPage) (h : getPage gfn0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getPage] at h
  | cons a0 t ih => first | grind [getPage] | (simp only [getPage] at h; (repeat' split at h) <;> grind)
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
def cn (g : GuestPage → Nat) : List GuestPage → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : GuestPage → Nat) (l : List GuestPage) (x : GuestPage) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : GuestPage → GuestPage) (l : List GuestPage) (p : GuestPage) (h : getPage i l = some p) (n : NoDupNat (l.map (·.gfn))) (hk : (f p).gfn = p.gfn) : (p ∈ l ∧ p.gfn = i) ∧ (updatePage i f l).map (·.gfn) = l.map (·.gfn) ∧ (∀ x ∈ updatePage i f l, x = f p ∨ (x ∈ l ∧ x.gfn ≠ i)) ∧ (∀ g : GuestPage → Nat, cn g (updatePage i f l) + g p = cn g l + g (f p)) ∧ getPage i (updatePage i f l) = some (f p) ∧ f p ∈ updatePage i f l ∧ ∀ y ∈ l, y.gfn ≠ i → y ∈ updatePage i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getPage] at h; simp only [updatePage]; split at h
    · rename_i z; cases h; have z' : p.gfn = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getPage]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.gfn ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getPage]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List GuestPage) (h : NoDupNat (l.map (·.gfn))) (d : GuestPage) (m : d ∈ l) : getPage d.gfn l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getPage]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem fs : (AccessMode.fetch == .store) = false := rfl
theorem cB (s : GaccessState) (p : GuestPage) (l k : Bool) (h : ValidGaccess s) (m : p ∈ s.pages) (v : p.valid = true) (d : p.datProt = true) : (stepGaccess s (.guestAccess p.gfn 0 .store true l k)).datFaults = s.datFaults + 1 ∧ (stepGaccess s (.guestAccess p.gfn 0 .store true l k)).allowCount = s.allowCount ∧ (stepGaccess s (.guestAccess p.gfn 0 .store true l k)).pages = s.pages := by
  have q : evalGuestAccess p 0 .store true l k = .datFault := by unfold evalGuestAccess; rw [v, d]; rfl
  simp only [stepGaccess, mf _ h.1 p m, q]; exact ⟨rfl, rfl, rfl⟩
theorem cC (s : GaccessState) (p : GuestPage) (a : Nat) (d l k : Bool) (h : ValidGaccess s) (m : p ∈ s.pages) (v : p.valid = true) (g : a ≤ 15) (c : a = 0 ∨ k = false ∨ p.fetchProt = false ∨ a = p.accKey) : (stepGaccess s (.guestAccess p.gfn a .fetch d l k)).allowCount = s.allowCount + 1 ∧ getPage p.gfn (stepGaccess s (.guestAccess p.gfn a .fetch d l k)).pages = some { p with refBit := true } := by
  have z : (k && a != 0 && a != p.accKey && ((AccessMode.fetch == .store) || p.fetchProt)) = false := by rcases c with c | c | c | c <;> simp [c, fs]
  have q : evalGuestAccess p a .fetch d l k = .allowed := by unfold evalGuestAccess; rw [v, z]; cases d <;> cases l <;> rfl
  simp only [stepGaccess, mf _ h.1 p m, q]; rw [if_neg (by omega)]
  exact ⟨rfl, ((ku _ _ _ p (mf _ h.1 p m) h.1 (by rfl)).2.2.2.2.1).trans (congrArg some (by simp only [fs, Bool.or_false]))⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint ku
--nohint mf
--nohint fs
--nohint cB
--nohint cC


set_option maxHeartbeats 0 in
theorem step_ok (s : GaccessState) (op : GaccessOp) (h : ValidGaccess s) : ValidGaccess (stepGaccess s op) := by
  have hv0 := h
  simp only [ValidGaccess] at h
  cases op <;> (try simp only [stepGaccess]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidGaccess]); (repeat' apply And.intro)))
  · grind [NoDupNat, getPage, getPage_mem, getPage_none, getPage_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, getPage_pk]
  · omega
  · omega
  · grind [getPage, getPage_mem, getPage_none, getPage_isNone, getPage_gs, getPage_gn, getPage_pk]
  · grind [NoDupNat, getPage, updatePage, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk]
  · omega
  · omega
  · grind [getPage, updatePage, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, getPage_gs, getPage_gn, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, getPage_pk]
  · grind [NoDupNat, getPage, updatePage, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk]
  · omega
  · omega
  · grind [getPage, updatePage, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, getPage_gs, getPage_gn, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, getPage_pk]
  · grind [NoDupNat, getPage, getPage_mem, getPage_none, getPage_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, getPage_pk]
  · omega
  · omega
  · grind [getPage, getPage_mem, getPage_none, getPage_isNone, getPage_gs, getPage_gn, getPage_pk]
  · grind [NoDupNat, getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk]
  · omega
  · omega
  · grind [getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, getPage_gs, getPage_gn, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, getPage_pk]
  · grind [NoDupNat, getPage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, getPage_pk]
  · omega
  · omega
  · grind [getPage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, getPage_gs, getPage_gn, getPage_pk]
  · grind [NoDupNat, getPage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, getPage_pk]
  · omega
  · omega
  · grind [getPage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, getPage_gs, getPage_gn, getPage_pk]
  · grind [NoDupNat, getPage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, getPage_pk]
  · omega
  · omega
  · grind [getPage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, getPage_gs, getPage_gn, getPage_pk]
  · grind [NoDupNat, getPage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, getPage_pk]
  · omega
  · omega
  · grind [getPage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, getPage_gs, getPage_gn, getPage_pk]
  · grind [NoDupNat, getPage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, getPage_pk]
  · omega
  · omega
  · grind [getPage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, getPage_gs, getPage_gn, getPage_pk]
theorem run_ok (ops : List GaccessOp) : ∀ s, ValidGaccess s → ValidGaccess (runGaccess s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidGaccess (initGaccess ) := by
  first | (simp [ValidGaccess, initGaccess, NoDupNat, getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk]; done) | grind [ValidGaccess, initGaccess, NoDupNat, getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk] | (simp [ValidGaccess, initGaccess, NoDupNat, getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk]; omega)
theorem reach_ok  (ops : List GaccessOp) : ValidGaccess (runGaccess (initGaccess ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runGaccess (initGaccess ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidGaccess, initGaccess, NoDupNat, getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk]; done) | grind [ValidGaccess, initGaccess, NoDupNat, getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk] | (simp [ValidGaccess, initGaccess, NoDupNat, getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk]; omega))
  · grind [ValidGaccess, stepGaccess, NoDupNat, getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk]
  · grind [ValidGaccess, stepGaccess, NoDupNat, getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk]
  · grind [ValidGaccess, stepGaccess, NoDupNat, getPage, updatePage, evalGuestAccess, getPage_mem, getPage_none, getPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPage_gs, getPage_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gfn_ap_id, NoDupNat_gfn_updatePage_id, updatePage_yw, updatePage_getPage_fs, updatePage_getPage_fo, updatePage_NoDupNat_yk, getPage_pk]
  · rename_i h m v d; exact (cB _ _ _ _ h m v d).1
  · rename_i h m v d; exact (cB _ _ _ _ h m v d).2.1
  · rename_i h m v d; exact (cB _ _ _ _ h m v d).2.2
  · rename_i h m v g c; exact (cC _ _ _ _ _ _ h m v g c).1
  · rename_i h m v g c; exact (cC _ _ _ _ _ _ h m v g c).2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
