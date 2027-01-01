/-
  AutoPrize (autoprize.org), problem linux-net-ipv4-igmpv3-incl-excl-src-query-report
  Accepted 2026-12-31, proof id 61197, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeSock_mem (k : Nat) (l : List SockFilter) (x : SockFilter) (h : x ∈ removeSock k l) : x ∈ l := by
  induction l <;> first | grind [removeSock] | grind (splits := 20) [removeSock, Option.isSome]
theorem setMem_iff (k : Nat) (l : List Nat) : setMem k l = true ↔ k ∈ l := by
  induction l <;> first | grind [setMem] | grind (splits := 20) [setMem, Option.isSome]
theorem setMem_f (k : Nat) (l : List Nat) (h : setMem k l = false) : k ∉ l := by
  induction l <;> first | grind [setMem] | grind (splits := 20) [setMem, Option.isSome]
theorem setMem_app (k : Nat) (l m : List Nat) : setMem k (l ++ m) = (setMem k l || setMem k m) := by
  induction l <;> first | grind [setMem] | grind (splits := 20) [setMem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, setMem_iff] | grind (splits := 20) [NoDupNat, setMem_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, setMem_iff] | grind (splits := 20) [NoDupNat, setMem_iff, Option.isSome]
theorem removeSock_gm (sid : Nat) (l : List SockFilter) (x : SockFilter) (h : x ∈ removeSock sid l) : x ∈ l := by
  induction l <;> first | grind [removeSock] | grind (splits := 20) [removeSock, Option.isSome]
theorem removeSock_gk (sid : Nat) (l : List SockFilter) (x : SockFilter) (h : x ∈ l) (hc : ¬(x.sockId == sid)) : x ∈ removeSock sid l := by
  induction l <;> first | grind [removeSock] | grind (splits := 20) [removeSock, Option.isSome]
theorem SortedNoDup_so (a : Nat) (l : List Nat) : SortedNoDup (a :: l) ↔ (∀ x ∈ l, a < x) ∧ SortedNoDup l := by
  induction l generalizing a <;> first | grind [SortedNoDup] | grind (splits := 20) [SortedNoDup, Option.isSome]
theorem SortedNoDup_st (a : Nat) (l : List Nat) (h : SortedNoDup (a :: l)) : SortedNoDup l := by
  induction l <;> first | grind [SortedNoDup] | grind (splits := 20) [SortedNoDup, Option.isSome]
theorem SortedNoDup_sa (b : Nat) (l : List Nat) (h : SortedNoDup l) (h2 : ∀ x ∈ l, x < b) : SortedNoDup (l ++ [b]) := by
  induction l <;> first | grind [SortedNoDup, SortedNoDup_so] | grind (splits := 20) [SortedNoDup, SortedNoDup_so, Option.isSome]
theorem setInsert_mem (r x : Nat) (l : List Nat) (h : x ∈ setInsert r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [setInsert] | grind (splits := 20) [setInsert, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem setMem_app_or (x : Nat) (l m : List Nat) : setMem x (l ++ m) = (setMem x l || setMem x m) := by
  induction l <;> first | grind [setMem] | grind (splits := 20) [setMem, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_sockId_ap_id (a : SockFilter) (l : List SockFilter) (h : NoDupNat (l.map (·.sockId))) (h2 : ∀ x ∈ l, x.sockId ≠ a.sockId) : NoDupNat ((l ++ [a]).map (·.sockId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeSock_sockId_s_hh (sid : Nat) (l : List SockFilter) : ((removeSock sid l).map (·.sockId)).Sublist (l.map (·.sockId)) := by
  induction l with
  | nil => simp [removeSock]
  | cons a0 t ih =>
    simp only [removeSock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_sockId_removeSock_id (sid : Nat) (l : List SockFilter) (h : NoDupNat (l.map (·.sockId))) : NoDupNat ((removeSock sid l).map (·.sockId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeSock_sockId_s_hh sid l)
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
theorem NoDupNat_SockFilter_sockId_uq_hh (l : List SockFilter) (hn : NoDupNat (l.map (·.sockId))) (x y : SockFilter) (hx : x ∈ l) (hy : y ∈ l) (e : x.sockId = y.sockId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SockFilter_sockId_ax_hh (l : List SockFilter) (a : SockFilter) (hn : NoDupNat (l.map (·.sockId))) (h : ∀ y ∈ l, y.sockId ≠ a.sockId) : NoDupNat ((l ++ [a]).map (·.sockId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeSock_rz_hh (sid0 : Nat) (l : List SockFilter) (h : ∀ y ∈ l, y.sockId ≠ sid0) : removeSock sid0 l = l := by
  induction l with
  | nil => simp [removeSock]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeSock, *]
theorem removeSock_rk_hh (sid0 : Nat) (l : List SockFilter) (hn : (l.map (·.sockId)).Nodup) (x : SockFilter) : x ∈ removeSock sid0 l ↔ x ∈ l ∧ x.sockId ≠ sid0 := by
  induction l with
  | nil => simp [removeSock]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeSock_rz_hh sid0 t; have hm : ∀ y ∈ t, y.sockId ≠ a0.sockId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.sockId = sid0
    · have w := hz (by rw [← c]; exact hm); simp [removeSock, c, w]; grind
    · simp [removeSock, c, i]; grind
theorem List_length_removeSock_rm_hh  (sid0 : Nat) (l : List SockFilter) (e : SockFilter) (hn : (l.map (·.sockId)).Nodup) (hm : e ∈ l) (hk : e.sockId = sid0) : List.length  (removeSock sid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeSock_rz_hh sid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeSock, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.sockId = sid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeSock, List.length_cons, c] at *; omega
theorem removeSock_NoDupNat_ri (sid0 : Nat) (l : List SockFilter) (hn : NoDupNat (l.map (·.sockId))) (x : SockFilter) (h : x ∈ removeSock sid0 l) : x ∈ l ∧ x.sockId ≠ sid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeSock_rk_hh _ l hn x).1 h
theorem List_length_removeSock_NoDupNat_rp_hh  (sid0 : Nat) (l : List SockFilter) (e : SockFilter) (hn : NoDupNat (l.map (·.sockId))) (hm : e ∈ l) (hk : e.sockId = sid0) : List.length  (removeSock sid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeSock_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeSock_NoDupNat_rp_hh => List.length  (removeSock sid0 l), e ∈ l
theorem SortedNoDup_pw_hh (l : List Nat) : SortedNoDup l ↔ l.Pairwise (fun uu vv => uu < vv) := by
  induction l with
  | nil => simp [SortedNoDup]
  | cons a t ih => first | (simp only [SortedNoDup, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedNoDup]
    | cons c u =>
      simp only [SortedNoDup] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedNoDup_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : SortedNoDup l) : SortedNoDup m := by
  rw [SortedNoDup_pw_hh] at *; exact h2.sublist h
theorem SortedNoDup_tail_sq (l : List Nat) (h : SortedNoDup l) : SortedNoDup l.tail := SortedNoDup_sl_hh _ _ (List.tail_sublist _) h
theorem SortedNoDup_dropLast_sq (l : List Nat) (h : SortedNoDup l) : SortedNoDup l.dropLast := SortedNoDup_sl_hh _ _ (List.dropLast_sublist _) h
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
theorem ss (l : List Nat) : SortedNoDup l ↔ l.Pairwise (fun a b => a < b) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih =>
    cases r with
    | nil => exact ⟨fun _ => List.pairwise_singleton _ _, fun _ => trivial⟩
    | cons b t =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have q := ih.1 h.2; refine List.pairwise_cons.2 ⟨fun x m => ?_, q⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact h.1
        · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 q).1 x m)
      · have q := List.pairwise_cons.1 h; exact ⟨q.1 b (by simp), ih.2 q.2⟩
theorem bq (a b : FilterMode) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem sm (x : Nat) (l : List Nat) : setMem x l = true ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | cons a t ih => simp only [setMem]; split
                   · rename_i z; have z : x = a := by simpa using z
                     simp [z]
                   · rename_i z; have z : x ≠ a := by simpa using z
                     rw [ih]; simp [z]
theorem im (x z : Nat) (l : List Nat) : z ∈ setInsert x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [setInsert]
  | cons a t ih => simp only [setInsert]; split
                   · simp
                   · split
                     · rename_i q; have q : x = a := by simpa using q
                       simp [q]
                     · simp only [List.mem_cons, ih]; exact or_left_comm
theorem is' (x : Nat) (l : List Nat) (h : SortedNoDup l) : SortedNoDup (setInsert x l) := by
  rw [ss] at *; induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons a t ih =>
    have q := List.pairwise_cons.1 h; simp only [setInsert]; split
    · rename_i z; refine List.pairwise_cons.2 ⟨fun y m => ?_, h⟩; rcases List.mem_cons.1 m with m | m
      · rw [m]; exact z
      · exact Nat.lt_trans z (q.1 y m)
    · split
      · exact h
      · rename_i z y; have y : x ≠ a := by simpa using y
        refine List.pairwise_cons.2 ⟨fun u m => ?_, ih q.2⟩; rcases (im _ _ _).1 m with m | m
        · rw [m]; omega
        · exact q.1 u m
theorem um (a b : List Nat) (z : Nat) : z ∈ setUnion a b ↔ z ∈ a ∨ z ∈ b := by
  induction a with
  | nil => simp [setUnion]
  | cons x t ih => simp only [setUnion, im, ih, List.mem_cons, or_assoc]
theorem us (a b : List Nat) (h : SortedNoDup b) : SortedNoDup (setUnion a b) := by
  induction a with
  | nil => exact h
  | cons x t ih => exact is' _ _ ih
theorem nn (l : List Nat) : SortedNoDup (normSet l) := by
  induction l with
  | nil => trivial
  | cons x t ih => exact is' _ _ ih
theorem fs (p : Nat → Bool) (l : List Nat) (h : SortedNoDup l) : SortedNoDup (l.filter p) := (ss _).2 (((ss _).1 h).sublist List.filter_sublist)
theorem ua (L : List (List Nat)) (z : Nat) : z ∈ unionAll L ↔ ∃ l ∈ L, z ∈ l := by
  induction L with
  | nil => simp [unionAll]
  | cons a t ih => simp only [unionAll, um, ih, List.mem_cons, or_and_right, exists_or, exists_eq_left]
theorem uas (L : List (List Nat)) : SortedNoDup (unionAll L) := by
  induction L with
  | nil => trivial
  | cons a t ih => exact us _ _ ih
theorem ia (L : List (List Nat)) (h : L ≠ []) (z : Nat) : z ∈ interAll L ↔ ∀ l ∈ L, z ∈ l := by
  induction L with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil => simp [interAll]
    | cons b u => simp only [interAll, setInter, List.mem_filter, sm, ih (by simp)]; rw [List.forall_mem_cons (p := fun l => z ∈ l) (a := a)]
theorem ias (L : List (List Nat)) (h : ∀ l ∈ L, SortedNoDup l) : SortedNoDup (interAll L) := by
  cases L with
  | nil => trivial
  | cons a t => cases t with
                | nil => exact h a (by simp)
                | cons b u => exact fs _ _ (h a (by simp))
theorem ags (L : List SockFilter) (h : ∀ k ∈ L, SortedNoDup k.srcs) : SortedNoDup (aggSrcs L) := by
  simp only [aggSrcs]; split
  · exact uas _
  · refine fs _ _ (ias _ fun l m => ?_); obtain ⟨k, m, q⟩ := List.mem_map.1 m; rw [← q]; exact h k (List.mem_filter.1 m).1
theorem c0 (L : List SockFilter) (x : Nat) : sfAllow (aggMode L) (aggSrcs L) x = true ↔ ∃ k ∈ L, sfAllow k.mode k.srcs x = true := by
  have I : x ∈ unionAll ((L.filter (fun sk => sk.mode == .include)).map (·.srcs)) ↔ ∃ k ∈ L, k.mode = .include ∧ x ∈ k.srcs := by
    rw [ua]; constructor
    · rintro ⟨l, m, q⟩; obtain ⟨k, m, e⟩ := List.mem_map.1 m; have m := List.mem_filter.1 m; exact ⟨k, m.1, by have := m.2; rw [bq] at this; simpa using this, by rw [e]; exact q⟩
    · rintro ⟨k, m, a, b⟩; exact ⟨_, List.mem_map.2 ⟨k, List.mem_filter.2 ⟨m, by rw [a]; rfl⟩, rfl⟩, b⟩
  have E : ∀ l, l ∈ (L.filter (fun sk => sk.mode == .exclude)).map (·.srcs) ↔ ∃ k ∈ L, k.mode = .exclude ∧ k.srcs = l := fun l => by
    rw [List.mem_map]; constructor
    · rintro ⟨k, m, e⟩; have m := List.mem_filter.1 m; exact ⟨k, m.1, by have := m.2; rw [bq] at this; simpa using this, e⟩
    · rintro ⟨k, m, a, b⟩; exact ⟨k, List.mem_filter.2 ⟨m, by rw [a]; rfl⟩, b⟩
  simp only [aggSrcs, aggMode]; by_cases Z : L.any (fun sk => sk.mode == .exclude) = true
  · rw [if_pos Z]; obtain ⟨k0, m0, e0⟩ := List.any_eq_true.1 Z; rw [bq] at e0; have e0 : k0.mode = .exclude := by simpa using e0
    have ne : (L.filter (fun sk => sk.mode == .exclude)).map (·.srcs) ≠ [] := fun q => by have := (E k0.srcs).2 ⟨k0, m0, e0, rfl⟩; rw [q] at this; cases this
    rw [if_neg (by simpa using ne)]; simp only [sfAllow, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, sm, setDiff, List.mem_filter, ia _ ne, I]
    constructor
    · intro h; by_cases w : ∃ k ∈ L, k.mode = .include ∧ x ∈ k.srcs
      · obtain ⟨k, m, a, b⟩ := w; exact ⟨k, m, by rw [a]; exact (sm _ _).2 b⟩
      · have h := fun q => h ⟨q, w⟩; refine Decidable.byContradiction fun c => h fun l m => ?_; obtain ⟨k, m, a, b⟩ := (E l).1 m
        refine Decidable.byContradiction fun d => c ⟨k, m, ?_⟩; rw [a, b]; simp only [sfAllow, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, sm]; exact d
    · rintro ⟨k, m, a⟩ ⟨p, q⟩; cases e : k.mode with
      | «include» => rw [e] at a; exact q ⟨k, m, e, (sm _ _).1 a⟩
      | exclude => rw [e] at a; simp only [sfAllow, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, sm] at a; exact a (p _ ((E _).2 ⟨k, m, e, rfl⟩))
  · rw [if_neg Z]; have ne : (L.filter (fun sk => sk.mode == .exclude)).map (·.srcs) = [] := by
      rw [List.filter_eq_nil_iff.2 fun k m q => Z (List.any_eq_true.2 ⟨k, m, q⟩)]; rfl
    rw [if_pos (by rw [ne]; rfl)]; simp only [sfAllow, sm, I]; constructor
    · rintro ⟨k, m, a, b⟩; exact ⟨k, m, by rw [a]; exact (sm _ _).2 b⟩
    · rintro ⟨k, m, a⟩; cases e : k.mode with
      | «include» => rw [e] at a; exact ⟨k, m, e, (sm _ _).1 a⟩
      | exclude => exact absurd (List.any_eq_true.2 ⟨k, m, by rw [e]; rfl⟩) Z
theorem rs (i : Nat) (l : List SockFilter) : (removeSock i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeSock]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem ups (k : SockFilter) (l : List SockFilter) (h : NoDupNat (l.map (·.sockId))) : NoDupNat ((upsertSock k l).map (·.sockId)) ∧ ∀ x ∈ upsertSock k l, x = k ∨ x ∈ l := by
  induction l with
  | nil => exact ⟨⟨by simp, trivial⟩, fun x m => Or.inl (List.mem_singleton.1 m)⟩
  | cons a t ih =>
    simp only [upsertSock]; split
    · rename_i z; have z : a.sockId = k.sockId := by simpa using z
      exact ⟨⟨by show k.sockId ∉ _; rw [← z]; exact h.1, h.2⟩, fun x m => (List.mem_cons.1 m).imp id (List.mem_cons_of_mem _)⟩
    · rename_i z; obtain ⟨a1, a2⟩ := ih h.2; refine ⟨⟨fun m => ?_, a1⟩, fun x m => ?_⟩
      · obtain ⟨x, m, q⟩ := List.mem_map.1 m; rcases a2 x m with e | e
        · rw [e] at q; exact z (by simp [q])
        · exact h.1 (List.mem_map.2 ⟨x, e, q⟩)
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr (by simp)
        · exact (a2 x m).imp id (List.mem_cons_of_mem _)
theorem step_ok (s : IgmpState) (o : IgmpOp) (h : ValidIgmp s) : ValidIgmp (stepIgmp s o) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases o with
  | setSockFilter i m r =>
    obtain ⟨a, b⟩ := ups { sockId := i, mode := m, srcs := normSet r } _ h1
    have c : ∀ k ∈ upsertSock { sockId := i, mode := m, srcs := normSet r } s.socks, SortedNoDup k.srcs := fun k m => by
      rcases b k m with e | e
      · rw [e]; exact nn _
      · exact h2 k e
    exact ⟨a, c, rfl, rfl, ags _ c, h6⟩
  | leaveSock i =>
    have r := rs i s.socks; have c : ∀ k ∈ removeSock i s.socks, SortedNoDup k.srcs := fun k m => h2 k (r.subset m)
    exact ⟨ns _ _ h1 (r.map _), c, rfl, rfl, ags _ c, h6⟩
  | recvV3Query q =>
    cases q with
    | generalQuery => exact ⟨h1, h2, h3, h4, h5, trivial⟩
    | groupQuery => exact ⟨h1, h2, h3, h4, h5, trivial⟩
    | groupSourceQuery q => simp only [stepIgmp]; split
                            · exact h
                            · exact ⟨h1, h2, h3, h4, h5, us _ _ h6⟩
  | flushQueryReport =>
    simp only [stepIgmp]; split
    · exact ⟨h1, h2, h3, h4, h5, trivial⟩
    · split
      · exact ⟨h1, h2, h3, h4, h5, trivial⟩
      · exact h
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint ss
--nohint bq
--nohint sm
--nohint im
--nohint is
--nohint um
--nohint us
--nohint nn
--nohint fs
--nohint ua
--nohint uas
--nohint ia
--nohint ias
--nohint ags
--nohint c0
--nohint rs
--nohint ups



theorem run_ok (ops : List IgmpOp) : ∀ s, ValidIgmp s → ValidIgmp (runIgmp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIgmp (initIgmp ) := by
  first | (simp [ValidIgmp, initIgmp, NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, syncIface, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq]; done) | grind [ValidIgmp, initIgmp, NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, syncIface, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq] | (simp [ValidIgmp, initIgmp, NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, syncIface, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq]; omega)
theorem reach_ok  (ops : List IgmpOp) : ValidIgmp (runIgmp (initIgmp ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIgmp (initIgmp ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact c0 _ _
  · (with_reducible apply run_ok; first | (simp [ValidIgmp, initIgmp, NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, syncIface, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq]; done) | grind [ValidIgmp, initIgmp, NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, syncIface, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq] | (simp [ValidIgmp, initIgmp, NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, syncIface, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq]; omega))
  · grind [ValidIgmp, stepIgmp, NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, syncIface, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq]
  · grind [ValidIgmp, stepIgmp, NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, syncIface, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq]
  · grind [ValidIgmp, stepIgmp, NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, syncIface, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq]
  · (simp_all [NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, initIgmp, syncIface, stepIgmp, runIgmp, ValidIgmp, igmpWitness, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq]; done)
  · (simp_all [NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, initIgmp, syncIface, stepIgmp, runIgmp, ValidIgmp, igmpWitness, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq]; done)
  · (simp_all [NoDupNat, SortedNoDup, setInsert, normSet, setMem, setUnion, setInter, setDiff, sfAllow, unionAll, interAll, aggMode, aggSrcs, upsertSock, removeSock, initIgmp, syncIface, stepIgmp, runIgmp, ValidIgmp, igmpWitness, removeSock_mem, setMem_iff, setMem_f, setMem_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeSock_gm, removeSock_gk, SortedNoDup_so, SortedNoDup_st, SortedNoDup_sa, setInsert_mem, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, setMem_app_or, NoDupNat_sockId_ap_id, NoDupNat_sockId_removeSock_id, removeSock_NoDupNat_ri, SortedNoDup_tail_sq, SortedNoDup_dropLast_sq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
