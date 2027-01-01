/-
  AutoPrize (autoprize.org), problem linux-semaphore-fifo-handoff-nonneg
  Accepted 2026-12-31, proof id 61175, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeWaiter_mem (k : Nat) (l : List SemWaiter) (x : SemWaiter) (h : x ∈ removeWaiter k l) : x ∈ l := by
  induction l <;> first | grind [removeWaiter] | grind (splits := 20) [removeWaiter, Option.isSome]
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNat_removeNat (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem removeWaiter_gm (tid : Nat) (l : List SemWaiter) (x : SemWaiter) (h : x ∈ removeWaiter tid l) : x ∈ l := by
  induction l <;> first | grind [removeWaiter] | grind (splits := 20) [removeWaiter, Option.isSome]
theorem removeWaiter_gk (tid : Nat) (l : List SemWaiter) (x : SemWaiter) (h : x ∈ l) (hc : ¬(x.tid == tid)) : x ∈ removeWaiter tid l := by
  induction l <;> first | grind [removeWaiter] | grind (splits := 20) [removeWaiter, Option.isSome]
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
theorem NoDupNat_tid_ap_id (a : SemWaiter) (l : List SemWaiter) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeWaiter_tid_s_hh (tid : Nat) (l : List SemWaiter) : ((removeWaiter tid l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [removeWaiter]
  | cons a0 t ih =>
    simp only [removeWaiter, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_removeWaiter_id (tid : Nat) (l : List SemWaiter) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((removeWaiter tid l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeWaiter_tid_s_hh tid l)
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
theorem NoDupNat_SemWaiter_tid_uq_hh (l : List SemWaiter) (hn : NoDupNat (l.map (·.tid))) (x y : SemWaiter) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SemWaiter_tid_ax_hh (l : List SemWaiter) (a : SemWaiter) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeWaiter_rz_hh (tid0 : Nat) (l : List SemWaiter) (h : ∀ y ∈ l, y.tid ≠ tid0) : removeWaiter tid0 l = l := by
  induction l with
  | nil => simp [removeWaiter]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeWaiter, *]
theorem removeWaiter_rk_hh (tid0 : Nat) (l : List SemWaiter) (hn : (l.map (·.tid)).Nodup) (x : SemWaiter) : x ∈ removeWaiter tid0 l ↔ x ∈ l ∧ x.tid ≠ tid0 := by
  induction l with
  | nil => simp [removeWaiter]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeWaiter_rz_hh tid0 t; have hm : ∀ y ∈ t, y.tid ≠ a0.tid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.tid = tid0
    · have w := hz (by rw [← c]; exact hm); simp [removeWaiter, c, w]; grind
    · simp [removeWaiter, c, i]; grind
theorem List_length_removeWaiter_rm_hh  (tid0 : Nat) (l : List SemWaiter) (e : SemWaiter) (hn : (l.map (·.tid)).Nodup) (hm : e ∈ l) (hk : e.tid = tid0) : List.length  (removeWaiter tid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeWaiter_rz_hh tid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeWaiter, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.tid = tid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeWaiter, List.length_cons, c] at *; omega
theorem removeWaiter_NoDupNat_ri (tid0 : Nat) (l : List SemWaiter) (hn : NoDupNat (l.map (·.tid))) (x : SemWaiter) (h : x ∈ removeWaiter tid0 l) : x ∈ l ∧ x.tid ≠ tid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeWaiter_rk_hh _ l hn x).1 h
theorem List_length_removeWaiter_NoDupNat_rp_hh  (tid0 : Nat) (l : List SemWaiter) (e : SemWaiter) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) : List.length  (removeWaiter tid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeWaiter_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeWaiter_NoDupNat_rp_hh => List.length  (removeWaiter tid0 l), e ∈ l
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
theorem rs (i : Nat) (l : List SemWaiter) : (removeWaiter i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeWaiter]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem rn (i : Nat) (l : List Nat) : (removeNat i l).Sublist l ∧ (i ∈ l → (removeNat i l).length + 1 = l.length) := by
  induction l with
  | nil => exact ⟨List.Sublist.refl _, fun m => (by cases m)⟩
  | cons a t ih => simp only [removeNat]; split
                   · exact ⟨List.sublist_cons_self _ _, fun _ => rfl⟩
                   · rename_i z; refine ⟨ih.1.cons₂ _, fun m => ?_⟩; rcases List.mem_cons.1 m with m | m
                     · exact absurd (by rw [m]; simp) z
                     · exact congrArg (· + 1) (ih.2 m)
theorem uk (i : Nat) (s : SemState) (h : ¬ isKnownTid i s = true) : i ∉ s.holders ∧ ∀ w ∈ s.waitList, w.tid ≠ i := by
  simp only [isKnownTid, Bool.or_eq_true, not_or, List.any_eq_true, beq_iff_eq, not_exists, not_and] at h; exact ⟨fun m => h.1 i m rfl, h.2⟩
theorem gr (s : SemState) (i : Nat) (h : ValidSem s) (k : ¬ isKnownTid i s = true) (c : s.count > 0) : ValidSem { s with count := s.count - 1, holders := s.holders ++ [i], downGrants := s.downGrants + 1 } := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨k1, k2⟩ := uk _ _ k
  refine ⟨na _ _ h1 k1, h2, fun x m w n => ?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun e => ?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
  · rcases List.mem_append.1 m with m | m
    · exact h3 x m w n
    · rw [List.mem_singleton.1 m]; exact k2 w n
  · have := h5 e; omega
theorem step_ok (s : SemState) (o : SemOp) (h : ValidSem s) : ValidSem (stepSem s o) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases o with
  | down i =>
    simp only [stepSem]; split
    · exact h
    · rename_i k; split
      · rename_i c; exact gr s i h k c
      · obtain ⟨k1, k2⟩ := uk _ _ k; refine ⟨h1, by dsimp only; rw [List.map_append]; refine na _ _ h2 fun m => ?_; obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact k2 x m q, fun x m w n => ?_, h4, fun _ => by dsimp only; omega, h6⟩
        rcases List.mem_append.1 n with n | n
        · exact h3 x m w n
        · rw [List.mem_singleton.1 n]; exact fun e => k1 (by dsimp only at e; rw [e]; exact m)
  | downTrylock i =>
    simp only [stepSem]; split
    · exact h
    · rename_i k; split
      · rename_i c; exact gr s i h k c
      · exact h
  | cancelWaiter i =>
    simp only [stepSem]; split
    · exact h
    · have q := rs i s.waitList; exact ⟨h1, ns _ _ h2 (q.map _), fun x m w n => h3 x m w (q.subset n), h4, fun e => h5 fun z => by rw [z] at e; exact e rfl, h6⟩
  | up i =>
    simp only [stepSem]; split
    · exact h
    · rename_i z; have z : i ∈ s.holders := by simpa using z
      obtain ⟨q1, q2⟩ := rn i s.holders; have q2 := q2 z; cases e : s.waitList with
      | nil => exact ⟨ns _ _ h1 q1, by first | trivial | (dsimp only; rw [e]; trivial), fun x m w n => (by first | cases n | (dsimp only at n; rw [e] at n; cases n)), by dsimp only; omega, fun k => (by first | exact absurd rfl k | exact absurd e k), by dsimp only; omega⟩
      | cons w r =>
        rw [e] at h2 h3 h5; have f := h5 (by simp)
        refine ⟨na _ _ (ns _ _ h1 q1) fun m => h3 _ (q1.subset m) w (by simp) rfl, h2.2, fun x m y n => ?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun _ => by simp only [List.length_append, List.length_cons, List.length_nil]; omega, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
        rcases List.mem_append.1 m with m | m
        · exact h3 x (q1.subset m) y (List.mem_cons_of_mem _ n)
        · rw [List.mem_singleton.1 m]; exact fun e => h2.1 (List.mem_map.2 ⟨y, n, e⟩)
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint rs
--nohint rn
--nohint uk
--nohint gr



theorem run_ok (ops : List SemOp) : ∀ s, ValidSem s → ValidSem (runSem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (n : Nat) : ValidSem (initSem n) := by
  first | (simp [ValidSem, initSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]; done) | grind [ValidSem, initSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri] | (simp [ValidSem, initSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]; omega)
theorem reach_ok (n : Nat) (ops : List SemOp) : ValidSem (runSem (initSem n) ops) := run_ok ops _ (init_ok n)
grind_pattern reach_ok => runSem (initSem n) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSem, initSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]; done) | grind [ValidSem, initSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri] | (simp [ValidSem, initSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]; omega))
  · (simp_all [NoDupNat, removeNat, removeWaiter, isKnownTid, initSem, rejSem, stepSem, runSem, ValidSem, semWitness, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]; done)
  · grind [ValidSem, stepSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]
  · grind [ValidSem, stepSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]
  · grind [ValidSem, stepSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]
  · grind [ValidSem, stepSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]
  · grind [ValidSem, stepSem, NoDupNat, removeNat, removeWaiter, isKnownTid, rejSem, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]
  · (simp_all [NoDupNat, removeNat, removeWaiter, isKnownTid, initSem, rejSem, stepSem, runSem, ValidSem, semWitness, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, removeNat, removeWaiter, isKnownTid, initSem, rejSem, stepSem, runSem, ValidSem, semWitness, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, removeNat, removeWaiter, isKnownTid, initSem, rejSem, stepSem, runSem, ValidSem, semWitness, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, removeNat, removeWaiter, isKnownTid, initSem, rejSem, stepSem, runSem, ValidSem, semWitness, removeWaiter_mem, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, removeWaiter_gm, removeWaiter_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_removeWaiter_id, removeWaiter_NoDupNat_ri]; done)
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
