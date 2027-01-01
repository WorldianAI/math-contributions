/-
  AutoPrize (autoprize.org), problem linux-trace-ringbuf-reader-page-swap-overwrite-safe
  Accepted 2026-12-31, proof id 60260, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPage_mem (k : Nat) (l : List PageBuf) (e : PageBuf) (h : findPage k l = some e) : e ∈ l ∧ e.pid = k := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem findPage_none (k : Nat) (l : List PageBuf) (h : findPage k l = none) : ∀ e ∈ l, e.pid ≠ k := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem findPage_isNone (k : Nat) (l : List PageBuf) (h : (findPage k l).isSome = false) : findPage k l = none := by
  induction l <;> first | grind [findPage, Option.isSome] | grind (splits := 20) [findPage, Option.isSome, Option.isSome]
theorem totalStored_findPage_le (k : Nat) (l : List PageBuf) (e : PageBuf) (h : findPage k l = some e) : (e.events.length) ≤ totalStored l := by
  induction l <;> first | grind [findPage, totalStored] | grind (splits := 20) [findPage, totalStored, Option.isSome]
theorem totalStored_append (l m : List PageBuf) : totalStored (l ++ m) = totalStored l + totalStored m := by
  induction l <;> first | grind [totalStored] | grind (splits := 20) [totalStored, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updatePage_len_le (pid : Nat) (fn : PageBuf → PageBuf) (l : List PageBuf) : (updatePage pid fn l).length ≤ l.length := by
  induction l <;> first | grind [updatePage] | grind (splits := 20) [updatePage, Option.isSome]
theorem updatePage_len_eq (pid : Nat) (fn : PageBuf → PageBuf) (l : List PageBuf) : (updatePage pid fn l).length = l.length := by
  induction l <;> first | grind [updatePage] | grind (splits := 20) [updatePage, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findPage_gs (pid : Nat) (l : List PageBuf) (x : PageBuf) (h : findPage pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem findPage_gn (pid : Nat) (l : List PageBuf) (h : findPage pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem SortedNat_so (a : Nat) (l : List Nat) : SortedNat (a :: l) ↔ (∀ x ∈ l, a ≤ x) ∧ SortedNat l := by
  induction l generalizing a <;> first | grind [SortedNat] | grind (splits := 20) [SortedNat, Option.isSome]
theorem SortedNat_st (a : Nat) (l : List Nat) (h : SortedNat (a :: l)) : SortedNat l := by
  induction l <;> first | grind [SortedNat] | grind (splits := 20) [SortedNat, Option.isSome]
theorem SortedNat_sa (b : Nat) (l : List Nat) (h : SortedNat l) (h2 : ∀ x ∈ l, x ≤ b) : SortedNat (l ++ [b]) := by
  induction l <;> first | grind [SortedNat, SortedNat_so] | grind (splits := 20) [SortedNat, SortedNat_so, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem totalStored_app_add  (l m : List PageBuf) : totalStored  (l ++ m) = totalStored  l + totalStored  m := by
  induction l <;> first | grind [totalStored] | grind (splits := 20) [totalStored, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem totalStored_findPage_fle  (k0 : Nat) (l0 : List PageBuf) (e0 : PageBuf) (h : findPage k0 l0 = some e0) : e0.events.length ≤ totalStored l0 := by
  induction l0 with
  | nil => simp [findPage] at h
  | cons a0 t0 ih =>
    simp only [findPage] at h; split at h
    · cases h; simp only [totalStored]; omega
    · have := ih h; simp only [totalStored]; omega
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
theorem updatePage_yw (pid0 : Nat) (fn0 : PageBuf → PageBuf) (l : List PageBuf) (x : PageBuf) (h : x ∈ updatePage pid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updatePage] at h
  | cons a0 t ih => simp only [updatePage] at h; grind
theorem updatePage_yz_hh (pid0 : Nat) (fn0 : PageBuf → PageBuf) (l : List PageBuf) (h : ∀ y ∈ l, y.pid ≠ pid0) : updatePage pid0 fn0 l = l := by
  induction l with
  | nil => simp [updatePage]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updatePage, *]
theorem updatePage_pid_yk_hh (pid0 : Nat) (fn0 : PageBuf → PageBuf) (l : List PageBuf) (hf : ∀ y, (fn0 y).pid = y.pid) (hn : (l.map (·.pid)).Nodup) (x : PageBuf) (h : x ∈ updatePage pid0 fn0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updatePage] at h
  | cons a0 t ih => have hz := updatePage_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updatePage] at h; grind
theorem totalStored_updatePage_ym_hh  (pid0 : Nat) (fn0 : PageBuf → PageBuf) (l : List PageBuf) (e : PageBuf) (hn : (l.map (·.pid)).Nodup) (hm : e ∈ l) (hk : e.pid = pid0) : totalStored  (updatePage pid0 fn0 l) + totalStored  [e] = totalStored  l + totalStored  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updatePage_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updatePage, totalStored, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pid = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updatePage, totalStored, c] at *; omega
theorem updatePage_findPage_fs (pid0 : Nat) (fn0 : PageBuf → PageBuf) (l : List PageBuf) (hf : ∀ y, (fn0 y).pid = y.pid) : findPage pid0 (updatePage pid0 fn0 l) = (findPage pid0 l).map fn0 := by
  induction l with
  | nil => simp [updatePage, findPage]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> simp [updatePage, findPage, c, hf, ih]
theorem updatePage_findPage_fo (pid0 : Nat) (fn0 : PageBuf → PageBuf) (l : List PageBuf) (j : Nat) (hf : ∀ y, (fn0 y).pid = y.pid) (hj : j ≠ pid0) : findPage j (updatePage pid0 fn0 l) = findPage j l := by
  induction l with
  | nil => simp [updatePage, findPage]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> by_cases c2 : a0.pid = j <;> first | (simp [updatePage, findPage, c, c2, hf, ih]; done) | (simp [updatePage, findPage, c, c2, hf, ih] <;> simp_all; done) | grind [updatePage, findPage]
theorem findPage_pk_hh (pid0 : Nat) (l : List PageBuf) (e : PageBuf) (h : findPage pid0 l = some e) : e ∈ l ∧ (e.pid == pid0) := by
  induction l generalizing e with
  | nil => simp [findPage] at h
  | cons a0 t ih => first | grind [findPage] | (simp only [findPage] at h; (repeat' split at h) <;> grind)
grind_pattern findPage_pk_hh => findPage pid0 l, some e
theorem findPage_pk (pid0 : Nat) (l : List PageBuf) (e : PageBuf) (h : findPage pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findPage] at h
  | cons a0 t ih => first | grind [findPage] | (simp only [findPage] at h; (repeat' split at h) <;> grind)
theorem totalStored_ml_hh  (l : List PageBuf) (e : PageBuf) (h : e ∈ l) : totalStored  [e] ≤ totalStored  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalStored]; omega
                    · have := ih g; simp only [totalStored] at *; omega
grind_pattern totalStored_ml_hh => totalStored  l, e ∈ l
theorem updatePage_mp_hh (pid0 : Nat) (fn0 : PageBuf → PageBuf) (l : List PageBuf) : updatePage pid0 fn0 l = l.map (fun y => (if y.pid == pid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updatePage, List.map_cons, ih]
theorem updatePage_mp_e_hh (pid0 : Nat) (fn0 : PageBuf → PageBuf) (l : List PageBuf) (x : PageBuf) (h : x ∈ updatePage pid0 fn0 l) : ∃ y ∈ l, x = (if y.pid == pid0 then fn0 y else y) := by
  rw [updatePage_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updatePage_mp_e_hh => x ∈ updatePage pid0 fn0 l
theorem SortedNat_pw_hh (l : List Nat) : SortedNat l ↔ l.Pairwise (fun uu vv => uu ≤ vv) := by
  induction l with
  | nil => simp [SortedNat]
  | cons a t ih => first | (simp only [SortedNat, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedNat]
    | cons c u =>
      simp only [SortedNat] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedNat_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : SortedNat l) : SortedNat m := by
  rw [SortedNat_pw_hh] at *; exact h2.sublist h
theorem SortedNat_tail_sq (l : List Nat) (h : SortedNat l) : SortedNat l.tail := SortedNat_sl_hh _ _ (List.tail_sublist _) h
theorem SortedNat_dropLast_sq (l : List Nat) (h : SortedNat l) : SortedNat l.dropLast := SortedNat_sl_hh _ _ (List.dropLast_sublist _) h
--auto
--inv V2
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem so (l : List Nat) (h : l.Pairwise (· ≤ ·)) : SortedNat l := by
  induction l with
  | nil => trivial
  | cons a t ih => rw [List.pairwise_cons] at h; cases t with
    | nil => trivial
    | cons b r => exact ⟨h.1 b (by simp), ih h.2⟩
theorem gp (k : Nat) (l : List PageBuf) (n : (l.map (·.pid)).Nodup) (p : PageBuf) (m : p ∈ l) (e : p.pid = k) : findPage k l = some p := by
  induction l with
  | nil => cases m
  | cons a t ih => rw [List.map_cons, List.nodup_cons] at n; simp only [findPage]; rcases List.mem_cons.1 m with m | m
                   · subst m; rw [if_pos (by simpa using e)]
                   · rw [if_neg (by simp only [beq_iff_eq]; exact fun y => n.1 (List.mem_map.2 ⟨p, m, e.trans y.symm⟩))]; exact ih n.2 m
theorem pg (k : Nat) (l : List PageBuf) (p : PageBuf) (h : findPage k l = some p) : p ∈ l ∧ p.pid = k := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findPage] at h; split at h
                   · rename_i z; cases h; exact ⟨by simp, by simpa using z⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem ma (k : Nat) (f : PageBuf → PageBuf) (hf : ∀ p, (f p).pid = p.pid) (l : List PageBuf) : (updatePage k f l).map (·.pid) = l.map (·.pid) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updatePage, List.map_cons, ih]; split <;> simp only [hf]
theorem mu (k : Nat) (f : PageBuf → PageBuf) (l : List PageBuf) (q : PageBuf) (m : q ∈ updatePage k f l) : q ∈ l ∨ ∃ p ∈ l, p.pid = k ∧ q = f p := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [updatePage] at m; rcases List.mem_cons.1 m with m | m
                   · split at m
                     · rename_i z; exact Or.inr ⟨a, by simp, by simpa using z, m⟩
                     · exact Or.inl (by rw [m]; simp)
                   · rcases ih m with i | ⟨p, i, j⟩
                     · exact Or.inl (List.mem_cons_of_mem _ i)
                     · exact Or.inr ⟨p, List.mem_cons_of_mem _ i, j⟩
theorem fo (j k : Nat) (f : PageBuf → PageBuf) (hf : ∀ p, (f p).pid = p.pid) (l : List PageBuf) (h : j ≠ k) : findPage j (updatePage k f l) = findPage j l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [updatePage, findPage]; by_cases z : a.pid = k
    · rw [if_pos (show (a.pid == k) = true by simpa using z), if_neg (by simp only [hf, beq_iff_eq]; omega), if_neg (by simp only [beq_iff_eq]; omega)]; exact ih
    · rw [if_neg (show ¬ (a.pid == k) = true by simpa using z), ih]
theorem un (k : Nat) (f : PageBuf → PageBuf) (l : List PageBuf) (h : k ∉ l.map (·.pid)) : updatePage k f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, List.mem_cons, not_or] at h; simp only [updatePage]; rw [if_neg (by simp only [beq_iff_eq]; exact fun e => h.1 e.symm), ih h.2]
theorem tu (k : Nat) (f : PageBuf → PageBuf) (l : List PageBuf) (n : (l.map (·.pid)).Nodup) (p : PageBuf) (h : findPage k l = some p) : totalStored (updatePage k f l) + p.events.length = totalStored l + (f p).events.length := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at n; simp only [findPage] at h; simp only [updatePage]; split at h
    · rename_i z; have z1 : a.pid = k := by simpa using z
      cases h; rw [if_pos z, un k f t (by rw [← z1]; exact n.1)]; simp only [totalStored]; omega
    · rename_i z; rw [if_neg z]; have := ih n.2 h; simp only [totalStored]; omega
theorem fe (k : Nat) (l : List PageBuf) (h : k ∈ l.map (·.pid)) (n : (l.map (·.pid)).Nodup) : ∃ p, findPage k l = some p := by
  obtain ⟨p, m, e⟩ := List.mem_map.1 h; exact ⟨p, gp k l n p m e⟩
theorem nx (l : List Nat) (n : l.Nodup) (i j a b : Nat) (h : l[i]? = some a) (g : l[j]? = some b) (e : i ≠ j) : b ≠ a := by
  intro y; subst y; have il : i < l.length := (List.getElem?_eq_some_iff.1 h).1
  exact e ((List.getElem?_inj il n).1 (h.trans g.symm))
def GP (c t : Nat) (p : PageBuf) : Prop := p.events.length ≤ c ∧ p.events.Pairwise (· ≤ ·) ∧ ∀ e ∈ p.events, e ≤ t
def EM (r : List Nat) (c : Nat) (l : List PageBuf) : Prop := ∀ j k, c < j → r[j]? = some k → ∀ p, findPage k l = some p → p.events = []
def V2 (s : RbState) : Prop := 0 < s.pageCap ∧ (s.pages.map (·.pid)).Nodup ∧ (s.readerPage :: s.writerRing).Nodup ∧ (s.readerPage :: s.writerRing).length = s.pages.length ∧
  s.commitIdx < s.writerRing.length ∧ (∀ p ∈ s.pages, GP s.pageCap s.lastTs p) ∧ totalStored s.pages + s.consumedTotal + s.overwrittenTotal = s.writtenTotal ∧
  (∀ k ∈ s.readerPage :: s.writerRing, k ∈ s.pages.map (·.pid)) ∧ EM s.writerRing s.commitIdx s.pages
theorem v2 (s : RbState) (h : V2 s) : ValidRb s := by
  obtain ⟨_, _, a, b, c, d, e, _⟩ := h
  exact ⟨(List.nodup_cons.1 a).1, (nn _).2 a, b, c, fun p m => ⟨(d p m).1, so _ (d p m).2.1⟩, e⟩
theorem ug (k c t t' : Nat) (f : PageBuf → PageBuf) (l : List PageBuf) (n : (l.map (·.pid)).Nodup) (p : PageBuf) (h : findPage k l = some p) (e : t ≤ t') (g : ∀ p ∈ l, GP c t p) (z : GP c t' (f p)) : ∀ q ∈ updatePage k f l, GP c t' q := by
  intro q m; rcases mu k f l q m with m | ⟨r, m, i, j⟩
  · have w := g q m; exact ⟨w.1, w.2.1, fun e' m' => Nat.le_trans (w.2.2 e' m') e⟩
  · have := gp k l n r m i; rw [h] at this; cases this; rw [j]; exact z
theorem lu (k : Nat) (f : PageBuf → PageBuf) (l : List PageBuf) : (updatePage k f l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updatePage, List.length_cons, ih]
theorem step_ok (s : RbState) (op : RbOp) (h : V2 s) : V2 (stepRb s op) := by
  have h0 := h; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hr := List.nodup_cons.1 h3
  cases op with
  | writeEvent ts =>
    simp only [stepRb]; split
    · exact h0
    · rename_i z; have z : s.lastTs ≤ ts := by simp only [decide_eq_true_eq] at z; omega
      split
      · exact h0
      · rename_i k ek; split
        · exact h0
        · rename_i p ep; have gp0 := h6 p (pg _ _ _ ep).1; split
          · rename_i y; have y : p.events.length < s.pageCap := by simpa using y
            have T := tu k (fun p => { p with events := p.events ++ [ts] }) s.pages h2 p ep
            simp only [List.length_append, List.length_singleton] at T
            refine ⟨h1, ?_, h3, ?_, h5, ?_, ?_, ?_, ?_⟩
            · show ((updatePage k _ s.pages).map (·.pid)).Nodup; rw [ma k (fun p => { p with events := p.events ++ [ts] }) (fun _ => rfl)]; exact h2
            · exact h4.trans (lu _ _ _).symm
            · refine ug k _ _ _ _ _ h2 p ep z h6 ⟨?_, ?_, ?_⟩
              · show (p.events ++ [ts]).length ≤ _; simp; omega
              · refine List.pairwise_append.2 ⟨gp0.2.1, by simp, fun a m b k => ?_⟩; rw [List.mem_singleton.1 k]; exact Nat.le_trans (gp0.2.2 a m) z
              · intro e m; rcases List.mem_append.1 m with m | m
                · exact Nat.le_trans (gp0.2.2 e m) z
                · rw [List.mem_singleton.1 m]; exact Nat.le_refl _
            · show totalStored (updatePage k _ s.pages) + s.consumedTotal + s.overwrittenTotal = s.writtenTotal + 1; omega
            · show ∀ j ∈ _, j ∈ (updatePage k _ s.pages).map (·.pid); rw [ma k (fun p => { p with events := p.events ++ [ts] }) (fun _ => rfl)]; exact h8
            · intro j q l1 l2 r l3; rw [show findPage q _ = _ from fo q k (fun p => { p with events := p.events ++ [ts] }) (fun _ => rfl) s.pages (nx _ hr.2 _ _ _ _ ek l2 (Nat.ne_of_lt l1))] at l3; exact h9 j q l1 l2 r l3
          · split
            · split
              · exact h0
              · rename_i k' ek'; obtain ⟨p', ep'⟩ := fe k' s.pages (h8 k' (List.mem_cons_of_mem _ (List.mem_of_getElem? ek'))) h2
                have em := h9 _ _ (Nat.lt_succ_self _) ek' p' ep'
                have T := tu k' (fun p => { p with events := p.events ++ [ts] }) s.pages h2 p' ep'
                simp only [List.length_append, List.length_singleton] at T
                refine ⟨h1, ?_, h3, ?_, (List.getElem?_eq_some_iff.1 ek').1, ?_, ?_, ?_, ?_⟩
                · show ((updatePage k' _ s.pages).map (·.pid)).Nodup; rw [ma k' (fun p => { p with events := p.events ++ [ts] }) (fun _ => rfl)]; exact h2
                · exact h4.trans (lu _ _ _).symm
                · refine ug k' _ _ _ _ _ h2 p' ep' z h6 ?_; show GP _ _ { p' with events := p'.events ++ [ts] }; rw [em]
                  exact ⟨h1, by simp, fun e m => by rw [List.mem_singleton.1 m]; exact Nat.le_refl _⟩
                · show totalStored (updatePage k' _ s.pages) + s.consumedTotal + s.overwrittenTotal = s.writtenTotal + 1; omega
                · show ∀ j ∈ _, j ∈ (updatePage k' _ s.pages).map (·.pid); rw [ma k' (fun p => { p with events := p.events ++ [ts] }) (fun _ => rfl)]; exact h8
                · intro j q l1 l2 r l3; rw [show findPage q _ = _ from fo q k' (fun p => { p with events := p.events ++ [ts] }) (fun _ => rfl) s.pages (nx _ hr.2 _ _ _ _ ek' l2 (Nat.ne_of_lt l1))] at l3; exact h9 j q (Nat.lt_of_succ_lt l1) l2 r l3
            · split
              · split
                · exact h0
                · rename_i a rest er; rw [er] at h3 h4 h8
                  obtain ⟨p', ep'⟩ := fe a s.pages (h8 a (by simp)) h2
                  have T := tu a (fun p => { p with events := [ts] }) s.pages h2 p' ep'
                  simp only [List.length_singleton] at T
                  have PP : (s.readerPage :: (rest ++ [a])).Perm (s.readerPage :: a :: rest) := (List.perm_append_singleton a rest).cons _
                  simp only [ep']; refine ⟨h1, ?_, PP.nodup_iff.2 h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · show ((updatePage a _ s.pages).map (·.pid)).Nodup; rw [ma a (fun p => { p with events := [ts] }) (fun _ => rfl)]; exact h2
                  · exact PP.length_eq.trans (h4.trans (lu _ _ _).symm)
                  · show rest.length < (rest ++ [a]).length; simp
                  · exact ug a _ _ _ _ _ h2 p' ep' z h6 ⟨h1, by simp, fun e m => by rw [List.mem_singleton.1 m]; exact Nat.le_refl _⟩
                  · show totalStored (updatePage a _ s.pages) + s.consumedTotal + (s.overwrittenTotal + p'.events.length) = s.writtenTotal + 1; omega
                  · show ∀ j ∈ s.readerPage :: (rest ++ [a]), j ∈ (updatePage a _ s.pages).map (·.pid); rw [ma a (fun p => { p with events := [ts] }) (fun _ => rfl)]; exact fun j m => h8 j (PP.mem_iff.1 m)
                  · intro j q l1 l2 r l3; have := (List.getElem?_eq_some_iff.1 l2).1; have l1 : rest.length < j := l1
                    have this : j < (rest ++ [a]).length := this
                    simp at this; omega
              · exact h0
  | consumeEvent =>
    simp only [stepRb]; split
    · exact h0
    · rename_i p ep; have gp0 := h6 p (pg _ _ _ ep).1; split
      · rename_i e es ee; rw [GP, ee, List.pairwise_cons] at gp0
        have T := tu s.readerPage (fun p => { p with events := es }) s.pages h2 p ep
        rw [ee] at T; simp only [List.length_cons] at T gp0
        refine ⟨h1, ?_, h3, ?_, h5, ?_, ?_, ?_, ?_⟩
        · show ((updatePage s.readerPage _ s.pages).map (·.pid)).Nodup; rw [ma _ (fun p => { p with events := es }) (fun _ => rfl)]; exact h2
        · exact h4.trans (lu _ _ _).symm
        · exact ug _ _ _ _ _ _ h2 p ep (Nat.le_refl _) h6 ⟨Nat.le_of_succ_le gp0.1, gp0.2.1.2, fun x m => gp0.2.2 x (List.mem_cons_of_mem _ m)⟩
        · show totalStored (updatePage s.readerPage _ s.pages) + (s.consumedTotal + 1) + s.overwrittenTotal = s.writtenTotal; omega
        · show ∀ j ∈ _, j ∈ (updatePage s.readerPage _ s.pages).map (·.pid); rw [ma _ (fun p => { p with events := es }) (fun _ => rfl)]; exact h8
        · intro j q l1 l2 r l3; rw [show findPage q _ = _ from fo q s.readerPage (fun p => { p with events := es }) (fun _ => rfl) s.pages (fun y => hr.1 (y ▸ List.mem_of_getElem? l2))] at l3; exact h9 j q l1 l2 r l3
      · rename_i ee; split
        · exact h0
        · rename_i a rest er; rw [er] at h3 h4 h5 h8 h9 hr
          have hn := List.nodup_cons.1 hr.2
          have ra : s.readerPage ≠ a := fun y => hr.1 (by rw [y]; simp)
          split
          · exact h0
          · rename_i hp ehp; split
            · exact h0
            · rename_i e es ee'; have g1 := h6 hp (pg _ _ _ ehp).1; rw [GP, ee', List.pairwise_cons] at g1
              have T := tu a (fun p => { p with events := es }) s.pages h2 hp ehp
              rw [ee'] at T; simp only [List.length_cons] at T g1
              have K : ∀ r c, (a :: r).Perm (s.readerPage :: a :: rest) → c < r.length → EM r c (updatePage a (fun p => { p with events := es }) s.pages) → V2 { s with readerPage := a, writerRing := r, commitIdx := c, pages := updatePage a (fun p => { p with events := es }) s.pages, consumedTotal := s.consumedTotal + 1, swapTotal := s.swapTotal + 1, lastConsumedTs := some e } := by
                intro r c PP cl E; refine ⟨h1, ?_, PP.nodup_iff.2 h3, ?_, cl, ?_, ?_, ?_, E⟩
                · show ((updatePage a _ s.pages).map (·.pid)).Nodup; rw [ma _ (fun p => { p with events := es }) (fun _ => rfl)]; exact h2
                · exact PP.length_eq.trans (h4.trans (lu _ _ _).symm)
                · exact ug _ _ _ _ _ _ h2 hp ehp (Nat.le_refl _) h6 ⟨Nat.le_of_succ_le g1.1, g1.2.1.2, fun x m => g1.2.2 x (List.mem_cons_of_mem _ m)⟩
                · show totalStored (updatePage a _ s.pages) + (s.consumedTotal + 1) + s.overwrittenTotal = s.writtenTotal; omega
                · show ∀ j ∈ a :: r, j ∈ (updatePage a _ s.pages).map (·.pid); rw [ma _ (fun p => { p with events := es }) (fun _ => rfl)]; exact fun j m => h8 j (PP.mem_iff.1 m)
              by_cases c0 : s.commitIdx = 0
              · simp only [c0, beq_self_eq_true, if_true]
                refine K _ _ (List.Perm.swap _ _ _) (Nat.succ_pos _) (fun j q l1 l2 r l3 => ?_)
                cases j with
                | zero => exact absurd l1 (Nat.lt_irrefl _)
                | succ j =>
                  have l2 : rest[j]? = some q := by simpa using l2
                  rw [fo q a (fun p => { p with events := es }) (fun _ => rfl) s.pages (fun y => hn.1 (y ▸ List.mem_of_getElem? l2))] at l3
                  exact h9 (j + 1) q (by omega) (by simpa using l2) r l3
              · have c0' : ¬ (s.commitIdx == 0) = true := by simpa using c0
                simp only [if_neg c0']
                have h5 : s.commitIdx < rest.length + 1 := h5
                refine K _ _ (((List.perm_append_singleton _ _).cons a).trans (List.Perm.swap _ _ _)) (by simp; omega) (fun j q l1 l2 r l3 => ?_)
                by_cases jl : j < rest.length
                · rw [List.getElem?_append_left jl] at l2
                  rw [fo q a (fun p => { p with events := es }) (fun _ => rfl) s.pages (fun y => hn.1 (y ▸ List.mem_of_getElem? l2))] at l3
                  exact h9 (j + 1) q (by omega) (by simpa using l2) r l3
                · have := (List.getElem?_eq_some_iff.1 l2).1; simp at this
                  have jj : j = rest.length := by omega
                  subst jj; have l2 : s.readerPage = q := by simpa using l2
                  subst l2; rw [fo _ a (fun p => { p with events := es }) (fun _ => rfl) s.pages ra, ep] at l3; cases l3; exact ee
theorem ip (n : Nat) : (initPagesAux n).map (·.pid) = List.range n ∧ totalStored (initPagesAux n) = 0 ∧ ∀ p ∈ initPagesAux n, p.events = [] := by
  have A : ∀ a b, totalStored (a ++ b) = totalStored a + totalStored b := by
    intro a b; induction a with
    | nil => simp [totalStored]
    | cons x t ih => simp only [List.cons_append, totalStored, ih, Nat.add_assoc]
  induction n with
  | zero => exact ⟨rfl, rfl, fun p m => (by cases m)⟩
  | succ n ih => refine ⟨?_, ?_, fun p m => ?_⟩
                 · simp only [initPagesAux, List.map_append, List.map_cons, List.map_nil, ih.1, List.range_succ]
                 · simp only [initPagesAux, A, ih.2.1]; rfl
                 · rcases List.mem_append.1 m with m | m
                   · exact ih.2.2 p m
                   · rw [List.mem_singleton.1 m]
theorem rr (k : Nat) : ∀ a, rangeFrom a k = List.range' a k := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => intro a; simp only [rangeFrom, ih, List.range'_succ]
theorem ii (n c : Nat) (o : Bool) (h : 3 ≤ n) (g : 0 < c) : V2 (initRb n c o) := by
  have q := ip n; have L : (initPagesAux n).length = n := by have := congrArg List.length q.1; simpa using this
  refine ⟨g, ?_, ?_, ?_, ?_, fun p m => ?_, ?_, fun k m => ?_, fun j k _ _ p e => q.2.2 p (pg _ _ _ e).1⟩
  · show ((initPagesAux n).map (·.pid)).Nodup; rw [q.1]; exact List.nodup_range
  · show (0 :: rangeFrom 1 (n - 1)).Nodup; rw [rr, List.nodup_cons]; exact ⟨by simp [List.mem_range'_1], List.nodup_range'⟩
  · show (0 :: rangeFrom 1 (n - 1)).length = (initPagesAux n).length; rw [rr, L]; simp; omega
  · show 0 < (rangeFrom 1 (n - 1)).length; rw [rr]; simp; omega
  · rw [GP, q.2.2 p m]; exact ⟨Nat.zero_le _, by simp, fun e m => (by cases m)⟩
  · show totalStored (initPagesAux n) + 0 + 0 = 0; rw [q.2.1]
  · show k ∈ (initPagesAux n).map (·.pid); have m : k ∈ 0 :: rangeFrom 1 (n - 1) := m
    rw [q.1, List.mem_range]; rw [rr, List.mem_cons, List.mem_range'_1] at m; omega
theorem o1 (s : RbState) (op : RbOp) (h : s.overwrite = false ∧ s.overwrittenTotal = 0) : (stepRb s op).overwrite = false ∧ (stepRb s op).overwrittenTotal = 0 := by
  obtain ⟨a, b⟩ := h
  cases op <;> simp only [stepRb] <;> repeat' split
  all_goals first | exact ⟨a, b⟩ | (exfalso; simp_all; done)
theorem o2 (ops : List RbOp) : ∀ s : RbState, s.overwrite = false ∧ s.overwrittenTotal = 0 → (runRb s ops).overwrittenTotal = 0 := by
  induction ops with
  | nil => exact fun s h => h.2
  | cons a t ih => exact fun s h => ih _ (o1 s a h)
--nohint
--nohint nn
--nohint so
--nohint gp
--nohint pg
--nohint ma
--nohint mu
--nohint fo
--nohint un
--nohint tu
--nohint fe
--nohint nx
--nohint GP
--nohint EM
--nohint V2
--nohint v2
--nohint ug
--nohint lu
--nohint ip
--nohint rr
--nohint ii
--nohint o1
--nohint o2



theorem run_ok (ops : List RbOp) : ∀ s, V2 s → V2 (runRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n c o ops h g m; have q := v2 _ (run_ok ops _ (ii n c o h g)); exact q.1 m
  · rename_i n c o ops h g m; have q := v2 _ (run_ok ops _ (ii n c o h g)); exact q.2.1.1 m
  · rename_i n c o ops h g ; have q := v2 _ (run_ok ops _ (ii n c o h g)); exact q.2.1.2
  · rename_i n c o ops h g ; have q := v2 _ (run_ok ops _ (ii n c o h g)); exact q.2.2.1
  · rename_i n c o ops h g ; have q := v2 _ (run_ok ops _ (ii n c o h g)); exact q.2.2.2.1
  · rename_i n c o ops h g p m; have q := v2 _ (run_ok ops _ (ii n c o h g)); exact (q.2.2.2.2.1 p m).1
  · rename_i n c o ops h g p m; have q := v2 _ (run_ok ops _ (ii n c o h g)); exact (q.2.2.2.2.1 p m).2
  · rename_i n c o ops h g ; have q := v2 _ (run_ok ops _ (ii n c o h g)); exact q.2.2.2.2.2
  · grind [V2, stepRb, NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq]
  · grind [V2, stepRb, NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq]
  · exact o2 _ _ ⟨rfl, rfl⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedNat, initPagesAux, rangeFrom, findPage, updatePage, totalStored, ValidRb, findPage_mem, findPage_none, findPage_isNone, totalStored_findPage_le, totalStored_append, NoDupNat_append, updatePage_len_le, updatePage_len_eq, NoDupNat_app, NoDupNat_cat, findPage_gs, findPage_gn, SortedNat_so, SortedNat_st, SortedNat_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalStored_app_add, totalStored_findPage_fle, updatePage_yw, updatePage_findPage_fs, updatePage_findPage_fo, findPage_pk, SortedNat_tail_sq, SortedNat_dropLast_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
