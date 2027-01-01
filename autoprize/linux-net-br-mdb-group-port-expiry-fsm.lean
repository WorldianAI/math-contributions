/-
  AutoPrize (autoprize.org), problem linux-net-br-mdb-group-port-expiry-fsm
  Accepted 2026-12-31, proof id 60203, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem countTemp_append (l m : List MdbEntry) : countTemp (l ++ m) = countTemp l + countTemp m := by
  induction l <;> first | grind [countTemp] | grind (splits := 20) [countTemp, Option.isSome]
theorem updateMdb_len_le (eNew : MdbEntry) (l : List MdbEntry) : (updateMdb eNew l).length ≤ l.length := by
  induction l <;> first | grind [updateMdb] | grind (splits := 20) [updateMdb, Option.isSome]
theorem updateMdb_len_eq (eNew : MdbEntry) (l : List MdbEntry) : (updateMdb eNew l).length = l.length := by
  induction l <;> first | grind [updateMdb] | grind (splits := 20) [updateMdb, Option.isSome]
theorem removeMdb_len_le (g p : Nat) (l : List MdbEntry) : (removeMdb g p l).length ≤ l.length := by
  induction l <;> first | grind [removeMdb] | grind (splits := 20) [removeMdb, Option.isSome]
theorem removeMdb_sub (g p : Nat) (l : List MdbEntry) (x : MdbEntry) (h : x ∈ removeMdb g p l) : x ∈ l := by
  induction l <;> first | grind [removeMdb] | grind (splits := 20) [removeMdb, Option.isSome]
theorem countTemp_removeMdb_le (g p : Nat) (l : List MdbEntry) : countTemp (removeMdb g p l) ≤ countTemp l := by
  induction l <;> first | grind [removeMdb, countTemp] | grind (splits := 20) [removeMdb, countTemp, Option.isSome]
theorem filterLive_len_le (now : Nat) (l : List MdbEntry) : (filterLive now l).length ≤ l.length := by
  induction l <;> first | grind [filterLive] | grind (splits := 20) [filterLive, Option.isSome]
theorem filterLive_sub (now : Nat) (l : List MdbEntry) (x : MdbEntry) (h : x ∈ filterLive now l) : x ∈ l := by
  induction l <;> first | grind [filterLive] | grind (splits := 20) [filterLive, Option.isSome]
theorem countTemp_filterLive_le (now : Nat) (l : List MdbEntry) : countTemp (filterLive now l) ≤ countTemp l := by
  induction l <;> first | grind [filterLive, countTemp] | grind (splits := 20) [filterLive, countTemp, Option.isSome]
theorem filterPerm_len_le  (l : List MdbEntry) : (filterPerm  l).length ≤ l.length := by
  induction l <;> first | grind [filterPerm] | grind (splits := 20) [filterPerm, Option.isSome]
theorem filterPerm_sub  (l : List MdbEntry) (x : MdbEntry) (h : x ∈ filterPerm  l) : x ∈ l := by
  induction l <;> first | grind [filterPerm] | grind (splits := 20) [filterPerm, Option.isSome]
theorem countTemp_filterPerm_le  (l : List MdbEntry) : countTemp (filterPerm  l) ≤ countTemp l := by
  induction l <;> first | grind [filterPerm, countTemp] | grind (splits := 20) [filterPerm, countTemp, Option.isSome]
theorem allLive_cat (k : Nat) (l m : List MdbEntry) : allLive k (l ++ m) ↔ allLive k l ∧ allLive k m := by
  induction l <;> first | grind [allLive] | grind (splits := 20) [allLive, Option.isSome]
theorem allLive_filterLive_p (k : Nat) (q : Nat) (l : List MdbEntry) (h : allLive k l) : allLive k (filterLive q l) := by
  induction l <;> first | grind [allLive, filterLive] | grind (splits := 20) [allLive, filterLive, Option.isSome]
theorem findMdb_gs (g p : Nat) (l : List MdbEntry) (x : MdbEntry) (h : findMdb g p l = some x) : x ∈ l ∧ (x.group == g && x.port == p) := by
  induction l <;> first | grind [findMdb] | grind (splits := 20) [findMdb, Option.isSome]
theorem findMdb_gn (g p : Nat) (l : List MdbEntry) (h : findMdb g p l = none) : ∀ x ∈ l, ¬(x.group == g && x.port == p) := by
  induction l <;> first | grind [findMdb] | grind (splits := 20) [findMdb, Option.isSome]
theorem removeMdb_gm (g p : Nat) (l : List MdbEntry) (x : MdbEntry) (h : x ∈ removeMdb g p l) : x ∈ l := by
  induction l <;> first | grind [removeMdb] | grind (splits := 20) [removeMdb, Option.isSome]
theorem removeMdb_gk (g p : Nat) (l : List MdbEntry) (x : MdbEntry) (h : x ∈ l) (hc : ¬(x.group == g && x.port == p)) : x ∈ removeMdb g p l := by
  induction l <;> first | grind [removeMdb] | grind (splits := 20) [removeMdb, Option.isSome]
theorem removeMdb_findMdb_gl (g p : Nat) (l : List MdbEntry) (h : (findMdb g p l).isSome = true) : (removeMdb g p l).length + 1 = l.length := by
  induction l <;> first | grind [removeMdb, findMdb, Option.isSome] | grind (splits := 20) [removeMdb, findMdb, Option.isSome, Option.isSome]
theorem filterLive_gm (now : Nat) (l : List MdbEntry) (x : MdbEntry) (h : x ∈ filterLive now l) : x ∈ l := by
  induction l <;> first | grind [filterLive] | grind (splits := 20) [filterLive, Option.isSome]
theorem filterLive_gi (now : Nat) (l : List MdbEntry) (x : MdbEntry) : x ∈ filterLive now l ↔ x ∈ l ∧ (x.permanent || decide (now < x.expiry)) := by
  induction l <;> first | grind [filterLive] | grind (splits := 20) [filterLive, Option.isSome]
theorem filterPerm_gm  (l : List MdbEntry) (x : MdbEntry) (h : x ∈ filterPerm  l) : x ∈ l := by
  induction l <;> first | grind [filterPerm] | grind (splits := 20) [filterPerm, Option.isSome]
theorem filterPerm_gi  (l : List MdbEntry) (x : MdbEntry) : x ∈ filterPerm  l ↔ x ∈ l ∧ (x.permanent) := by
  induction l <;> first | grind [filterPerm] | grind (splits := 20) [filterPerm, Option.isSome]
theorem allLive_gp (now : Nat) (l : List MdbEntry) : allLive now l ↔ ∀ x ∈ l, ((x.permanent = true ∨ now < x.expiry)) := by
  induction l <;> first | grind [allLive] | grind (splits := 20) [allLive, Option.isSome]
theorem countExpired_app_add (now : Nat) (l m : List MdbEntry) : countExpired now (l ++ m) = countExpired now l + countExpired now m := by
  induction l <;> first | grind [countExpired] | grind (splits := 20) [countExpired, Option.isSome]
theorem countTemp_app_add  (l m : List MdbEntry) : countTemp  (l ++ m) = countTemp  l + countTemp  m := by
  induction l <;> first | grind [countTemp] | grind (splits := 20) [countTemp, Option.isSome]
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
theorem findMdb_pk_hh (g0 p0 : Nat) (l : List MdbEntry) (e : MdbEntry) (h : findMdb g0 p0 l = some e) : e ∈ l ∧ (e.group == g0 && e.port == p0) := by
  induction l generalizing e with
  | nil => simp [findMdb] at h
  | cons a0 t ih => first | grind [findMdb] | (simp only [findMdb] at h; (repeat' split at h) <;> grind)
grind_pattern findMdb_pk_hh => findMdb g0 p0 l, some e
theorem findMdb_pk (g0 p0 : Nat) (l : List MdbEntry) (e : MdbEntry) (h : findMdb g0 p0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findMdb] at h
  | cons a0 t ih => first | grind [findMdb] | (simp only [findMdb] at h; (repeat' split at h) <;> grind)
theorem countExpired_ml_hh (now0 : Nat) (l : List MdbEntry) (e : MdbEntry) (h : e ∈ l) : countExpired now0 [e] ≤ countExpired now0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countExpired]; omega
                    · have := ih g; simp only [countExpired] at *; omega
grind_pattern countExpired_ml_hh => countExpired now0 l, e ∈ l
theorem countTemp_ml_hh  (l : List MdbEntry) (e : MdbEntry) (h : e ∈ l) : countTemp  [e] ≤ countTemp  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countTemp]; omega
                    · have := ih g; simp only [countTemp] at *; omega
grind_pattern countTemp_ml_hh => countTemp  l, e ∈ l
theorem countTemp_removeMdb_lx_hh  (g0 p0 : Nat) (l : List MdbEntry) : countTemp  (removeMdb g0 p0 l) ≤ countTemp  l := by
  induction l with
  | nil => simp [removeMdb, countTemp]
  | cons a0 t ih => simp only [removeMdb, countTemp]; (repeat' split) <;> simp_all [countTemp] <;> omega
grind_pattern countTemp_removeMdb_lx_hh => countTemp  (removeMdb g0 p0 l)
theorem countExpired_filterLive_cc_hh (now0 : Nat) (l : List MdbEntry) : (filterLive now0 l).length + countExpired now0 l = l.length := by
  induction l with
  | nil => simp [filterLive, countExpired]
  | cons a0 t ih => simp only [filterLive, countExpired]; (repeat' split) <;> simp_all [countExpired] <;> omega
grind_pattern countExpired_filterLive_cc_hh => (filterLive now0 l).length
theorem countTemp_filterLive_lx_hh  (now0 : Nat) (l : List MdbEntry) : countTemp  (filterLive now0 l) ≤ countTemp  l := by
  induction l with
  | nil => simp [filterLive, countTemp]
  | cons a0 t ih => simp only [filterLive, countTemp]; (repeat' split) <;> simp_all [countTemp] <;> omega
grind_pattern countTemp_filterLive_lx_hh => countTemp  (filterLive now0 l)
theorem countExpired_filterPerm_lx_hh (now1 : Nat)  (l : List MdbEntry) : countExpired now1 (filterPerm l) ≤ countExpired now1 l := by
  induction l with
  | nil => simp [filterPerm, countExpired]
  | cons a0 t ih => simp only [filterPerm, countExpired]; (repeat' split) <;> simp_all [countExpired] <;> omega
grind_pattern countExpired_filterPerm_lx_hh => countExpired now1 (filterPerm l)
theorem countTemp_filterPerm_lx_hh   (l : List MdbEntry) : countTemp  (filterPerm l) ≤ countTemp  l := by
  induction l with
  | nil => simp [filterPerm, countTemp]
  | cons a0 t ih => simp only [filterPerm, countTemp]; (repeat' split) <;> simp_all [countTemp] <;> omega
grind_pattern countTemp_filterPerm_lx_hh => countTemp  (filterPerm l)
--auto
theorem hm (g p : Nat) (k : List (Nat × Nat)) : hasKey g p k = true ↔ (g, p) ∈ k := by
  induction k with
  | nil => simp [hasKey]
  | cons a t ih => obtain ⟨x, y⟩ := a; simp only [hasKey, List.mem_cons, Prod.mk.injEq]; split
                   · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; simp [c.1, c.2]
                   · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; rw [ih]; exact ⟨Or.inr, fun z => z.resolve_left (fun w => c ⟨w.1.symm, w.2.symm⟩)⟩
theorem hf (g p : Nat) (k : List (Nat × Nat)) : hasKey g p k = false ↔ (g, p) ∉ k := by rw [← hm]; simp
theorem nk (k : List (Nat × Nat)) : noDupKey k ↔ k.Nodup := by
  induction k with
  | nil => simp [noDupKey]
  | cons a t ih => obtain ⟨x, y⟩ := a; simp only [noDupKey, List.nodup_cons, ih, hf]
theorem em (l : List MdbEntry) : entryKeys l = l.map (fun e => (e.group, e.port)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [entryKeys, ih, List.map_cons]
theorem ns (a l : List MdbEntry) (s : a.Sublist l) (h : noDupKey (entryKeys l)) : noDupKey (entryKeys a) := by
  rw [nk, em] at h ⊢; exact List.Nodup.sublist (s.map _) h
theorem rs (g p : Nat) (l : List MdbEntry) : (removeMdb g p l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeMdb]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem ls (n : Nat) (l : List MdbEntry) : (filterLive n l).Sublist l ∧ (filterLive n l).length + countExpired n l = l.length := by
  induction l with
  | nil => exact ⟨List.Sublist.refl _, rfl⟩
  | cons a t ih => simp only [filterLive, countExpired]; split
                   · simp only [List.length_cons]; exact ⟨ih.1.cons₂ _, by omega⟩
                   · simp only [List.length_cons]; exact ⟨ih.1.cons _, by omega⟩
theorem ps (l : List MdbEntry) : (filterPerm l).Sublist l ∧ (filterPerm l).length + countTemp l = l.length := by
  induction l with
  | nil => exact ⟨List.Sublist.refl _, rfl⟩
  | cons a t ih => simp only [filterPerm, countTemp]; split
                   · simp only [List.length_cons]; exact ⟨ih.1.cons₂ _, by omega⟩
                   · simp only [List.length_cons]; exact ⟨ih.1.cons _, by omega⟩
theorem fk (g p : Nat) (l : List MdbEntry) : findMdb g p l = none ↔ hasKey g p (entryKeys l) = false := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons a t ih => simp only [entryKeys, hasKey, findMdb]; split
                   · exact ⟨fun z => (by cases z), fun z => (by cases z)⟩
                   · exact ih
theorem uk (n : MdbEntry) (l : List MdbEntry) : entryKeys (updateMdb n l) = entryKeys l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateMdb]; split
                   · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; simp only [entryKeys, c.1, c.2]
                   · simp only [entryKeys, ih]
theorem al (w : Nat) (n : MdbEntry) (l : List MdbEntry) (h : allLive w l) (g : n.permanent = true ∨ w < n.expiry) : allLive w (updateMdb n l) := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [updateMdb]; split
                   · exact ⟨g, h.2⟩
                   · exact ⟨h.1, ih h.2⟩
theorem f1 (g p n : Nat) (e : MdbEntry) (q : e.permanent = true) (l : List MdbEntry) (h : findMdb g p l = some e) : findMdb g p (filterLive n l) = some e ∧ findMdb g p (filterPerm l) = some e := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findMdb] at h; split at h
    · rename_i c; cases h; simp only [filterLive, filterPerm, q, Bool.true_or, if_true, findMdb]; exact ⟨if_pos c, if_pos c⟩
    · rename_i c; have := ih h; simp only [filterLive, filterPerm]; constructor
      · split
        · simp only [findMdb]; rw [if_neg c]; exact this.1
        · exact this.1
      · split
        · simp only [findMdb]; rw [if_neg c]; exact this.2
        · exact this.2
theorem f0 (g p n : Nat) (l : List MdbEntry) (h : findMdb g p l = none) : findMdb g p (filterLive n l) = none := by
  rw [fk, hf, em] at h ⊢; exact fun m => h (((ls n l).1.map _).subset m)
theorem f3 (g p n : Nat) (e : MdbEntry) (q : e.permanent = false) (x : e.expiry ≤ n) (l : List MdbEntry) (d : noDupKey (entryKeys l)) (h : findMdb g p l = some e) : findMdb g p (filterLive n l) = none := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findMdb] at h; simp only [filterLive]; split at h
    · rename_i c; cases h; rw [if_neg (by simp [q]; omega)]; apply f0; rw [fk]; simp only [Bool.and_eq_true, beq_iff_eq] at c; rw [← c.1, ← c.2]; exact d.1
    · rename_i c; split
      · simp only [findMdb]; rw [if_neg c]; exact ih d.2 h
      · exact ih d.2 h
theorem f4 (g p : Nat) (n : MdbEntry) (q : ¬ (n.group == g && n.port == p) = true) (l : List MdbEntry) : findMdb g p (updateMdb n l) = findMdb g p l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateMdb]; split
                   · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; simp only [findMdb, c.1, c.2]; rw [if_neg q, if_neg q]
                   · simp only [findMdb, ih]
--nohint hm
--nohint hf
--nohint nk
--nohint em
--nohint ns
--nohint rs
--nohint ls
--nohint ps
--nohint fk
--nohint uk
--nohint al
--nohint f1
--nohint f0
--nohint f3
--nohint f4

set_option maxHeartbeats 0 in
theorem step_ok (s : MdbState) (op : MdbOp) (h : ValidMdb s) : ValidMdb (stepMdb s op) := by
  simp only [ValidMdb] at h
  cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMdb]); (repeat' apply And.intro)))
  · omega
  · omega
  · rw [uk]; exact h.2.2.1
  · grind [findMdb, updateMdb, updateMdb_len_le, updateMdb_len_eq, findMdb_gs, findMdb_gn, findMdb_pk]
  · exact al _ _ _ h.2.2.2.2.1 (Or.inl (by assumption))
  · grind [findMdb, updateMdb, updateMdb_len_le, updateMdb_len_eq, findMdb_gs, findMdb_gn, findMdb_pk]
  · omega
  · omega
  · rw [uk]; exact h.2.2.1
  · grind [findMdb, updateMdb, updateMdb_len_le, updateMdb_len_eq, findMdb_gs, findMdb_gn, findMdb_pk]
  · exact al _ _ _ h.2.2.2.2.1 (Or.inr (by have := h.2.1; show s.now < s.now + s.defaultTtl; omega))
  · grind [findMdb, updateMdb, updateMdb_len_le, updateMdb_len_eq, findMdb_gs, findMdb_gn, findMdb_pk]
  · omega
  · omega
  · exact (fk _ _ _).1 (by assumption)
  · grind [noDupKey, entryKeys, findMdb, findMdb_gs, findMdb_gn, findMdb_pk]
  · assumption
  · grind [findMdb, findMdb_gs, findMdb_gn, findMdb_pk]
  · grind [findMdb, allLive, allLive_cat, findMdb_gs, findMdb_gn, allLive_gp, findMdb_pk]
  · grind [findMdb, findMdb_gs, findMdb_gn, findMdb_pk]
  · omega
  · omega
  · exact (fk _ _ _).1 (by assumption)
  · grind [noDupKey, entryKeys, findMdb, findMdb_gs, findMdb_gn, findMdb_pk]
  · assumption
  · grind [findMdb, findMdb_gs, findMdb_gn, findMdb_pk]
  · grind [findMdb, allLive, allLive_cat, findMdb_gs, findMdb_gn, allLive_gp, findMdb_pk]
  · grind [findMdb, findMdb_gs, findMdb_gn, findMdb_pk]
  · omega
  · omega
  · exact ns _ _ (rs _ _ _) h.2.2.1
  · grind [findMdb, removeMdb, removeMdb_len_le, removeMdb_sub, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, findMdb_pk]
  · grind [findMdb, removeMdb, allLive, removeMdb_len_le, removeMdb_sub, allLive_cat, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, allLive_gp, findMdb_pk]
  · grind [findMdb, removeMdb, removeMdb_len_le, removeMdb_sub, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, findMdb_pk]
  · omega
  · omega
  · exact ns _ _ (ls _ _).1 h.2.2.1
  · grind [filterLive, filterLive_len_le, filterLive_sub, filterLive_gm, filterLive_gi]
  · grind [filterLive, allLive, filterLive_len_le, filterLive_sub, allLive_cat, allLive_filterLive_p, filterLive_gm, filterLive_gi, allLive_gp]
  · rename_i d; have := (ls (s.now + d) s.entries).2; have := h.2.2.2.2.2; omega
  · omega
  · omega
  · exact ns _ _ (ps _).1 h.2.2.1
  · grind [filterPerm, filterPerm_len_le, filterPerm_sub, filterPerm_gm, filterPerm_gi]
  · grind [filterPerm, allLive, filterPerm_len_le, filterPerm_sub, allLive_cat, filterPerm_gm, filterPerm_gi, allLive_gp]
  · have := (ps s.entries).2; have := h.2.2.2.2.2; omega
theorem run_ok (ops : List MdbOp) : ∀ s, ValidMdb s → ValidMdb (runMdb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap ttl : Nat) : ValidMdb (initMdb cap ttl) := by
  first | (simp [ValidMdb, initMdb, hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]; done) | grind [ValidMdb, initMdb, hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk] | (simp [ValidMdb, initMdb, hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]; omega)
theorem reach_ok (cap ttl : Nat) (ops : List MdbOp) : ValidMdb (runMdb (initMdb cap ttl) ops) := run_ok ops _ (init_ok cap ttl)
grind_pattern reach_ok => runMdb (initMdb cap ttl) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMdb, initMdb, hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]; done) | grind [ValidMdb, initMdb, hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk] | (simp [ValidMdb, initMdb, hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]; omega))
  · rename_i s d g p e h f q; exact (f1 _ _ _ _ q _ f).1
  · rename_i s g p e h f q; exact (f1 _ _ 0 _ q _ f).2
  · rename_i s d g p e h f q x; exact f3 _ _ _ _ q x _ h.2.2.1 f
  · rename_i s g1 p1 b g2 p2 h c; have q : ∀ t, ¬ ((⟨g1, p1, b, t⟩ : MdbEntry).group == g2 && (⟨g1, p1, b, t⟩ : MdbEntry).port == p2) = true := by
      intro t; simp only [Bool.and_eq_true, beq_iff_eq]; omega
    simp only [stepMdb]; split
    · exact f4 _ _ _ (q _) _
    · split
      · simp only [findMdb]; rw [if_neg (q 0)]
      · rfl
  · (simp_all [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, initMdb, stepMdb, runMdb, ValidMdb, mdbWitnessOps, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> first | rfl | grind [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> first | rfl | grind [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> first | rfl | grind [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> first | rfl | grind [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMdb]) <;> (repeat' split) <;> first | rfl | grind [hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]))
  · (with_reducible apply run_ok; first | (simp [ValidMdb, initMdb, hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]; done) | grind [ValidMdb, initMdb, hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk] | (simp [ValidMdb, initMdb, hasKey, noDupKey, entryKeys, findMdb, updateMdb, removeMdb, filterLive, countExpired, filterPerm, countTemp, allLive, countTemp_append, updateMdb_len_le, updateMdb_len_eq, removeMdb_len_le, removeMdb_sub, countTemp_removeMdb_le, filterLive_len_le, filterLive_sub, countTemp_filterLive_le, filterPerm_len_le, filterPerm_sub, countTemp_filterPerm_le, allLive_cat, allLive_filterLive_p, findMdb_gs, findMdb_gn, removeMdb_gm, removeMdb_gk, removeMdb_findMdb_gl, filterLive_gm, filterLive_gi, filterPerm_gm, filterPerm_gi, allLive_gp, countExpired_app_add, countTemp_app_add, findMdb_pk]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
