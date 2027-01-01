/-
  AutoPrize (autoprize.org), problem linux-mm-swap-state-xarray-injectivity-writeback-evict
  Accepted 2026-12-31, proof id 60152, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFolio_mem (k : Nat) (l : List SwapFolio) (e : SwapFolio) (h : findFolio k l = some e) : e ∈ l ∧ e.folioId = k := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem findFolio_none (k : Nat) (l : List SwapFolio) (h : findFolio k l = none) : ∀ e ∈ l, e.folioId ≠ k := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem findFolio_isNone (k : Nat) (l : List SwapFolio) (h : (findFolio k l).isSome = false) : findFolio k l = none := by
  induction l <;> first | grind [findFolio, Option.isSome] | grind (splits := 20) [findFolio, Option.isSome, Option.isSome]
theorem findFolio_uniq (l : List SwapFolio) (e : SwapFolio) (hn : NoDupFolios l) (h : e ∈ l) : findFolio e.folioId l = some e := by
  induction l <;> first | grind [findFolio, NoDupFolios] | grind (splits := 20) [findFolio, NoDupFolios, Option.isSome]
theorem updFolio_mem (k : Nat) (fn : SwapFolio → SwapFolio) (l : List SwapFolio) (x : SwapFolio) (h : x ∈ updFolio k fn l) : x ∈ l ∨ ∃ e, findFolio k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFolio, updFolio] | grind (splits := 20) [findFolio, updFolio, Option.isSome]
theorem updFolio_same (k : Nat) (fn : SwapFolio → SwapFolio) (l : List SwapFolio) (hf : ∀ e, (fn e).folioId = e.folioId) : findFolio k (updFolio k fn l) = (findFolio k l).map fn := by
  induction l <;> first | grind [findFolio, updFolio] | grind (splits := 20) [findFolio, updFolio, Option.isSome]
theorem updFolio_other (k j : Nat) (fn : SwapFolio → SwapFolio) (l : List SwapFolio) (hf : ∀ e, (fn e).folioId = e.folioId) (h : j ≠ k) : findFolio j (updFolio k fn l) = findFolio j l := by
  induction l <;> first | grind [findFolio, updFolio] | grind (splits := 20) [findFolio, updFolio, Option.isSome]
theorem updFolio_memk (k : Nat) (fn : SwapFolio → SwapFolio) (l : List SwapFolio) (x : SwapFolio) (hf : ∀ e, (fn e).folioId = e.folioId) (hn : NoDupFolios l) (h : x ∈ updFolio k fn l) : (x ∈ l ∧ x.folioId ≠ k) ∨ ∃ e, findFolio k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFolio, updFolio, NoDupFolios, updFolio_mem, findFolio_mem] | grind (splits := 20) [findFolio, updFolio, NoDupFolios, updFolio_mem, findFolio_mem, Option.isSome]
theorem updFolio_length (k : Nat) (fn : SwapFolio → SwapFolio) (l : List SwapFolio) : (updFolio k fn l).length = l.length := by
  induction l <;> first | grind [updFolio] | grind (splits := 20) [updFolio, Option.isSome]
theorem NoDupFolios_updFolio (k : Nat) (fn : SwapFolio → SwapFolio) (l : List SwapFolio) (hf : ∀ e, (fn e).folioId = e.folioId) (h : NoDupFolios l) : NoDupFolios (updFolio k fn l) := by
  induction l <;> first | grind [updFolio, NoDupFolios, findFolio_mem, updFolio_mem] | grind (splits := 20) [updFolio, NoDupFolios, findFolio_mem, updFolio_mem, Option.isSome]
theorem remFolio_mem (k : Nat) (l : List SwapFolio) (x : SwapFolio) (h : x ∈ remFolio k l) : x ∈ l := by
  induction l <;> first | grind [remFolio] | grind (splits := 20) [remFolio, Option.isSome]
theorem NoDupFolios_remFolio (k : Nat) (l : List SwapFolio) (h : NoDupFolios l) : NoDupFolios (remFolio k l) := by
  induction l <;> first | grind [remFolio, NoDupFolios, remFolio_mem] | grind (splits := 20) [remFolio, NoDupFolios, remFolio_mem, Option.isSome]
theorem remFolio_ne (k : Nat) (l : List SwapFolio) (x : SwapFolio) (hn : NoDupFolios l) (h : x ∈ remFolio k l) : x.folioId ≠ k := by
  induction l <;> first | grind [remFolio, NoDupFolios, remFolio_mem] | grind (splits := 20) [remFolio, NoDupFolios, remFolio_mem, Option.isSome]
theorem remXa_mem (k : Nat) (l : List XaSlot) (x : XaSlot) (h : x ∈ remXa k l) : x ∈ l := by
  induction l <;> first | grind [remXa] | grind (splits := 20) [remXa, Option.isSome]
theorem NoDupXa_remXa (k : Nat) (l : List XaSlot) (h : NoDupXa l) : NoDupXa (remXa k l) := by
  induction l <;> first | grind [remXa, NoDupXa, remXa_mem] | grind (splits := 20) [remXa, NoDupXa, remXa_mem, Option.isSome]
theorem remXa_ne (k : Nat) (l : List XaSlot) (x : XaSlot) (hn : NoDupXa l) (h : x ∈ remXa k l) : x.entry ≠ k := by
  induction l <;> first | grind [remXa, NoDupXa, remXa_mem] | grind (splits := 20) [remXa, NoDupXa, remXa_mem, Option.isSome]
theorem NoDupFolios_append (l : List SwapFolio) (a : SwapFolio) (h : NoDupFolios l) (h2 : ∀ x ∈ l, x.folioId ≠ a.folioId) : NoDupFolios (l ++ [a]) := by
  induction l <;> first | grind [NoDupFolios] | grind (splits := 20) [NoDupFolios, Option.isSome]
theorem NoDupXa_append (l : List XaSlot) (a : XaSlot) (h : NoDupXa l) (h2 : ∀ x ∈ l, x.entry ≠ a.entry) : NoDupXa (l ++ [a]) := by
  induction l <;> first | grind [NoDupXa] | grind (splits := 20) [NoDupXa, Option.isSome]
theorem NoDupDisk_append (l : List DiskSlot) (a : DiskSlot) (h : NoDupDisk l) (h2 : ∀ x ∈ l, x.entry ≠ a.entry) : NoDupDisk (l ++ [a]) := by
  induction l <;> first | grind [NoDupDisk] | grind (splits := 20) [NoDupDisk, Option.isSome]
theorem NoDupFolios_cat_folioId (l m : List SwapFolio) : NoDupFolios (l ++ m) ↔ NoDupFolios l ∧ NoDupFolios m ∧ ∀ x ∈ l, ∀ y ∈ m, x.folioId ≠ y.folioId := by
  induction l <;> first | grind [NoDupFolios] | grind (splits := 20) [NoDupFolios, Option.isSome]
theorem NoDupXa_cat_entry (l m : List XaSlot) : NoDupXa (l ++ m) ↔ NoDupXa l ∧ NoDupXa m ∧ ∀ x ∈ l, ∀ y ∈ m, x.entry ≠ y.entry := by
  induction l <;> first | grind [NoDupXa] | grind (splits := 20) [NoDupXa, Option.isSome]
theorem NoDupDisk_cat_entry (l m : List DiskSlot) : NoDupDisk (l ++ m) ↔ NoDupDisk l ∧ NoDupDisk m ∧ ∀ x ∈ l, ∀ y ∈ m, x.entry ≠ y.entry := by
  induction l <;> first | grind [NoDupDisk] | grind (splits := 20) [NoDupDisk, Option.isSome]
theorem findFolio_gs (fid : Nat) (l : List SwapFolio) (x : SwapFolio) (h : findFolio fid l = some x) : x ∈ l ∧ (x.folioId == fid) := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem findFolio_gn (fid : Nat) (l : List SwapFolio) (h : findFolio fid l = none) : ∀ x ∈ l, ¬(x.folioId == fid) := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem remFolio_gm (fid : Nat) (l : List SwapFolio) (x : SwapFolio) (h : x ∈ remFolio fid l) : x ∈ l := by
  induction l <;> first | grind [remFolio] | grind (splits := 20) [remFolio, Option.isSome]
theorem remFolio_gi (fid : Nat) (l : List SwapFolio) (x : SwapFolio) : x ∈ remFolio fid l ↔ x ∈ l ∧ ¬(x.folioId == fid) := by
  induction l <;> first | grind [remFolio] | grind (splits := 20) [remFolio, Option.isSome]
theorem remXa_gm (e : Nat) (l : List XaSlot) (x : XaSlot) (h : x ∈ remXa e l) : x ∈ l := by
  induction l <;> first | grind [remXa] | grind (splits := 20) [remXa, Option.isSome]
theorem remXa_gi (e : Nat) (l : List XaSlot) (x : XaSlot) : x ∈ remXa e l ↔ x ∈ l ∧ ¬(x.entry == e) := by
  induction l <;> first | grind [remXa] | grind (splits := 20) [remXa, Option.isSome]
theorem remFolio_idn (k : Nat) (l : List SwapFolio) (h : ∀ e ∈ l, e.folioId ≠ k) : remFolio k l = l := by
  induction l <;> first | grind [remFolio] | grind (splits := 20) [remFolio, Option.isSome]
theorem remFolio_findFolio_l (k : Nat) (l : List SwapFolio) (e : SwapFolio) (h : NoDupFolios l) (h2 : findFolio k l = some e) : (remFolio k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupFolios, remFolio, findFolio, remFolio_idn] | grind (splits := 20) [NoDupFolios, remFolio, findFolio, remFolio_idn, Option.isSome]
theorem remXa_idn (k : Nat) (l : List XaSlot) (h : ∀ e ∈ l, e.entry ≠ k) : remXa k l = l := by
  induction l <;> first | grind [remXa] | grind (splits := 20) [remXa, Option.isSome]
theorem NoDupFolios_n_hh (l : List SwapFolio) : (NoDupFolios l) ↔ (l.map (·.folioId)).Nodup := by
  induction l with
  | nil => simp [NoDupFolios]
  | cons a0 t ih => simp only [NoDupFolios, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupXa_n_hh (l : List XaSlot) : (NoDupXa l) ↔ (l.map (·.entry)).Nodup := by
  induction l with
  | nil => simp [NoDupXa]
  | cons a0 t ih => simp only [NoDupXa, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupDisk_n_hh (l : List DiskSlot) : (NoDupDisk l) ↔ (l.map (·.entry)).Nodup := by
  induction l with
  | nil => simp [NoDupDisk]
  | cons a0 t ih => simp only [NoDupDisk, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupFolios_ap_id (a : SwapFolio) (l : List SwapFolio) (h : NoDupFolios l) (h2 : ∀ x ∈ l, x.folioId ≠ a.folioId) : NoDupFolios (l ++ [a]) := by
  rw [NoDupFolios_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updFolio_folioId_s_hh (fid : Nat) (fn : SwapFolio → SwapFolio) (l : List SwapFolio) (hf_fn : ∀ x, (fn x).folioId = x.folioId) : ((updFolio fid fn l).map (·.folioId)).Sublist (l.map (·.folioId)) := by
  induction l with
  | nil => simp [updFolio]
  | cons a0 t ih =>
    simp only [updFolio, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFolios_updFolio_id (fid : Nat) (fn : SwapFolio → SwapFolio) (l : List SwapFolio) (hf_fn : ∀ x, (fn x).folioId = x.folioId) (h : NoDupFolios l) : NoDupFolios (updFolio fid fn l) := by
  rw [NoDupFolios_n_hh] at h ⊢; exact h.sublist (updFolio_folioId_s_hh fid fn l hf_fn)
theorem remFolio_folioId_s_hh (fid : Nat) (l : List SwapFolio) : ((remFolio fid l).map (·.folioId)).Sublist (l.map (·.folioId)) := by
  induction l with
  | nil => simp [remFolio]
  | cons a0 t ih =>
    simp only [remFolio, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFolios_remFolio_id (fid : Nat) (l : List SwapFolio) (h : NoDupFolios l) : NoDupFolios (remFolio fid l) := by
  rw [NoDupFolios_n_hh] at h ⊢; exact h.sublist (remFolio_folioId_s_hh fid l)
theorem NoDupXa_ap_id (a : XaSlot) (l : List XaSlot) (h : NoDupXa l) (h2 : ∀ x ∈ l, x.entry ≠ a.entry) : NoDupXa (l ++ [a]) := by
  rw [NoDupXa_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem remXa_entry_s_hh (e : Nat) (l : List XaSlot) : ((remXa e l).map (·.entry)).Sublist (l.map (·.entry)) := by
  induction l with
  | nil => simp [remXa]
  | cons a0 t ih =>
    simp only [remXa, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupXa_remXa_id (e : Nat) (l : List XaSlot) (h : NoDupXa l) : NoDupXa (remXa e l) := by
  rw [NoDupXa_n_hh] at h ⊢; exact h.sublist (remXa_entry_s_hh e l)
theorem NoDupDisk_ap_id (a : DiskSlot) (l : List DiskSlot) (h : NoDupDisk l) (h2 : ∀ x ∈ l, x.entry ≠ a.entry) : NoDupDisk (l ++ [a]) := by
  rw [NoDupDisk_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem writeSwapDisk_entry_up_hh (e val : Nat) (l : List DiskSlot) (x : Nat) (h : x ∈ (writeSwapDisk e val l).map (·.entry)) : x = e ∨ x ∈ l.map (·.entry) := by
  induction l with
  | nil => simpa [writeSwapDisk] using h
  | cons a0 t ih => simp only [writeSwapDisk] at h; (repeat' split at h) <;> simp only [List.map_cons, List.mem_cons] at h ⊢ <;> first | grind | (simp_all; done)
theorem writeSwapDisk_entry_un_hh (e val : Nat) (l : List DiskSlot) (h : (l.map (·.entry)).Nodup) : ((writeSwapDisk e val l).map (·.entry)).Nodup := by
  induction l with
  | nil => simp [writeSwapDisk]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at h; have i := ih h.2
    have u := writeSwapDisk_entry_up_hh e val t
    simp only [writeSwapDisk]; (repeat' split) <;> simp only [List.map_cons, List.nodup_cons] <;> grind
theorem NoDupDisk_writeSwapDisk_id (e val : Nat) (l : List DiskSlot) (h : NoDupDisk l) : NoDupDisk (writeSwapDisk e val l) := by
  rw [NoDupDisk_n_hh] at h ⊢; exact writeSwapDisk_entry_un_hh e val l h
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
theorem NoDupFolios_SwapFolio_folioId_uq_hh (l : List SwapFolio) (hn : NoDupFolios l) (x y : SwapFolio) (hx : x ∈ l) (hy : y ∈ l) (e : x.folioId = y.folioId) : x = y := by
  rw [NoDupFolios_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupXa_XaSlot_entry_uq_hh (l : List XaSlot) (hn : NoDupXa l) (x y : XaSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.entry = y.entry) : x = y := by
  rw [NoDupXa_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupDisk_DiskSlot_entry_uq_hh (l : List DiskSlot) (hn : NoDupDisk l) (x y : DiskSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.entry = y.entry) : x = y := by
  rw [NoDupDisk_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updFolio_yw (fid0 : Nat) (fn0 : SwapFolio → SwapFolio) (l : List SwapFolio) (x : SwapFolio) (h : x ∈ updFolio fid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.folioId = fid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updFolio] at h
  | cons a0 t ih => simp only [updFolio] at h; grind
theorem updFolio_yz_hh (fid0 : Nat) (fn0 : SwapFolio → SwapFolio) (l : List SwapFolio) (h : ∀ y ∈ l, y.folioId ≠ fid0) : updFolio fid0 fn0 l = l := by
  induction l with
  | nil => simp [updFolio]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updFolio, *]
theorem updFolio_folioId_yk_hh (fid0 : Nat) (fn0 : SwapFolio → SwapFolio) (l : List SwapFolio) (hf : ∀ y, (fn0 y).folioId = y.folioId) (hn : (l.map (·.folioId)).Nodup) (x : SwapFolio) (h : x ∈ updFolio fid0 fn0 l) : (x ∈ l ∧ x.folioId ≠ fid0) ∨ ∃ y ∈ l, y.folioId = fid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updFolio] at h
  | cons a0 t ih => have hz := updFolio_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updFolio] at h; grind
theorem updFolio_findFolio_fs (fid0 : Nat) (fn0 : SwapFolio → SwapFolio) (l : List SwapFolio) (hf : ∀ y, (fn0 y).folioId = y.folioId) : findFolio fid0 (updFolio fid0 fn0 l) = (findFolio fid0 l).map fn0 := by
  induction l with
  | nil => simp [updFolio, findFolio]
  | cons a0 t ih => by_cases c : a0.folioId = fid0 <;> simp [updFolio, findFolio, c, hf, ih]
theorem updFolio_findFolio_fo (fid0 : Nat) (fn0 : SwapFolio → SwapFolio) (l : List SwapFolio) (j : Nat) (hf : ∀ y, (fn0 y).folioId = y.folioId) (hj : j ≠ fid0) : findFolio j (updFolio fid0 fn0 l) = findFolio j l := by
  induction l with
  | nil => simp [updFolio, findFolio]
  | cons a0 t ih => by_cases c : a0.folioId = fid0 <;> by_cases c2 : a0.folioId = j <;> first | (simp [updFolio, findFolio, c, c2, hf, ih]; done) | (simp [updFolio, findFolio, c, c2, hf, ih] <;> simp_all; done) | grind [updFolio, findFolio]
theorem updFolio_NoDupFolios_yi_hh (fid0 : Nat) (fn0 : SwapFolio → SwapFolio) (l : List SwapFolio) (y : SwapFolio) (hn : NoDupFolios l) (h : y ∈ l) : (y ∈ updFolio fid0 fn0 l ∧ y.folioId ≠ fid0) ∨ (fn0 y ∈ updFolio fid0 fn0 l ∧ y.folioId = fid0) := by
  rw [NoDupFolios_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updFolio_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.folioId = fid0
      · exact Or.inr ⟨by simp [updFolio, c], c⟩
      · exact Or.inl ⟨by simp [updFolio, c], c⟩
    · by_cases c : a0.folioId = fid0
      · have e : y.folioId ≠ fid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updFolio, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updFolio, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updFolio, c, q.1], q.2⟩
grind_pattern updFolio_NoDupFolios_yi_hh => updFolio fid0 fn0 l, y ∈ l
theorem updFolio_NoDupFolios_ye_hh (fid0 : Nat) (fn0 : SwapFolio → SwapFolio) (l : List SwapFolio) (e x : SwapFolio) (hf : ∀ y, (fn0 y).folioId = y.folioId) (hn : NoDupFolios l) (hm : e ∈ l) (hk : e.folioId = fid0) (h : x ∈ updFolio fid0 fn0 l) : (x ∈ l ∧ x.folioId ≠ fid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupFolios_n_hh] at q
  rcases updFolio_folioId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupFolios_SwapFolio_folioId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updFolio_NoDupFolios_ye_hh => x ∈ updFolio fid0 fn0 l, e ∈ l
theorem updFolio_NoDupFolios_yk (fid0 : Nat) (fn0 : SwapFolio → SwapFolio) (l : List SwapFolio) (hf : ∀ y, (fn0 y).folioId = y.folioId) (hn : NoDupFolios l) (x : SwapFolio) (h : x ∈ updFolio fid0 fn0 l) : (x ∈ l ∧ x.folioId ≠ fid0) ∨ ∃ y ∈ l, y.folioId = fid0 ∧ x = fn0 y := by
  rw [NoDupFolios_n_hh] at hn; exact updFolio_folioId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findFolio_pk_hh (fid0 : Nat) (l : List SwapFolio) (e : SwapFolio) (h : findFolio fid0 l = some e) : e ∈ l ∧ (e.folioId == fid0) := by
  induction l generalizing e with
  | nil => simp [findFolio] at h
  | cons a0 t ih => first | grind [findFolio] | (simp only [findFolio] at h; (repeat' split at h) <;> grind)
grind_pattern findFolio_pk_hh => findFolio fid0 l, some e
theorem findFolio_pk (fid0 : Nat) (l : List SwapFolio) (e : SwapFolio) (h : findFolio fid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findFolio] at h
  | cons a0 t ih => first | grind [findFolio] | (simp only [findFolio] at h; (repeat' split at h) <;> grind)
theorem remFolio_rz_hh (fid0 : Nat) (l : List SwapFolio) (h : ∀ y ∈ l, y.folioId ≠ fid0) : remFolio fid0 l = l := by
  induction l with
  | nil => simp [remFolio]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [remFolio, *]
theorem remFolio_rk_hh (fid0 : Nat) (l : List SwapFolio) (hn : (l.map (·.folioId)).Nodup) (x : SwapFolio) : x ∈ remFolio fid0 l ↔ x ∈ l ∧ x.folioId ≠ fid0 := by
  induction l with
  | nil => simp [remFolio]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := remFolio_rz_hh fid0 t; have hm : ∀ y ∈ t, y.folioId ≠ a0.folioId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.folioId = fid0
    · have w := hz (by rw [← c]; exact hm); simp [remFolio, c, w]; grind
    · simp [remFolio, c, i]; grind
theorem List_length_remFolio_rm_hh  (fid0 : Nat) (l : List SwapFolio) (e : SwapFolio) (hn : (l.map (·.folioId)).Nodup) (hm : e ∈ l) (hk : e.folioId = fid0) : List.length  (remFolio fid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := remFolio_rz_hh fid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [remFolio, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.folioId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [remFolio, List.length_cons, c] at *; omega
theorem remFolio_NoDupFolios_ri (fid0 : Nat) (l : List SwapFolio) (hn : NoDupFolios l) (x : SwapFolio) (h : x ∈ remFolio fid0 l) : x ∈ l ∧ x.folioId ≠ fid0 := by
  rw [NoDupFolios_n_hh] at hn; exact (remFolio_rk_hh _ l hn x).1 h
theorem List_length_remFolio_NoDupFolios_rp_hh  (fid0 : Nat) (l : List SwapFolio) (e : SwapFolio) (hn : NoDupFolios l) (hm : e ∈ l) (hk : e.folioId = fid0) : List.length  (remFolio fid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupFolios_n_hh] at hn; exact List_length_remFolio_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_remFolio_NoDupFolios_rp_hh => List.length  (remFolio fid0 l), e ∈ l
theorem remXa_rz_hh (e0 : Nat) (l : List XaSlot) (h : ∀ y ∈ l, y.entry ≠ e0) : remXa e0 l = l := by
  induction l with
  | nil => simp [remXa]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [remXa, *]
theorem remXa_rk_hh (e0 : Nat) (l : List XaSlot) (hn : (l.map (·.entry)).Nodup) (x : XaSlot) : x ∈ remXa e0 l ↔ x ∈ l ∧ x.entry ≠ e0 := by
  induction l with
  | nil => simp [remXa]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := remXa_rz_hh e0 t; have hm : ∀ y ∈ t, y.entry ≠ a0.entry := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.entry = e0
    · have w := hz (by rw [← c]; exact hm); simp [remXa, c, w]; grind
    · simp [remXa, c, i]; grind
theorem List_length_remXa_rm_hh  (e0 : Nat) (l : List XaSlot) (e : XaSlot) (hn : (l.map (·.entry)).Nodup) (hm : e ∈ l) (hk : e.entry = e0) : List.length  (remXa e0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := remXa_rz_hh e0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [remXa, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.entry = e0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [remXa, List.length_cons, c] at *; omega
theorem remXa_NoDupXa_ri (e0 : Nat) (l : List XaSlot) (hn : NoDupXa l) (x : XaSlot) (h : x ∈ remXa e0 l) : x ∈ l ∧ x.entry ≠ e0 := by
  rw [NoDupXa_n_hh] at hn; exact (remXa_rk_hh _ l hn x).1 h
theorem List_length_remXa_NoDupXa_rp_hh  (e0 : Nat) (l : List XaSlot) (e : XaSlot) (hn : NoDupXa l) (hm : e ∈ l) (hk : e.entry = e0) : List.length  (remXa e0 l) + List.length  [e] = List.length  l := by
  rw [NoDupXa_n_hh] at hn; exact List_length_remXa_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_remXa_NoDupXa_rp_hh => List.length  (remXa e0 l), e ∈ l
theorem NoDupFolios_pw_hh (l : List SwapFolio) : NoDupFolios l ↔ l.Pairwise (fun uu vv => uu.folioId ≠ vv.folioId) := by
  induction l with
  | nil => simp [NoDupFolios]
  | cons a t ih => first | (simp only [NoDupFolios, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupFolios]
    | cons c u =>
      simp only [NoDupFolios] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupFolios_sl_hh (l m : List SwapFolio) (h : m.Sublist l) (h2 : NoDupFolios l) : NoDupFolios m := by
  rw [NoDupFolios_pw_hh] at *; exact h2.sublist h
theorem NoDupFolios_tail_sq (l : List SwapFolio) (h : NoDupFolios l) : NoDupFolios l.tail := NoDupFolios_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupFolios_dropLast_sq (l : List SwapFolio) (h : NoDupFolios l) : NoDupFolios l.dropLast := NoDupFolios_sl_hh _ _ (List.dropLast_sublist _) h
theorem NoDupXa_pw_hh (l : List XaSlot) : NoDupXa l ↔ l.Pairwise (fun uu vv => uu.entry ≠ vv.entry) := by
  induction l with
  | nil => simp [NoDupXa]
  | cons a t ih => first | (simp only [NoDupXa, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupXa]
    | cons c u =>
      simp only [NoDupXa] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupXa_sl_hh (l m : List XaSlot) (h : m.Sublist l) (h2 : NoDupXa l) : NoDupXa m := by
  rw [NoDupXa_pw_hh] at *; exact h2.sublist h
theorem NoDupXa_tail_sq (l : List XaSlot) (h : NoDupXa l) : NoDupXa l.tail := NoDupXa_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupXa_dropLast_sq (l : List XaSlot) (h : NoDupXa l) : NoDupXa l.dropLast := NoDupXa_sl_hh _ _ (List.dropLast_sublist _) h
theorem NoDupDisk_pw_hh (l : List DiskSlot) : NoDupDisk l ↔ l.Pairwise (fun uu vv => uu.entry ≠ vv.entry) := by
  induction l with
  | nil => simp [NoDupDisk]
  | cons a t ih => first | (simp only [NoDupDisk, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupDisk]
    | cons c u =>
      simp only [NoDupDisk] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupDisk_sl_hh (l m : List DiskSlot) (h : m.Sublist l) (h2 : NoDupDisk l) : NoDupDisk m := by
  rw [NoDupDisk_pw_hh] at *; exact h2.sublist h
theorem NoDupDisk_tail_sq (l : List DiskSlot) (h : NoDupDisk l) : NoDupDisk l.tail := NoDupDisk_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupDisk_dropLast_sq (l : List DiskSlot) (h : NoDupDisk l) : NoDupDisk l.dropLast := NoDupDisk_sl_hh _ _ (List.dropLast_sublist _) h
theorem remFolio_sb_hh (fid0 : Nat) (l : List SwapFolio) : (remFolio fid0 l).Sublist l := by
  induction l with
  | nil => simp [remFolio]
  | cons a0 t ih => simp only [remFolio]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupFolios_remFolio_sq (fid0 : Nat) (l : List SwapFolio) (h : NoDupFolios l) : NoDupFolios (remFolio fid0 l) := NoDupFolios_sl_hh _ _ (remFolio_sb_hh fid0 l) h
theorem remXa_sb_hh (e0 : Nat) (l : List XaSlot) : (remXa e0 l).Sublist l := by
  induction l with
  | nil => simp [remXa]
  | cons a0 t ih => simp only [remXa]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupXa_remXa_sq (e0 : Nat) (l : List XaSlot) (h : NoDupXa l) : NoDupXa (remXa e0 l) := NoDupXa_sl_hh _ _ (remXa_sb_hh e0 l) h
--auto
theorem fs (k : Nat) (l : List SwapFolio) (c : SwapFolio) (h : findFolio k l = some c) : c ∈ l ∧ c.folioId = k := by
  induction l with
  | nil => simp [findFolio] at h
  | cons a t ih => simp only [findFolio] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem fn (k : Nat) (l : List SwapFolio) (h : ¬ (findFolio k l).isSome = true) : ∀ x ∈ l, x.folioId ≠ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findFolio] at h; split at h
                   · simp at h
                   · rename_i d; intro x hx; rcases List.mem_cons.1 hx with g | g
                     · rw [g]; simpa using d
                     · exact ih h x g
theorem uq (l : List SwapFolio) (n : NoDupFolios l) (x y : SwapFolio) (hx : x ∈ l) (hy : y ∈ l) (e : x.folioId = y.folioId) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih => rcases List.mem_cons.1 hx with p | p <;> rcases List.mem_cons.1 hy with q | q
                   · rw [p, q]
                   · subst p; exact absurd e (n.1 y q)
                   · subst q; exact absurd e.symm (n.1 x p)
                   · exact ih n.2 p q
theorem um (k : Nat) (f : SwapFolio → SwapFolio) (l : List SwapFolio) (n : NoDupFolios l) (x : SwapFolio) (h : x ∈ updFolio k f l) : (∃ y ∈ l, y.folioId = k ∧ x = f y) ∨ (x ∈ l ∧ x.folioId ≠ k) := by
  induction l with
  | nil => simp [updFolio] at h
  | cons a t ih => simp only [updFolio] at h; split at h
                   · rename_i d; simp at d; rcases List.mem_cons.1 h with g | g
                     · exact Or.inl ⟨a, by simp, d, g⟩
                     · exact Or.inr ⟨by simp [g], fun e => n.1 x g (by rw [d, e])⟩
                   · rename_i d; simp at d; rcases List.mem_cons.1 h with g | g
                     · exact Or.inr ⟨by simp [g], by rw [g]; exact d⟩
                     · rcases ih n.2 g with ⟨y, y1, y2⟩ | q
                       · exact Or.inl ⟨y, by simp [y1], y2⟩
                       · exact Or.inr ⟨by simp [q.1], q.2⟩
theorem un (k : Nat) (f : SwapFolio → SwapFolio) (hf : ∀ x, (f x).folioId = x.folioId) (l : List SwapFolio) (n : NoDupFolios l) : NoDupFolios (updFolio k f l) := by
  induction l with
  | nil => exact n
  | cons a t ih => simp only [updFolio]; split
                   · refine ⟨fun x hx => ?_, n.2⟩; rw [hf]; exact n.1 x hx
                   · refine ⟨fun x hx => ?_, ih n.2⟩; rcases um k f t n.2 x hx with ⟨y, y1, _, y3⟩ | q
                     · rw [y3, hf]; exact n.1 y y1
                     · exact n.1 x q.1
theorem uf (k : Nat) (f : SwapFolio → SwapFolio) (hf : ∀ x, (f x).folioId = x.folioId) (l : List SwapFolio) (j : Nat) : findFolio j (updFolio k f l) = if j = k then (findFolio j l).map f else findFolio j l := by
  induction l with
  | nil => simp [updFolio, findFolio]
  | cons a t ih => simp only [updFolio]; split
                   · rename_i d; simp at d; simp only [findFolio, hf, d]; by_cases g : j = k
                     · subst g; simp
                     · simp [g, Ne.symm g]
                   · rename_i d; simp only [findFolio, ih]; split
                     · rename_i d2; simp at d d2; rw [if_neg (by rw [← d2]; exact d)]
                     · rfl
theorem mu (k : Nat) (f : SwapFolio → SwapFolio) (l : List SwapFolio) (c : SwapFolio) (h : findFolio k l = some c) : f c ∈ updFolio k f l := by
  induction l with
  | nil => simp [findFolio] at h
  | cons a t ih => simp only [findFolio] at h; simp only [updFolio]; split at h
                   · rename_i d; cases h; rw [if_pos d]; simp
                   · rename_i d; rw [if_neg d]; simp [ih h]
theorem mk (k : Nat) (f : SwapFolio → SwapFolio) (l : List SwapFolio) (x : SwapFolio) (h : x ∈ l) (n : x.folioId ≠ k) : x ∈ updFolio k f l := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [updFolio]; split
                   · rename_i c; simp at c; rcases List.mem_cons.1 h with g | g
                     · subst g; exact absurd c n
                     · simp [g]
                   · rcases List.mem_cons.1 h with g | g
                     · simp [g]
                     · simp [ih g]
theorem rf (k : Nat) (l : List SwapFolio) : remFolio k l = l.filter (fun x => !(x.folioId == k)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [remFolio, List.filter_cons, ih]; cases a.folioId == k <;> simp
theorem rx (k : Nat) (l : List XaSlot) : remXa k l = l.filter (fun x => !(x.entry == k)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [remXa, List.filter_cons, ih]; cases a.entry == k <;> simp
theorem mr (k : Nat) (l : List SwapFolio) (x : SwapFolio) : x ∈ remFolio k l ↔ x ∈ l ∧ x.folioId ≠ k := by rw [rf]; simp
theorem mx (k : Nat) (l : List XaSlot) (x : XaSlot) : x ∈ remXa k l ↔ x ∈ l ∧ x.entry ≠ k := by rw [rx]; simp
theorem fx (j k : Nat) (l : List XaSlot) : findXa j (remXa k l) = if j = k then none else findXa j l := by
  induction l with
  | nil => simp [remXa, findXa]
  | cons a t ih => simp only [remXa]; split
                   · rename_i c; simp at c; rw [ih]; by_cases d : j = k
                     · simp [d]
                     · have : ¬ a.entry = j := by omega
                       simp [d, findXa, this]
                   · rename_i c; simp at c; simp only [findXa, ih]; by_cases d : j = k
                     · have : ¬ a.entry = j := by omega
                       simp [d, c]
                     · simp [d]
theorem rn (k : Nat) (l : List SwapFolio) : findFolio k (remFolio k l) = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [remFolio]; split
                   · exact ih
                   · rename_i c; simp only [findFolio]; rw [if_neg c]; exact ih
theorem wd (j k v : Nat) (l : List DiskSlot) : findSwapDisk j (writeSwapDisk k v l) = if j = k then some v else findSwapDisk j l := by
  induction l with
  | nil => simp only [writeSwapDisk, findSwapDisk]; by_cases d : j = k
           · simp [d]
           · simp [d, Ne.symm d]
  | cons a t ih => simp only [writeSwapDisk]; split
                   · rename_i c; simp at c; simp only [findSwapDisk, c]; by_cases d : j = k
                     · simp [d]
                     · simp [d, Ne.symm d]
                   · rename_i c; simp at c; simp only [findSwapDisk, ih]; by_cases d : j = k
                     · subst d; simp [c]
                     · simp [d]
theorem ev (s : SwapState) (k : Nat) (f : SwapFolio) (e : Nat) (h : findFolio k s.folios = some f) (hc : f.swapCache = true) (hs : f.swpEntry = some e) :
    stepSwap (stepSwap s (.writebackFolio k)) (.evictFolio k) = { s with folios := remFolio k (updFolio k (fun x => { x with dirty := false }) s.folios), xarray := remXa e s.xarray, swapDisk := writeSwapDisk e f.data s.swapDisk, writebackCount := s.writebackCount + 1, evictCount := s.evictCount + 1 } := by
  have a : stepSwap s (.writebackFolio k) = { s with folios := updFolio k (fun x => { x with dirty := false }) s.folios, swapDisk := writeSwapDisk e f.data s.swapDisk, writebackCount := s.writebackCount + 1 } := by simp [stepSwap, h, hc, hs]
  have b := uf k (fun x : SwapFolio => { x with dirty := false }) (by intro x; rfl) s.folios k; rw [if_pos rfl, h] at b
  rw [a]; simp only [stepSwap, b, Option.map_some, hs, hc]; simp
--nohint fs
--nohint fn
--nohint uq
--nohint um
--nohint un
--nohint uf
--nohint mu
--nohint mk
--nohint rf
--nohint rx
--nohint mr
--nohint mx
--nohint fx
--nohint rn
--nohint wd
--nohint ev

set_option maxHeartbeats 0 in
theorem step_ok (s : SwapState) (op : SwapOp) (h : ValidSwapState s) : ValidSwapState (stepSwap s op) := by
  simp only [ValidSwapState] at h
  cases op <;> (try simp only [stepSwap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSwapState]); (repeat' apply And.intro)))
  · grind [findFolio, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, NoDupFolios, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, NoDupFolios_append, NoDupFolios_cat_folioId, findFolio_gs, findFolio_gn, NoDupFolios_ap_id, findFolio_pk, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq]
  · grind [findFolio, NoDupXa, findFolio_mem, findFolio_none, findFolio_isNone, NoDupXa_append, NoDupXa_cat_entry, findFolio_gs, findFolio_gn, NoDupXa_ap_id, findFolio_pk, NoDupXa_tail_sq, NoDupXa_dropLast_sq]
  · grind [findFolio, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, NoDupDisk_append, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, NoDupDisk_ap_id, findFolio_pk, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq]
  · grind [findFolio, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, updFolio, findXa, findSwapDisk, NoDupFolios, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, NoDupFolios_append, NoDupFolios_cat_folioId, findFolio_gs, findFolio_gn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq]
  · grind [findFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, findXa, findSwapDisk, NoDupXa, findFolio_mem, findFolio_none, findFolio_isNone, NoDupXa_append, NoDupXa_cat_entry, findFolio_gs, findFolio_gn, NoDupXa_ap_id, findFolio_pk, NoDupXa_tail_sq, NoDupXa_dropLast_sq]
  · grind [findFolio, findXa, findSwapDisk, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, NoDupDisk_append, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, NoDupDisk_ap_id, findFolio_pk, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq]
  · grind [findFolio, updFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, updFolio_mem, updFolio_same, updFolio_other, updFolio_length, findFolio_gs, findFolio_gn, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, findFolio_pk]
  · grind [findFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, findFolio_gs, findFolio_gn, remFolio_findFolio_l, updFolio_findFolio_fs, updFolio_findFolio_fo, findFolio_pk]
  · grind [findFolio, updFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, updFolio_mem, updFolio_same, updFolio_other, updFolio_length, findFolio_gs, findFolio_gn, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, findFolio_pk]
  · rename_i k n h1 _ f e c; have m := fs _ _ _ e; intro x hx; rcases List.mem_cons.1 hx with g | g
    · rw [g]; exact ⟨_, mu _ _ _ _ e, m.2, rfl, rfl⟩
    · obtain ⟨y, y1, y2, y3, y4⟩ := h.2.2.2.2.2.2 x g
      refine ⟨y, mk _ _ _ _ y1 (fun z => c ?_), y2, y3, y4⟩
      rw [← uq _ h.1 y f y1 m.1 (by rw [z, m.2])]; exact y3
  · grind [findFolio, updFolio, NoDupFolios, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, NoDupFolios_append, NoDupFolios_cat_folioId, findFolio_gs, findFolio_gn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq]
  · grind [findFolio, NoDupXa, findFolio_mem, findFolio_none, findFolio_isNone, NoDupXa_append, NoDupXa_cat_entry, findFolio_gs, findFolio_gn, NoDupXa_ap_id, findFolio_pk, NoDupXa_tail_sq, NoDupXa_dropLast_sq]
  · grind [findFolio, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, NoDupDisk_append, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, NoDupDisk_ap_id, findFolio_pk, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq]
  · grind [findFolio, updFolio, findFolio_mem, findFolio_none, findFolio_isNone, updFolio_mem, updFolio_same, updFolio_other, updFolio_length, findFolio_gs, findFolio_gn, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, findFolio_pk]
  · grind [findFolio, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, updFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, updFolio_mem, updFolio_same, updFolio_other, updFolio_length, findFolio_gs, findFolio_gn, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, findFolio_pk]
  · grind [findFolio, updFolio, findFolio_mem, findFolio_none, findFolio_isNone, updFolio_mem, updFolio_same, updFolio_other, updFolio_length, findFolio_gs, findFolio_gn, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, findFolio_pk]
  · grind [findFolio, updFolio, NoDupFolios, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, NoDupFolios_append, NoDupFolios_cat_folioId, findFolio_gs, findFolio_gn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq]
  · grind [findFolio, NoDupXa, findFolio_mem, findFolio_none, findFolio_isNone, NoDupXa_append, NoDupXa_cat_entry, findFolio_gs, findFolio_gn, NoDupXa_ap_id, findFolio_pk, NoDupXa_tail_sq, NoDupXa_dropLast_sq]
  · grind [findFolio, writeSwapDisk, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, NoDupDisk_append, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, findFolio_pk, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq]
  · grind [findFolio, updFolio, findFolio_mem, findFolio_none, findFolio_isNone, updFolio_mem, updFolio_same, updFolio_other, updFolio_length, findFolio_gs, findFolio_gn, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, findFolio_pk]
  · grind [findFolio, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · rename_i k _ f e _ n en c; have m := fs _ _ _ e; intro x hx; rcases um _ _ _ h.1 x hx with ⟨y, y1, y2, y3⟩ | g
    · have q := uq _ h.1 y f y1 m.1 (by rw [y2, m.2]); subst q; have v := h.2.2.2.2.2.1 y y1; subst y3
      refine ⟨v.1, fun z => ?_, v.2.2.1, fun _ _ => ⟨n, en, ?_⟩⟩
      · simp only at z; rw [z] at c; simp at c
      · rw [wd, if_pos rfl]
    · have v := h.2.2.2.2.2.1 x g.1; refine ⟨v.1, v.2.1, v.2.2.1, fun a b => ?_⟩
      obtain ⟨j, j1, j2⟩ := v.2.2.2 a b; refine ⟨j, j1, ?_⟩; rw [wd, if_neg]
      · exact j2
      · intro z; exact g.2 (by rw [h.2.2.2.1 x f j g.1 m.1 j1 (by rw [z]; exact en), m.2])
  · grind [findFolio, updFolio, findFolio_mem, findFolio_none, findFolio_isNone, updFolio_mem, updFolio_same, updFolio_other, updFolio_length, findFolio_gs, findFolio_gn, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, findFolio_pk]
  · grind [findFolio, remFolio, NoDupFolios, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, NoDupFolios_append, NoDupFolios_cat_folioId, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remFolio_idn, remFolio_findFolio_l, NoDupFolios_ap_id, NoDupFolios_remFolio_id, findFolio_pk, remFolio_NoDupFolios_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupFolios_remFolio_sq]
  · grind [findFolio, remXa, NoDupXa, findFolio_mem, findFolio_none, findFolio_isNone, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupXa_append, NoDupXa_cat_entry, findFolio_gs, findFolio_gn, remXa_gm, remXa_gi, remXa_idn, NoDupXa_ap_id, NoDupXa_remXa_id, findFolio_pk, remXa_NoDupXa_ri, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupXa_remXa_sq]
  · grind [findFolio, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, NoDupDisk_append, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, NoDupDisk_ap_id, findFolio_pk, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq]
  · grind [findFolio, remFolio, findFolio_mem, findFolio_none, findFolio_isNone, remFolio_mem, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remFolio_idn, findFolio_pk]
  · grind [findFolio, remXa, findFolio_mem, findFolio_none, findFolio_isNone, remXa_mem, findFolio_gs, findFolio_gn, remXa_gm, remXa_gi, remXa_idn, findFolio_pk]
  · rename_i k _ f e _ n en c d; have m := fs _ _ _ e; intro x hx; have g := (mr _ _ _).1 hx; have v := h.2.2.2.2.2.1 x g.1
    refine ⟨v.1, v.2.1, fun j hj => ?_, v.2.2.2⟩; rw [fx, if_neg]
    · exact v.2.2.1 j hj
    · intro z; exact g.2 (by rw [h.2.2.2.1 x f j g.1 m.1 hj (by rw [z]; exact en), m.2])
  · rename_i k _ f e _ n en c d; have m := fs _ _ _ e; intro x hx; have g := (mx _ _ _).1 hx
    obtain ⟨y, y1, y2, y3, y4⟩ := h.2.2.2.2.2.2 x g.1
    refine ⟨y, (mr _ _ _).2 ⟨y1, fun z => ?_⟩, y2, y3, y4⟩
    have q := uq _ h.1 y f y1 m.1 (by rw [z, m.2]); rw [q, en] at y4; exact g.2 (Option.some.inj y4).symm
  · grind [findFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, findXa, findSwapDisk, NoDupFolios, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, NoDupFolios_append, NoDupFolios_cat_folioId, findFolio_gs, findFolio_gn, NoDupFolios_ap_id, findFolio_pk, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq]
  · grind [findFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, findXa, findSwapDisk, NoDupXa, findFolio_mem, findFolio_none, findFolio_isNone, NoDupXa_append, NoDupXa_cat_entry, findFolio_gs, findFolio_gn, NoDupXa_ap_id, findFolio_pk, NoDupXa_tail_sq, NoDupXa_dropLast_sq]
  · grind [findFolio, findXa, findSwapDisk, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, NoDupDisk_append, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, NoDupDisk_ap_id, findFolio_pk, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq]
  · grind [findFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · grind [findFolio, findXa, findSwapDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_gs, findFolio_gn, findFolio_pk]
  · (simp_all [Option.isSome]; done)
theorem run_ok (ops : List SwapOp) : ∀ s, ValidSwapState s → ValidSwapState (runSwap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSwapState (initSwapState ) := by
  first | (simp [ValidSwapState, initSwapState, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq]; done) | grind [ValidSwapState, initSwapState, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq] | (simp [ValidSwapState, initSwapState, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq]; omega)
theorem reach_ok  (ops : List SwapOp) : ValidSwapState (runSwap (initSwapState ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSwap (initSwapState ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSwapState, initSwapState, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq]; done) | grind [ValidSwapState, initSwapState, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq] | (simp [ValidSwapState, initSwapState, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq]; omega))
  · grind [ValidSwapState, stepSwap, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq]
  · grind [ValidSwapState, stepSwap, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq]
  · grind [ValidSwapState, stepSwap, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq]
  · grind [ValidSwapState, stepSwap, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq]
  · grind [ValidSwapState, stepSwap, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq]
  · grind [ValidSwapState, stepSwap, findFolio, updFolio, remFolio, findXa, remXa, findSwapDisk, writeSwapDisk, NoDupFolios, NoDupXa, NoDupDisk, findFolio_mem, findFolio_none, findFolio_isNone, findFolio_uniq, updFolio_mem, updFolio_same, updFolio_other, updFolio_memk, updFolio_length, NoDupFolios_updFolio, remFolio_mem, NoDupFolios_remFolio, remFolio_ne, remXa_mem, NoDupXa_remXa, remXa_ne, NoDupFolios_append, NoDupXa_append, NoDupDisk_append, NoDupFolios_cat_folioId, NoDupXa_cat_entry, NoDupDisk_cat_entry, findFolio_gs, findFolio_gn, remFolio_gm, remFolio_gi, remXa_gm, remXa_gi, remFolio_idn, remFolio_findFolio_l, remXa_idn, NoDupFolios_ap_id, NoDupFolios_updFolio_id, NoDupFolios_remFolio_id, NoDupXa_ap_id, NoDupXa_remXa_id, NoDupDisk_ap_id, NoDupDisk_writeSwapDisk_id, updFolio_yw, updFolio_findFolio_fs, updFolio_findFolio_fo, updFolio_NoDupFolios_yk, findFolio_pk, remFolio_NoDupFolios_ri, remXa_NoDupXa_ri, NoDupFolios_tail_sq, NoDupFolios_dropLast_sq, NoDupXa_tail_sq, NoDupXa_dropLast_sq, NoDupDisk_tail_sq, NoDupDisk_dropLast_sq, NoDupFolios_remFolio_sq, NoDupXa_remXa_sq]
  · rename_i s k k2 f e v h c en; rw [ev s k f e h c en]; exact rn _ _
  · rename_i s k k2 f e v h c en; show findXa e (stepSwap (stepSwap s (.writebackFolio k)) (.evictFolio k)).xarray = none; rw [ev s k f e h c en]; simp only [fx, if_true]
  · rename_i s k k2 f e v h c en; show findSwapDisk e (stepSwap (stepSwap s (.writebackFolio k)) (.evictFolio k)).swapDisk = some f.data; rw [ev s k f e h c en]; simp only [wd, if_true]
  · rename_i s k k2 f e v h c en; show (stepSwap (stepSwap s (.writebackFolio k)) (.evictFolio k)).evictCount = s.evictCount + 1; rw [ev s k f e h c en]
  · rename_i s k k2 f e v h c en h2 s3
    have h2' : findFolio k2 (stepSwap (stepSwap s (.writebackFolio k)) (.evictFolio k)).folios = none := h2
    show ∃ f', findFolio k2 (stepSwap (stepSwap (stepSwap s (.writebackFolio k)) (.evictFolio k)) (.faultInSwap k2 e)).folios = some f' ∧ f'.data = f.data ∧ f'.swapCache = true ∧ f'.dirty = false ∧ findXa e (stepSwap (stepSwap (stepSwap s (.writebackFolio k)) (.evictFolio k)) (.faultInSwap k2 e)).xarray = some k2
    rw [ev s k f e h c en] at h2' ⊢; simp only at h2'
    have a : findXa e (remXa e s.xarray) = none := by rw [fx, if_pos rfl]
    have b : findSwapDisk e (writeSwapDisk e f.data s.swapDisk) = some f.data := by rw [wd, if_pos rfl]
    exact ⟨{ folioId := k2, data := f.data, swapCache := true, dirty := false, swpEntry := some e }, by simp [stepSwap, h2', a, b, findFolio], rfl, rfl, rfl, by simp [stepSwap, h2', a, b, findXa]⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
