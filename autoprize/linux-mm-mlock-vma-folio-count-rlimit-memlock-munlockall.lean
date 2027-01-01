/-
  AutoPrize (autoprize.org), problem linux-mm-mlock-vma-folio-count-rlimit-memlock-munlockall
  Accepted 2026-12-31, proof id 60760, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List Folio) (e : Folio) (h : findFolio k l = some e) : e ∈ l ∧ e.folioId = k := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem Z1 (k : Nat) (l : List Folio) (h : findFolio k l = none) : ∀ e ∈ l, e.folioId ≠ k := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem Z2 (k : Nat) (l : List Folio) (h : (findFolio k l).isSome = false) : findFolio k l = none := by
  induction l <;> first | grind [findFolio, Option.isSome] | grind (splits := 20) [findFolio, Option.isSome, Option.isSome]
theorem Z3 (l : List Folio) (e : Folio) (hn : NoDupFolios l) (h : e ∈ l) : findFolio e.folioId l = some e := by
  induction l <;> first | grind [findFolio, NoDupFolios] | grind (splits := 20) [findFolio, NoDupFolios, Option.isSome]
theorem Z4 (k : Nat) (l : List Vma) (e : Vma) (h : findVma k l = some e) : e ∈ l ∧ e.vmaId = k := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem Z5 (k : Nat) (l : List Vma) (h : findVma k l = none) : ∀ e ∈ l, e.vmaId ≠ k := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem Z6 (k : Nat) (l : List Vma) (h : (findVma k l).isSome = false) : findVma k l = none := by
  induction l <;> first | grind [findVma, Option.isSome] | grind (splits := 20) [findVma, Option.isSome, Option.isSome]
theorem Z7 (l : List Vma) (e : Vma) (hn : NoDupVmas l) (h : e ∈ l) : findVma e.vmaId l = some e := by
  induction l <;> first | grind [findVma, NoDupVmas] | grind (splits := 20) [findVma, NoDupVmas, Option.isSome]
theorem Z8 (k : Nat) (fn : Vma → Vma) (l : List Vma) (x : Vma) (h : x ∈ updVma k fn l) : x ∈ l ∨ ∃ e, findVma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem Z9 (k : Nat) (fn : Vma → Vma) (l : List Vma) (hf : ∀ e, (fn e).vmaId = e.vmaId) : findVma k (updVma k fn l) = (findVma k l).map fn := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem Z10 (k j : Nat) (fn : Vma → Vma) (l : List Vma) (hf : ∀ e, (fn e).vmaId = e.vmaId) (h : j ≠ k) : findVma j (updVma k fn l) = findVma j l := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem Z11 (k : Nat) (fn : Vma → Vma) (l : List Vma) (x : Vma) (hf : ∀ e, (fn e).vmaId = e.vmaId) (hn : NoDupVmas l) (h : x ∈ updVma k fn l) : (x ∈ l ∧ x.vmaId ≠ k) ∨ ∃ e, findVma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVma, updVma, NoDupVmas, Z8, Z4] | grind (splits := 20) [findVma, updVma, NoDupVmas, Z8, Z4, Option.isSome]
theorem Z12 (k : Nat) (fn : Vma → Vma) (l : List Vma) (e : Vma) (h : findVma k l = some e) : sumLockedVmaPages (updVma k fn l) + ((if e.vmLocked then e.folioIds.length else 0)) = sumLockedVmaPages l + ((if (fn e).vmLocked then (fn e).folioIds.length else 0)) := by
  induction l <;> first | grind [findVma, updVma, sumLockedVmaPages] | grind (splits := 20) [findVma, updVma, sumLockedVmaPages, Option.isSome]
theorem Z13 (k : Nat) (l : List Vma) (e : Vma) (h : findVma k l = some e) : ((if e.vmLocked then e.folioIds.length else 0)) ≤ sumLockedVmaPages l := by
  induction l <;> first | grind [findVma, sumLockedVmaPages] | grind (splits := 20) [findVma, sumLockedVmaPages, Option.isSome]
theorem Z14 (k : Nat) (fn : Vma → Vma) (l : List Vma) : (updVma k fn l).length = l.length := by
  induction l <;> first | grind [updVma] | grind (splits := 20) [updVma, Option.isSome]
theorem Z15 (k : Nat) (fn : Vma → Vma) (l : List Vma) (hf : ∀ e, (fn e).vmaId = e.vmaId) (h : NoDupVmas l) : NoDupVmas (updVma k fn l) := by
  induction l <;> first | grind [updVma, NoDupVmas, Z4, Z8] | grind (splits := 20) [updVma, NoDupVmas, Z4, Z8, Option.isSome]
theorem Z16 (l m : List Vma) : sumLockedVmaPages (l ++ m) = sumLockedVmaPages l + sumLockedVmaPages m := by
  induction l <;> first | grind [sumLockedVmaPages] | grind (splits := 20) [sumLockedVmaPages, Option.isSome]
theorem Z17 (l : List Folio) (a : Folio) (h : NoDupFolios l) (h2 : ∀ x ∈ l, x.folioId ≠ a.folioId) : NoDupFolios (l ++ [a]) := by
  induction l <;> first | grind [NoDupFolios] | grind (splits := 20) [NoDupFolios, Option.isSome]
theorem Z18 (l : List Vma) (a : Vma) (h : NoDupVmas l) (h2 : ∀ x ∈ l, x.vmaId ≠ a.vmaId) : NoDupVmas (l ++ [a]) := by
  induction l <;> first | grind [NoDupVmas] | grind (splits := 20) [NoDupVmas, Option.isSome]
theorem Z19 (fids : List Nat) (l : List Folio) : (incFolios fids l).length ≤ l.length := by
  induction l <;> first | grind [incFolios] | grind (splits := 20) [incFolios, Option.isSome]
theorem Z20 (fids : List Nat) (l : List Folio) : (incFolios fids l).length = l.length := by
  induction l <;> first | grind [incFolios] | grind (splits := 20) [incFolios, Option.isSome]
theorem Z21 (fids : List Nat) (l : List Folio) (x : Folio) (h : x ∈ incFolios fids l) : ∃ y ∈ l, y.folioId = x.folioId := by
  induction l <;> first | grind [incFolios] | grind (splits := 20) [incFolios, Option.isSome]
theorem Z22 (fids : List Nat) (l : List Folio) (h : NoDupFolios l) : NoDupFolios (incFolios fids l) := by
  induction l <;> first | grind [incFolios, NoDupFolios, Z21] | grind (splits := 20) [incFolios, NoDupFolios, Z21, Option.isSome]
theorem Z23 (fids : List Nat) (l : List Folio) : (decFolios fids l).length ≤ l.length := by
  induction l <;> first | grind [decFolios] | grind (splits := 20) [decFolios, Option.isSome]
theorem Z24 (fids : List Nat) (l : List Folio) : (decFolios fids l).length = l.length := by
  induction l <;> first | grind [decFolios] | grind (splits := 20) [decFolios, Option.isSome]
theorem Z25 (fids : List Nat) (l : List Folio) (x : Folio) (h : x ∈ decFolios fids l) : ∃ y ∈ l, y.folioId = x.folioId := by
  induction l <;> first | grind [decFolios] | grind (splits := 20) [decFolios, Option.isSome]
theorem Z26 (fids : List Nat) (l : List Folio) (h : NoDupFolios l) : NoDupFolios (decFolios fids l) := by
  induction l <;> first | grind [decFolios, NoDupFolios, Z25] | grind (splits := 20) [decFolios, NoDupFolios, Z25, Option.isSome]
theorem Z27 (l m : List Folio) : NoDupFolios (l ++ m) ↔ NoDupFolios l ∧ NoDupFolios m ∧ ∀ x ∈ l, ∀ y ∈ m, x.folioId ≠ y.folioId := by
  induction l <;> first | grind [NoDupFolios] | grind (splits := 20) [NoDupFolios, Option.isSome]
theorem Z28 (l m : List Vma) : NoDupVmas (l ++ m) ↔ NoDupVmas l ∧ NoDupVmas m ∧ ∀ x ∈ l, ∀ y ∈ m, x.vmaId ≠ y.vmaId := by
  induction l <;> first | grind [NoDupVmas] | grind (splits := 20) [NoDupVmas, Option.isSome]
theorem Z29 (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem Z30 (fid : Nat) (l : List Folio) (x : Folio) (h : findFolio fid l = some x) : x ∈ l ∧ (x.folioId == fid) := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem Z31 (fid : Nat) (l : List Folio) (h : findFolio fid l = none) : ∀ x ∈ l, ¬(x.folioId == fid) := by
  induction l <;> first | grind [findFolio] | grind (splits := 20) [findFolio, Option.isSome]
theorem Z32 (vid : Nat) (l : List Vma) (x : Vma) (h : findVma vid l = some x) : x ∈ l ∧ (x.vmaId == vid) := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem Z33 (vid : Nat) (l : List Vma) (h : findVma vid l = none) : ∀ x ∈ l, ¬(x.vmaId == vid) := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem Z34 (fs : List Folio) (l : List Nat) : allFoliosExist fs l = true ↔ ∀ x ∈ l, ((findFolio x fs).isSome) := by
  induction l <;> first | grind [allFoliosExist] | grind (splits := 20) [allFoliosExist, Option.isSome]
theorem Z35 (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem Z36 (fs : List Folio) (l m : List Nat) : allFoliosExist fs (l ++ m) = (allFoliosExist fs l && allFoliosExist fs m) := by
  induction l <;> first | grind [allFoliosExist] | grind (splits := 20) [allFoliosExist, Option.isSome]
theorem Z37 (fid : Nat) (l m : List Vma) : countLockedVmasContaining fid (l ++ m) = countLockedVmasContaining fid l + countLockedVmasContaining fid m := by
  induction l <;> first | grind [countLockedVmasContaining] | grind (splits := 20) [countLockedVmasContaining, Option.isSome]
theorem Z38  (l m : List Vma) : sumLockedVmaPages  (l ++ m) = sumLockedVmaPages  l + sumLockedVmaPages  m := by
  induction l <;> first | grind [sumLockedVmaPages] | grind (splits := 20) [sumLockedVmaPages, Option.isSome]
theorem Z39 (fid : Nat) (k : Nat) (fn : Vma → Vma) (l : List Vma) (e : Vma) (h : findVma k l = some e) : countLockedVmasContaining fid (updVma k fn l) + ((if e.vmLocked && memNat fid e.folioIds then 1 else 0)) = countLockedVmasContaining fid l + ((if (fn e).vmLocked && memNat fid (fn e).folioIds then 1 else 0)) := by
  induction l <;> first | grind [findVma, updVma, countLockedVmasContaining] | grind (splits := 20) [findVma, updVma, countLockedVmasContaining, Option.isSome]
theorem Z40 (fid : Nat) (k : Nat) (l : List Vma) (e : Vma) (h : findVma k l = some e) : ((if e.vmLocked && memNat fid e.folioIds then 1 else 0)) ≤ countLockedVmasContaining fid l := by
  induction l <;> first | grind [findVma, countLockedVmasContaining] | grind (splits := 20) [findVma, countLockedVmasContaining, Option.isSome]
theorem Z41 (k : Nat) (l : List Nat) : memNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [memNat]
  | cons a0 t ih => simp only [memNat]; first | grind | (split <;> grind)
theorem Z42 (l : List Nat) : (noDupNatsBool l = true) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNatsBool]
  | cons a0 t ih => first | (simp only [noDupNatsBool, List.nodup_cons, ih, Z41]; done) | grind [noDupNatsBool, List.nodup_cons, Z41]
theorem Z43 (l : List Folio) : (NoDupFolios l) ↔ (l.map (·.folioId)).Nodup := by
  induction l with
  | nil => simp [NoDupFolios]
  | cons a0 t ih => simp only [NoDupFolios, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem Z44 (l : List Vma) : (NoDupVmas l) ↔ (l.map (·.vmaId)).Nodup := by
  induction l with
  | nil => simp [NoDupVmas]
  | cons a0 t ih => simp only [NoDupVmas, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem Z45 (a : Folio) (l : List Folio) (h : NoDupFolios l) (h2 : ∀ x ∈ l, x.folioId ≠ a.folioId) : NoDupFolios (l ++ [a]) := by
  rw [Z43] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z46 (fids : List Nat) (l : List Folio) : ((incFolios fids l).map (·.folioId)).Sublist (l.map (·.folioId)) := by
  induction l with
  | nil => simp [incFolios]
  | cons a0 t ih =>
    simp only [incFolios, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z47 (fids : List Nat) (l : List Folio) (h : NoDupFolios l) : NoDupFolios (incFolios fids l) := by
  rw [Z43] at h ⊢; exact h.sublist (Z46 fids l)
theorem Z48 (fids : List Nat) (l : List Folio) : ((decFolios fids l).map (·.folioId)).Sublist (l.map (·.folioId)) := by
  induction l with
  | nil => simp [decFolios]
  | cons a0 t ih =>
    simp only [decFolios, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z49 (fids : List Nat) (l : List Folio) (h : NoDupFolios l) : NoDupFolios (decFolios fids l) := by
  rw [Z43] at h ⊢; exact h.sublist (Z48 fids l)
theorem Z50 (a : Vma) (l : List Vma) (h : NoDupVmas l) (h2 : ∀ x ∈ l, x.vmaId ≠ a.vmaId) : NoDupVmas (l ++ [a]) := by
  rw [Z44] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z51 (vid : Nat) (fn : Vma → Vma) (l : List Vma) (hf_fn : ∀ x, (fn x).vmaId = x.vmaId) : ((updVma vid fn l).map (·.vmaId)).Sublist (l.map (·.vmaId)) := by
  induction l with
  | nil => simp [updVma]
  | cons a0 t ih =>
    simp only [updVma, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z52 (vid : Nat) (fn : Vma → Vma) (l : List Vma) (hf_fn : ∀ x, (fn x).vmaId = x.vmaId) (h : NoDupVmas l) : NoDupVmas (updVma vid fn l) := by
  rw [Z44] at h ⊢; exact h.sublist (Z51 vid fn l hf_fn)
theorem Z53 (fid : Nat) (k0 : Nat) (l0 : List Vma) (e0 : Vma) (h : findVma k0 l0 = some e0) : (if e0.vmLocked && memNat fid e0.folioIds then 1 else 0) ≤ countLockedVmasContaining fid l0 := by
  induction l0 with
  | nil => simp [findVma] at h
  | cons a0 t0 ih =>
    simp only [findVma] at h; split at h
    · cases h; simp only [countLockedVmasContaining]; omega
    · have := ih h; simp only [countLockedVmasContaining]; omega
theorem Z54  (k0 : Nat) (l0 : List Vma) (e0 : Vma) (h : findVma k0 l0 = some e0) : (if e0.vmLocked then e0.folioIds.length else 0) ≤ sumLockedVmaPages l0 := by
  induction l0 with
  | nil => simp [findVma] at h
  | cons a0 t0 ih =>
    simp only [findVma] at h; split at h
    · cases h; simp only [sumLockedVmaPages]; omega
    · have := ih h; simp only [sumLockedVmaPages]; omega
theorem Z55 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z56 (l : List Folio) (hn : noDupNatsBool (l.map (·.folioId)) = true) (x y : Folio) (hx : x ∈ l) (hy : y ∈ l) (e : x.folioId = y.folioId) : x = y := by
  rw [Z42] at hn; exact Z55 _ l hn x y hx hy e
theorem Z57 (l : List Folio) (a : Folio) (hn : noDupNatsBool (l.map (·.folioId)) = true) (h : ∀ y ∈ l, y.folioId ≠ a.folioId) : noDupNatsBool ((l ++ [a]).map (·.folioId)) = true := by
  rw [Z42] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem Z58 (l : List Folio) (hn : NoDupFolios l) (x y : Folio) (hx : x ∈ l) (hy : y ∈ l) (e : x.folioId = y.folioId) : x = y := by
  rw [Z43] at hn; exact Z55 _ l hn x y hx hy e
theorem Z59 (l : List Vma) (hn : noDupNatsBool (l.map (·.vmaId)) = true) (x y : Vma) (hx : x ∈ l) (hy : y ∈ l) (e : x.vmaId = y.vmaId) : x = y := by
  rw [Z42] at hn; exact Z55 _ l hn x y hx hy e
theorem Z60 (l : List Vma) (a : Vma) (hn : noDupNatsBool (l.map (·.vmaId)) = true) (h : ∀ y ∈ l, y.vmaId ≠ a.vmaId) : noDupNatsBool ((l ++ [a]).map (·.vmaId)) = true := by
  rw [Z42] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem Z61 (l : List Vma) (hn : NoDupVmas l) (x y : Vma) (hx : x ∈ l) (hy : y ∈ l) (e : x.vmaId = y.vmaId) : x = y := by
  rw [Z44] at hn; exact Z55 _ l hn x y hx hy e
theorem Z62 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (x : Vma) (h : x ∈ updVma vid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.vmaId = vid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updVma] at h
  | cons a0 t ih => simp only [updVma] at h; grind
theorem Z63 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (h : ∀ y ∈ l, y.vmaId ≠ vid0) : updVma vid0 fn0 l = l := by
  induction l with
  | nil => simp [updVma]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updVma, *]
theorem Z64 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : (l.map (·.vmaId)).Nodup) (x : Vma) (h : x ∈ updVma vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ ∃ y ∈ l, y.vmaId = vid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updVma] at h
  | cons a0 t ih => have hz := Z63 vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updVma] at h; grind
theorem Z65 (fid0 : Nat) (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (e : Vma) (hn : (l.map (·.vmaId)).Nodup) (hm : e ∈ l) (hk : e.vmaId = vid0) : countLockedVmasContaining fid0 (updVma vid0 fn0 l) + countLockedVmasContaining fid0 [e] = countLockedVmasContaining fid0 l + countLockedVmasContaining fid0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z63 vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updVma, countLockedVmasContaining, w, hk]; try omega
    · have := i g; have c : ¬ (a0.vmaId = vid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updVma, countLockedVmasContaining, c] at *; omega
theorem Z66 (fid0 : Nat) (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (e : Vma) (hn : noDupNatsBool (l.map (·.vmaId)) = true) (hm : e ∈ l) (hk : e.vmaId = vid0) : countLockedVmasContaining fid0 (updVma vid0 fn0 l) + countLockedVmasContaining fid0 [e] = countLockedVmasContaining fid0 l + countLockedVmasContaining fid0 [fn0 e] := by
  rw [Z42] at hn; exact Z65 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z66 => countLockedVmasContaining fid0 (updVma vid0 fn0 l), e ∈ l
theorem Z67 (fid0 : Nat) (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (e : Vma) (hn : NoDupVmas l) (hm : e ∈ l) (hk : e.vmaId = vid0) : countLockedVmasContaining fid0 (updVma vid0 fn0 l) + countLockedVmasContaining fid0 [e] = countLockedVmasContaining fid0 l + countLockedVmasContaining fid0 [fn0 e] := by
  rw [Z44] at hn; exact Z65 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z67 => countLockedVmasContaining fid0 (updVma vid0 fn0 l), e ∈ l
theorem Z68  (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (e : Vma) (hn : (l.map (·.vmaId)).Nodup) (hm : e ∈ l) (hk : e.vmaId = vid0) : sumLockedVmaPages  (updVma vid0 fn0 l) + sumLockedVmaPages  [e] = sumLockedVmaPages  l + sumLockedVmaPages  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z63 vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updVma, sumLockedVmaPages, w, hk]; try omega
    · have := i g; have c : ¬ (a0.vmaId = vid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updVma, sumLockedVmaPages, c] at *; omega
theorem Z69  (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (e : Vma) (hn : noDupNatsBool (l.map (·.vmaId)) = true) (hm : e ∈ l) (hk : e.vmaId = vid0) : sumLockedVmaPages  (updVma vid0 fn0 l) + sumLockedVmaPages  [e] = sumLockedVmaPages  l + sumLockedVmaPages  [fn0 e] := by
  rw [Z42] at hn; exact Z68 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z69 => sumLockedVmaPages  (updVma vid0 fn0 l), e ∈ l
theorem Z70  (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (e : Vma) (hn : NoDupVmas l) (hm : e ∈ l) (hk : e.vmaId = vid0) : sumLockedVmaPages  (updVma vid0 fn0 l) + sumLockedVmaPages  [e] = sumLockedVmaPages  l + sumLockedVmaPages  [fn0 e] := by
  rw [Z44] at hn; exact Z68 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z70 => sumLockedVmaPages  (updVma vid0 fn0 l), e ∈ l
theorem Z71 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) : findVma vid0 (updVma vid0 fn0 l) = (findVma vid0 l).map fn0 := by
  induction l with
  | nil => simp [updVma, findVma]
  | cons a0 t ih => by_cases c : a0.vmaId = vid0 <;> simp [updVma, findVma, c, hf, ih]
theorem Z72 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (j : Nat) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hj : j ≠ vid0) : findVma j (updVma vid0 fn0 l) = findVma j l := by
  induction l with
  | nil => simp [updVma, findVma]
  | cons a0 t ih => by_cases c : a0.vmaId = vid0 <;> by_cases c2 : a0.vmaId = j <;> first | (simp [updVma, findVma, c, c2, hf, ih]; done) | (simp [updVma, findVma, c, c2, hf, ih] <;> simp_all; done) | grind [updVma, findVma]
theorem Z73 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (y : Vma) (hn : noDupNatsBool (l.map (·.vmaId)) = true) (h : y ∈ l) : (y ∈ updVma vid0 fn0 l ∧ y.vmaId ≠ vid0) ∨ (fn0 y ∈ updVma vid0 fn0 l ∧ y.vmaId = vid0) := by
  rw [Z42] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z63 vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.vmaId = vid0
      · exact Or.inr ⟨by simp [updVma, c], c⟩
      · exact Or.inl ⟨by simp [updVma, c], c⟩
    · by_cases c : a0.vmaId = vid0
      · have e : y.vmaId ≠ vid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updVma, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updVma, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updVma, c, q.1], q.2⟩
grind_pattern Z73 => updVma vid0 fn0 l, y ∈ l
theorem Z74 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (y : Vma) (hn : NoDupVmas l) (h : y ∈ l) : (y ∈ updVma vid0 fn0 l ∧ y.vmaId ≠ vid0) ∨ (fn0 y ∈ updVma vid0 fn0 l ∧ y.vmaId = vid0) := by
  rw [Z44] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z63 vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.vmaId = vid0
      · exact Or.inr ⟨by simp [updVma, c], c⟩
      · exact Or.inl ⟨by simp [updVma, c], c⟩
    · by_cases c : a0.vmaId = vid0
      · have e : y.vmaId ≠ vid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updVma, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updVma, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updVma, c, q.1], q.2⟩
grind_pattern Z74 => updVma vid0 fn0 l, y ∈ l
theorem Z75 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (e x : Vma) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : noDupNatsBool (l.map (·.vmaId)) = true) (hm : e ∈ l) (hk : e.vmaId = vid0) (h : x ∈ updVma vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ x = fn0 e := by
  have q := hn; rw [Z42] at q
  rcases Z64 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z59 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z75 => x ∈ updVma vid0 fn0 l, e ∈ l
theorem Z76 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (e x : Vma) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : NoDupVmas l) (hm : e ∈ l) (hk : e.vmaId = vid0) (h : x ∈ updVma vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ x = fn0 e := by
  have q := hn; rw [Z44] at q
  rcases Z64 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z61 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z76 => x ∈ updVma vid0 fn0 l, e ∈ l
theorem Z77 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : noDupNatsBool (l.map (·.vmaId)) = true) (x : Vma) (h : x ∈ updVma vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ ∃ y ∈ l, y.vmaId = vid0 ∧ x = fn0 y := by
  rw [Z42] at hn; exact Z64 (hf := hf) (hn := hn) (h := h) ..
theorem Z78 (vid0 : Nat) (fn0 : Vma → Vma) (l : List Vma) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : NoDupVmas l) (x : Vma) (h : x ∈ updVma vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ ∃ y ∈ l, y.vmaId = vid0 ∧ x = fn0 y := by
  rw [Z44] at hn; exact Z64 (hf := hf) (hn := hn) (h := h) ..
theorem Z79 (fid0 : Nat) (l : List Folio) (e : Folio) (h : findFolio fid0 l = some e) : e ∈ l ∧ (e.folioId == fid0) := by
  induction l generalizing e with
  | nil => simp [findFolio] at h
  | cons a0 t ih => first | grind [findFolio] | (simp only [findFolio] at h; (repeat' split at h) <;> grind)
grind_pattern Z79 => findFolio fid0 l, some e
theorem Z80 (fid0 : Nat) (l : List Folio) (e : Folio) (h : findFolio fid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findFolio] at h
  | cons a0 t ih => first | grind [findFolio] | (simp only [findFolio] at h; (repeat' split at h) <;> grind)
theorem Z81 (vid0 : Nat) (l : List Vma) (e : Vma) (h : findVma vid0 l = some e) : e ∈ l ∧ (e.vmaId == vid0) := by
  induction l generalizing e with
  | nil => simp [findVma] at h
  | cons a0 t ih => first | grind [findVma] | (simp only [findVma] at h; (repeat' split at h) <;> grind)
grind_pattern Z81 => findVma vid0 l, some e
theorem Z82 (vid0 : Nat) (l : List Vma) (e : Vma) (h : findVma vid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findVma] at h
  | cons a0 t ih => first | grind [findVma] | (simp only [findVma] at h; (repeat' split at h) <;> grind)
theorem Z83 (fid0 : Nat) (l : List Vma) (e : Vma) (h : e ∈ l) : countLockedVmasContaining fid0 [e] ≤ countLockedVmasContaining fid0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countLockedVmasContaining]; omega
                    · have := ih g; simp only [countLockedVmasContaining] at *; omega
grind_pattern Z83 => countLockedVmasContaining fid0 l, e ∈ l
theorem Z84  (l : List Vma) (e : Vma) (h : e ∈ l) : sumLockedVmaPages  [e] ≤ sumLockedVmaPages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumLockedVmaPages]; omega
                    · have := ih g; simp only [sumLockedVmaPages] at *; omega
grind_pattern Z84 => sumLockedVmaPages  l, e ∈ l
theorem Z85 (l : List Folio) : NoDupFolios l ↔ l.Pairwise (fun uu vv => uu.folioId ≠ vv.folioId) := by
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
theorem Z86 (l m : List Folio) (h : m.Sublist l) (h2 : NoDupFolios l) : NoDupFolios m := by
  rw [Z85] at *; exact h2.sublist h
theorem Z87 (l : List Folio) (h : NoDupFolios l) : NoDupFolios l.tail := Z86 _ _ (List.tail_sublist _) h
theorem Z88 (l : List Folio) (h : NoDupFolios l) : NoDupFolios l.dropLast := Z86 _ _ (List.dropLast_sublist _) h
theorem Z89 (l : List Vma) : NoDupVmas l ↔ l.Pairwise (fun uu vv => uu.vmaId ≠ vv.vmaId) := by
  induction l with
  | nil => simp [NoDupVmas]
  | cons a t ih => first | (simp only [NoDupVmas, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupVmas]
    | cons c u =>
      simp only [NoDupVmas] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem Z90 (l m : List Vma) (h : m.Sublist l) (h2 : NoDupVmas l) : NoDupVmas m := by
  rw [Z89] at *; exact h2.sublist h
theorem Z91 (l : List Vma) (h : NoDupVmas l) : NoDupVmas l.tail := Z90 _ _ (List.tail_sublist _) h
theorem Z92 (l : List Vma) (h : NoDupVmas l) : NoDupVmas l.dropLast := Z90 _ _ (List.dropLast_sublist _) h
theorem fi (w : Nat) (a : List Nat) (l : List Folio) : (findFolio w (incFolios a l)).isSome = (findFolio w l).isSome := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp only [incFolios, findFolio]
    have : (if memNat b.folioId a = true then { b with mlockCount := b.mlockCount + 1, unevictable := true } else b).folioId = b.folioId := by split <;> rfl
    rw [this]; split <;> simp [ih]
theorem fd (w : Nat) (a : List Nat) (l : List Folio) : (findFolio w (decFolios a l)).isSome = (findFolio w l).isSome := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp only [decFolios, findFolio]
    have : (if memNat b.folioId a = true then { b with mlockCount := b.mlockCount - 1, unevictable := decide (0 < b.mlockCount - 1) } else b).folioId = b.folioId := by split <;> rfl
    rw [this]; split <;> simp [ih]
theorem fz (w : Nat) (l : List Folio) : (findFolio w (l.map (fun f => { f with mlockCount := 0, unevictable := false }))).isSome = (findFolio w l).isSome := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [List.map_cons, findFolio]; split <;> simp [ih]
theorem ac (f g : List Folio) (l : List Nat) (h : ∀ w, (findFolio w g).isSome = (findFolio w f).isSome) : allFoliosExist g l = allFoliosExist f l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [allFoliosExist, h, ih]
theorem ai (a : List Nat) (l : List Folio) (x : List Nat) : allFoliosExist (incFolios a l) x = allFoliosExist l x := ac _ _ _ (fun w => fi w a l)
theorem ad (a : List Nat) (l : List Folio) (x : List Nat) : allFoliosExist (decFolios a l) x = allFoliosExist l x := ac _ _ _ (fun w => fd w a l)
theorem az (l : List Folio) (x : List Nat) : allFoliosExist (l.map (fun f => { f with mlockCount := 0, unevictable := false })) x = allFoliosExist l x := ac _ _ _ (fun w => fz w l)
theorem ao (f : Folio) (l : List Folio) (x : List Nat) (h : allFoliosExist l x = true) : allFoliosExist (f :: l) x = true := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    simp only [allFoliosExist, Bool.and_eq_true] at h ⊢; refine ⟨?_, ih h.2⟩
    simp only [findFolio]; split
    · rfl
    · exact h.1
theorem am (f : List Folio) (l : List Nat) (k : Nat) (h : allFoliosExist f l = true) (hk : (findFolio k f).isSome = false) : memNat k l = false := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [allFoliosExist, Bool.and_eq_true] at h; simp only [memNat, ih h.2, Bool.or_false]
    by_cases c : k = a
    · subst c; rw [h.1] at hk; cases hk
    · simpa using c
theorem cz (f : List Folio) (k : Nat) (l : List Vma) (h : ∀ v ∈ l, allFoliosExist f v.folioIds = true) (hk : ¬ (findFolio k f).isSome = true) : countLockedVmasContaining k l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [countLockedVmasContaining, am f _ k (h a (by simp)) (by simpa using hk), ih (fun v hv => h v (by simp [hv])), Bool.and_false]; rfl
theorem cu (k i : Nat) (b : Bool) (l : List Vma) (v : Vma) (h : findVma i l = some v) : countLockedVmasContaining k (updVma i (fun x => { x with vmLocked := b }) l) + (if v.vmLocked && memNat k v.folioIds then 1 else 0) = countLockedVmasContaining k l + (if b && memNat k v.folioIds then 1 else 0) := by
  induction l with
  | nil => simp [findVma] at h
  | cons a t ih =>
    simp only [findVma] at h; simp only [updVma]; split at h
    · rename_i c; cases h; simp only [c, if_true, countLockedVmasContaining]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countLockedVmasContaining]; omega
theorem cl (k i : Nat) (l : List Vma) (v : Vma) (h : findVma i l = some v) (hv : ¬ v.vmLocked = true) : countLockedVmasContaining k (updVma i (fun x => { x with vmLocked := true }) l) = countLockedVmasContaining k l + (if memNat k v.folioIds then 1 else 0) := by
  have := cu k i true l v h; simp at hv; simpa [hv] using this
theorem cn (k i : Nat) (l : List Vma) (v : Vma) (h : findVma i l = some v) (hv : ¬ (!v.vmLocked) = true) : countLockedVmasContaining k (updVma i (fun x => { x with vmLocked := false }) l) + (if memNat k v.folioIds then 1 else 0) = countLockedVmasContaining k l := by
  have := cu k i false l v h; simp at hv; simpa [hv] using this
theorem cm (k : Nat) (l : List Vma) : countLockedVmasContaining k (l.map (fun v => { v with vmLocked := false })) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, countLockedVmasContaining, ih]; rfl
theorem sm (l : List Vma) : sumLockedVmaPages (l.map (fun v => { v with vmLocked := false })) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumLockedVmaPages, ih]; rfl
theorem nf (l : List Folio) (h : NoDupFolios l) : NoDupFolios (l.map (fun f => { f with mlockCount := 0, unevictable := false })) := by
  induction l with
  | nil => exact h
  | cons a t ih => refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx; rw [← h2]; exact h.1 y h1
theorem nv (l : List Vma) (h : NoDupVmas l) : NoDupVmas (l.map (fun v => { v with vmLocked := false })) := by
  induction l with
  | nil => exact h
  | cons a t ih => refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx; rw [← h2]; exact h.1 y h1
theorem im (a : List Nat) (l : List Folio) (f : Folio) (h : f ∈ incFolios a l) : ∃ g ∈ l, g.folioId = f.folioId ∧ f.mlockCount = g.mlockCount + (if memNat f.folioId a then 1 else 0) := by
  induction l with
  | nil => simp [incFolios] at h
  | cons b t ih =>
    simp only [incFolios] at h; rcases List.mem_cons.1 h with h | h
    · refine ⟨b, by simp, ?_⟩; rw [h]; split <;> simp_all
    · obtain ⟨g, h1, h2⟩ := ih h; exact ⟨g, by simp [h1], h2⟩
theorem dm (a : List Nat) (l : List Folio) (f : Folio) (h : f ∈ decFolios a l) : ∃ g ∈ l, g.folioId = f.folioId ∧ f.mlockCount = g.mlockCount - (if memNat f.folioId a then 1 else 0) := by
  induction l with
  | nil => simp [decFolios] at h
  | cons b t ih =>
    simp only [decFolios] at h; rcases List.mem_cons.1 h with h | h
    · refine ⟨b, by simp, ?_⟩; rw [h]; split <;> simp_all
    · obtain ⟨g, h1, h2⟩ := ih h; exact ⟨g, by simp [h1], h2⟩
theorem ix (i : Nat) (s : MlockState) (v : Vma) (f : Folio) (hv : ValidMlock s) (h : findVma i s.vmas = some v) (hl : ¬ v.vmLocked = true) (hf : f ∈ incFolios v.folioIds s.folios) : f.mlockCount = countLockedVmasContaining f.folioId (updVma i (fun x => { x with vmLocked := true }) s.vmas) := by
  obtain ⟨g, h1, h2, h3⟩ := im _ _ _ hf
  have c := (hv.2.2.2.1 g h1).1; have d := cl f.folioId i _ v h hl; rw [h2] at c; rw [h3, d, c]
theorem dx (i : Nat) (s : MlockState) (v : Vma) (f : Folio) (hv : ValidMlock s) (h : findVma i s.vmas = some v) (hl : v.vmLocked = true) (hf : f ∈ decFolios v.folioIds s.folios) : f.mlockCount = countLockedVmasContaining f.folioId (updVma i (fun x => { x with vmLocked := false }) s.vmas) := by
  obtain ⟨g, h1, h2, h3⟩ := dm _ _ _ hf
  have c := (hv.2.2.2.1 g h1).1; have d := cn f.folioId i _ v h (by simp [hl]); rw [h2] at c; omega
theorem iu (a : List Nat) (l : List Folio) (h : ∀ g ∈ l, g.unevictable = decide (0 < g.mlockCount)) : ∀ f ∈ incFolios a l, f.unevictable = decide (0 < f.mlockCount) := by
  induction l with
  | nil => simp [incFolios]
  | cons b t ih =>
    intro f hf; simp only [incFolios] at hf; rcases List.mem_cons.1 hf with g | g
    · rw [g]; split
      · simp
      · exact h b (by simp)
    · exact ih (fun x hx => h x (by simp [hx])) f g
theorem du (a : List Nat) (l : List Folio) (h : ∀ g ∈ l, g.unevictable = decide (0 < g.mlockCount)) : ∀ f ∈ decFolios a l, f.unevictable = decide (0 < f.mlockCount) := by
  induction l with
  | nil => simp [decFolios]
  | cons b t ih =>
    intro f hf; simp only [decFolios] at hf; rcases List.mem_cons.1 hf with g | g
    · rw [g]; split
      · rfl
      · exact h b (by simp)
    · exact ih (fun x hx => h x (by simp [hx])) f g

set_option maxHeartbeats 0 in
theorem Z93 (s : MlockState) (op : MlockOp) (h : ValidMlock s) : ValidMlock (stepMlock s op) := by
  have hv0 := h
  simp only [ValidMlock] at h
  cases op <;> (try simp only [stepMlock]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMlock]); (repeat' apply And.intro)))
  · grind [findFolio, Z0, Z1, Z2, Z30, Z31, Z80]
  · grind [findFolio, NoDupFolios, Z0, Z1, Z2, Z3, Z17, Z27, Z30, Z31, Z45, Z80, Z87, Z88, nf]
  · grind [findFolio, NoDupVmas, Z0, Z1, Z2, Z18, Z28, Z30, Z31, Z50, Z80, Z91, Z92, nv]
  · grind [noDupNatsBool, findFolio, allFoliosExist, Z0, Z1, Z2, Z30, Z31, Z34, Z36, Z80, az, ao]
  · grind [findFolio, countLockedVmasContaining, Z0, Z1, Z2, Z30, Z31, Z37, Z39, Z40, Z53, Z80, cz, cl, cn, cm, ix, dx]
  · omega
  · grind [findFolio, Z0, Z1, Z2, Z30, Z31, Z80]
  · grind [noDupNatsBool, findVma, allFoliosExist, NoDupFolios, Z4, Z5, Z6, Z17, Z27, Z32, Z33, Z36, Z45, Z82, Z87, Z88, az, ao, nf]
  · grind [noDupNatsBool, findVma, allFoliosExist, Z4, Z5, Z6, Z32, Z33, Z36, Z82, az, ao]
  · grind [noDupNatsBool, findVma, allFoliosExist, NoDupVmas, Z4, Z5, Z6, Z7, Z18, Z28, Z32, Z33, Z36, Z50, Z82, Z91, Z92, az, ao, nv]
  · grind [noDupNatsBool, findVma, allFoliosExist, Z4, Z5, Z6, Z32, Z33, Z36, Z82, az, ao]
  · grind [noDupNatsBool, findVma, allFoliosExist, countLockedVmasContaining, Z4, Z5, Z6, Z32, Z33, Z36, Z37, Z82, az, ao, cm]
  · grind [noDupNatsBool, findVma, allFoliosExist, sumLockedVmaPages, Z4, Z5, Z6, Z13, Z16, Z32, Z33, Z36, Z38, Z54, Z82, az, ao, sm]
  · grind [noDupNatsBool, findVma, allFoliosExist, Z4, Z5, Z6, Z32, Z33, Z36, Z82, az, ao]
  · grind [findVma, incFolios, NoDupFolios, Z4, Z5, Z6, Z17, Z19, Z20, Z21, Z22, Z27, Z32, Z33, Z45, Z47, Z82, Z87, Z88, nf]
  · grind [findVma, updVma, NoDupVmas, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z14, Z15, Z18, Z28, Z32, Z33, Z50, Z52, Z62, Z71, Z72, Z78, Z82, Z91, Z92, nv]
  · grind [noDupNatsBool, findVma, updVma, allFoliosExist, incFolios, Z4, Z5, Z6, Z8, Z9, Z10, Z14, Z19, Z20, Z21, Z32, Z33, Z36, Z62, Z71, Z72, Z77, Z82, ai, az, ao]
  · intro f hf; exact ⟨ix _ s _ f h (by assumption) (by assumption) hf, iu _ _ (fun g hg => (h.2.2.2.1 g hg).2) f hf⟩
  · grind [findVma, updVma, sumLockedVmaPages, Z4, Z5, Z6, Z8, Z9, Z10, Z12, Z13, Z14, Z16, Z32, Z33, Z38, Z54, Z62, Z71, Z72, Z82, sm]
  · grind [findVma, Z4, Z5, Z6, Z32, Z33, Z82]
  · grind [findVma, decFolios, NoDupFolios, Z4, Z5, Z6, Z17, Z23, Z24, Z25, Z26, Z27, Z32, Z33, Z45, Z49, Z82, Z87, Z88, nf]
  · grind [findVma, updVma, NoDupVmas, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z14, Z15, Z18, Z28, Z32, Z33, Z50, Z52, Z62, Z71, Z72, Z78, Z82, Z91, Z92, nv]
  · grind [noDupNatsBool, findVma, updVma, allFoliosExist, decFolios, Z4, Z5, Z6, Z8, Z9, Z10, Z14, Z23, Z24, Z25, Z32, Z33, Z36, Z62, Z71, Z72, Z77, Z82, ad, az, ao]
  · intro f hf; exact ⟨dx _ s _ f h (by assumption) (by simp_all) hf, du _ _ (fun g hg => (h.2.2.2.1 g hg).2) f hf⟩
  · grind [findVma, updVma, sumLockedVmaPages, Z4, Z5, Z6, Z8, Z9, Z10, Z12, Z13, Z14, Z16, Z32, Z33, Z38, Z54, Z62, Z71, Z72, Z82, sm]
  · grind [findVma, Z4, Z5, Z6, Z32, Z33, Z82]
  · grind [NoDupFolios, Z17, Z27, Z45, Z87, Z88, nf]
  · grind [NoDupVmas, Z18, Z28, Z50, Z91, Z92, nv]
  · grind [noDupNatsBool, allFoliosExist, Z36, az, ao]
  · grind [countLockedVmasContaining, Z37, cm]
  · grind [sumLockedVmaPages, Z16, Z38, sm]
  · omega
theorem Z94 (ops : List MlockOp) : ∀ s, ValidMlock s → ValidMlock (runMlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (Z93 s a h)
theorem Z95 (rlim : Nat) (cap : Bool) : ValidMlock (initMlock rlim cap) := by
  first | (simp [ValidMlock, initMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]; done) | grind [ValidMlock, initMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx] | (simp [ValidMlock, initMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]; omega)
theorem Z96 (rlim : Nat) (cap : Bool) (ops : List MlockOp) : ValidMlock (runMlock (initMlock rlim cap) ops) := Z94 ops _ (Z95 rlim cap)
grind_pattern Z96 => runMlock (initMlock rlim cap) ops

theorem cp (k : Nat) (l : List Vma) (v : Vma) (h : v ∈ l) (hv : v.vmLocked = true) (hm : memNat k v.folioIds = true) : 0 < countLockedVmasContaining k l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [countLockedVmasContaining]; rcases List.mem_cons.1 h with e | h
    · subst e; simp only [hv, hm, Bool.and_self, if_true]; omega
    · have := ih h; omega

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z94)); apply And.intro) | intro _)
  · (with_reducible apply Z94; first | (simp [ValidMlock, initMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]; done) | grind [ValidMlock, initMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx] | (simp [ValidMlock, initMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]; omega))
  · (simp_all [memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, initMlock, stepMlock, runMlock, NoDupFolios, NoDupVmas, ValidMlock, mlockWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]; done)
  · grind [ValidMlock, stepMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]
  · grind [ValidMlock, stepMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]
  · (simp_all [memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, initMlock, stepMlock, runMlock, NoDupFolios, NoDupVmas, ValidMlock, mlockWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]; done)
  · (simp_all [memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, initMlock, stepMlock, runMlock, NoDupFolios, NoDupVmas, ValidMlock, mlockWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]; done)
  · (simp_all [memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, initMlock, stepMlock, runMlock, NoDupFolios, NoDupVmas, ValidMlock, mlockWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]; done)
  · (simp_all [memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, initMlock, stepMlock, runMlock, NoDupFolios, NoDupVmas, ValidMlock, mlockWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]; done)
  · rfl
  · grind [ValidMlock, stepMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]
  · grind [ValidMlock, stepMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]
  · grind [ValidMlock, stepMlock, memNat, noDupNatsBool, findFolio, findVma, updVma, allFoliosExist, incFolios, decFolios, countLockedVmasContaining, sumLockedVmaPages, NoDupFolios, NoDupVmas, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z45, Z47, Z49, Z50, Z52, Z53, Z54, Z62, Z71, Z72, Z77, Z78, Z80, Z82, Z87, Z88, Z91, Z92, ai, ad, az, ao, cz, cl, cn, cm, sm, nf, nv, im, dm, ix, dx]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
