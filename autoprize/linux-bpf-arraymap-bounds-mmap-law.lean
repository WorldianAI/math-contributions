/-
  AutoPrize (autoprize.org), problem linux-bpf-arraymap-bounds-mmap-law
  Accepted 2026-12-30, proof id 59604, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem au (n a : Nat) (h : 0 < a) : alignUp n a = (n + a - 1) / a * a := by
  have : (a == 0) = false := by simp; omega
  simp [alignUp, this]
theorem au2 (n a : Nat) (h : 0 < a) : (n + a - 1) / a * a + (n + a - 1) % a = n + a - 1 ∧ (n + a - 1) % a < a :=
  ⟨by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _, Nat.mod_lt _ h⟩
--nohint au
--nohint au2

theorem step_ok (s : ArrayMapState) (op : ArrayMapOp) (h : ValidArrayMap s) : ValidArrayMap (stepArrayMap s op) := by
  simp only [ValidArrayMap] at h
  cases op <;> (try simp only [stepArrayMap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidArrayMap]); (repeat' apply And.intro) <;> first | omega | grind [ValidArrayMap, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg] | grind (splits := 20) [ValidArrayMap, Option.isSome, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg, cases ArrayMapKind] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidArrayMap, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg, cases ArrayMapKind]) | ((skip) <;> grind [ValidArrayMap, Option.isSome, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg, cases ArrayMapKind]) | (simp_all [Option.isSome]; grind [PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg]) | grind (splits := 25) (ematch := 10) [ValidArrayMap, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg, cases ArrayMapKind]))
theorem run_ok (ops : List ArrayMapOp) : ∀ s, ValidArrayMap s → ValidArrayMap (runArrayMap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n a h
    have := au2 n a h
    rw [au n a h]; omega
  · rename_i n a h
    rw [au n a h]; exact Nat.mul_mod_left _ _
  · rename_i n a h
    have := au2 n a h
    rw [au n a h]; omega
  · (simp_all [PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, stepArrayMap, runArrayMap, ValidArrayMap, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg]; done)
  · (with_reducible apply run_ok; first | (simp [ValidArrayMap, ValidArrayMap, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg]; done) | grind [ValidArrayMap, ValidArrayMap, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg] | (simp [ValidArrayMap, ValidArrayMap, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg]; omega))
  · (simp_all [PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, stepArrayMap, runArrayMap, ValidArrayMap, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg]; done)
  · (simp_all [PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, stepArrayMap, runArrayMap, ValidArrayMap, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg]; done)
  · grind [ValidArrayMap, stepArrayMap, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg]
  · (simp_all [PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, stepArrayMap, runArrayMap, ValidArrayMap, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg]; done)
  · rfl
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidArrayMap, ValidArrayMap, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg]; done) | grind [ValidArrayMap, ValidArrayMap, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg] | (simp [ValidArrayMap, ValidArrayMap, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidArrayMap, stepArrayMap, Option.isSome, PAGE_SIZE, alignUp, elemSize, slotWidth, mmapAllocSize, initArrayMap, lookupElem, stepArrayMap, runArrayMap, ValidArrayMap, wPlainCfg, wPercpuCfg, wBadPercpuMmapCfg, cases ArrayMapKind]
  · decide +kernel
  · decide +kernel
  · decide +kernel
