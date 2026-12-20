/-
  OpenGoat P vs NP hub - task 2cc0cb07890d
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-20 01:40 (UTC+2)
-/
import Mathlib

theorem OG.Sbe667cfd68dac9718e48e8348a49a142 : ∀ (x y : ℕ → ℕ) (a b u v : ℕ) (P Q : ℕ → Prop) (k : ℕ), a + 1 ≤ b → u + 1 ≤ v → x u = a → x v = b + 1 → (∀ t, u ≤ t → t + 1 ≤ v → ((x t + 1 = x (t+1) ∨ x t = x (t+1) + 1) ∧ y t = y (t+1)) ∨ (x t = x (t+1) ∧ (y t + 1 = y (t+1) ∨ y t = y (t+1) + 1))) → (∀ t, u ≤ t → t+1 ≤ v → x t = a → x (t+1) = a+1 → P (y t)) → (∀ t, u ≤ t → t+1 ≤ v → x t = b → x (t+1) = b+1 → Q (y t)) → y u ≤ y v → (∀ h l, P h → Q l → l + k ≤ h) → u + (b+1-a) + (y v-y u) + k + k ≤ v := by
  classical
  intro x y a b u v P Q k hab huv hxu hxv hstep hP hQ hyuv hPQ
  have man : ∀ s e, u ≤ s → s ≤ e → e ≤ v →
      ((e:ℤ) - s ≥ ((x e:ℤ) - x s) + ((y e:ℤ) - y s)) ∧ ((e:ℤ) - s ≥ ((x e:ℤ) - x s) - ((y e:ℤ) - y s)) ∧
      ((e:ℤ) - s ≥ -((x e:ℤ) - x s) + ((y e:ℤ) - y s)) ∧ ((e:ℤ) - s ≥ -((x e:ℤ) - x s) - ((y e:ℤ) - y s)) := by
    intro s e hus hse hev
    induction e, hse using Nat.le_induction with
    | base => omega
    | succ e hse ih =>
      have := ih (by omega)
      have hs := hstep e (by omega) (by omega)
      push_cast
      omega
  let Pb := fun t => u ≤ t ∧ x t ≤ b
  have hPb : Pb (Nat.findGreatest Pb (v - 1)) := Nat.findGreatest_spec (m := u) (by omega) ⟨le_rfl, by omega⟩
  have htbv : Nat.findGreatest Pb (v - 1) ≤ v - 1 := Nat.findGreatest_le _
  set tb := Nat.findGreatest Pb (v - 1) with htb
  have hnext : b + 1 ≤ x (tb + 1) := by
    by_cases h : tb + 1 ≤ v - 1
    · have hng := Nat.findGreatest_is_greatest (Nat.lt_succ_self tb) h
      simp only [Pb, not_and, not_le] at hng
      exact hng (by have := hPb.1; omega)
    · have : tb + 1 = v := by omega
      rw [this]; omega
  have hsb := hstep tb hPb.1 (by omega)
  have hxtb : x tb = b ∧ x (tb+1) = b + 1 := by have := hPb.2; omega
  let Pa := fun t => u ≤ t ∧ x t ≤ a
  have hPa : Pa (Nat.findGreatest Pa tb) := Nat.findGreatest_spec (m := u) hPb.1 ⟨le_rfl, by omega⟩
  have htatb : Nat.findGreatest Pa tb ≤ tb := Nat.findGreatest_le _
  set ta := Nat.findGreatest Pa tb with hta
  have hne : ta + 1 ≤ tb := by
    have := hPa.2
    rcases Nat.lt_or_ge ta tb with h | h
    · omega
    · have : ta = tb := by omega
      rw [this] at hPa; have := hPa.2; omega
  have hnexta : a + 1 ≤ x (ta + 1) := by
    have hng := Nat.findGreatest_is_greatest (Nat.lt_succ_self ta) hne
    simp only [Pa, not_and, not_le] at hng
    exact hng (by have := hPa.1; omega)
  have hsa := hstep ta hPa.1 (by omega)
  have hxta : x ta = a ∧ x (ta+1) = a + 1 := by have := hPa.2; omega
  have hPh := hP ta hPa.1 (by omega) hxta.1 hxta.2
  have hQl := hQ tb hPb.1 (by omega) hxtb.1 hxtb.2
  have hkl := hPQ _ _ hPh hQl
  have m1 := (man u ta le_rfl hPa.1 (by omega)).1
  have m2 := (man ta tb hPa.1 htatb (by omega)).2.1
  have m3 := (man tb v hPb.1 (by omega) le_rfl).1
  omega
