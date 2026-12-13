/-
  OpenGoat P vs NP hub - task d629aa16ab60
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 15:02 (UTC+2)
-/
import Mathlib

theorem OGW_hit : ∀ (n K L len : ℕ) (adj : Fin n → Fin n → Bool) (f : Equiv.Perm (Fin n)) (p : Fin (len + 1) → Fin n), (∀ u v, adj u v = true → (f u).val ≤ (f v).val + K ∧ (f v).val ≤ (f u).val + K) → (∀ (i : ℕ) (hi : i < len), adj (p ⟨i, Nat.lt_succ_of_lt hi⟩) (p ⟨i + 1, Nat.succ_lt_succ hi⟩) = true) → (f (p ⟨0, Nat.zero_lt_succ len⟩)).val < L → L + K ≤ (f (p ⟨len, Nat.lt_succ_self len⟩)).val → ∃ t : Fin (len + 1), L ≤ (f (p t)).val ∧ (f (p t)).val < L + K  := by
  intro n K L len adj f p hK hp h0 hlen
  by_contra hne
  push_neg at hne
  have key : ∀ m (hm : m ≤ len), (f (p ⟨m, Nat.lt_succ_of_le hm⟩)).val < L := by
    intro m
    induction m with
    | zero => intro _; exact h0
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := (hK _ _ (hp m (by omega))).2
      have h3 := hne ⟨m + 1, Nat.lt_succ_of_le hm⟩
      by_contra h4
      push_neg at h4
      have := h3 h4
      omega
  have := key len le_rfl
  omega

theorem OG.S8cfbdc3fc544678162c1192c767f692d : ∀ (n K r t : ℕ) (adj : Fin n → Fin n → Bool) (f : Equiv.Perm (Fin n)) (a : Fin (t + 1) → ℕ) (V : Fin r → Finset (Fin n)), (∀ u v, adj u v = true → (f u).val ≤ (f v).val + K ∧ (f v).val ≤ (f u).val + K) → (∀ (s : ℕ) (hs : s < t), a ⟨s, Nat.lt_succ_of_lt hs⟩ + K ≤ a ⟨s + 1, Nat.succ_lt_succ hs⟩) → (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) → (∀ j : Fin r, ∃ (len : ℕ) (p : Fin (len + 1) → Fin n), (∀ q, p q ∈ V j) ∧ (∀ (i : ℕ) (hi : i < len), adj (p ⟨i, Nat.lt_succ_of_lt hi⟩) (p ⟨i + 1, Nat.succ_lt_succ hi⟩) = true) ∧ (f (p ⟨0, Nat.zero_lt_succ len⟩)).val < a ⟨0, Nat.zero_lt_succ t⟩ ∧ a ⟨t, Nat.lt_succ_self t⟩ + K ≤ (f (p ⟨len, Nat.lt_succ_self len⟩)).val) → r * (t + 1) ≤ (Finset.univ.filter (fun v : Fin n => ∃ s : Fin (t + 1), a s ≤ (f v).val ∧ (f v).val < a s + K)).card := by
  intro n K r t adj f a V hK ha hV hw
  classical
  choose len p hpV hpadj hstart hend using hw
  let A : ℕ → ℕ := fun s => if h : s ≤ t then a ⟨s, Nat.lt_succ_of_le h⟩ else 0
  have hA : ∀ s : Fin (t + 1), A s.val = a s := by
    intro s; simp only [A, dif_pos (Nat.lt_succ_iff.mp s.isLt)]
  have step : ∀ s, s < t → A s + K ≤ A (s + 1) := by
    intro s hs
    simp only [A, dif_pos (show s ≤ t by omega), dif_pos (show s + 1 ≤ t by omega)]
    exact ha s hs
  have mono : ∀ s s', s ≤ s' → s' ≤ t → A s ≤ A s' := by
    intro s s' h1 h2
    induction s' with
    | zero => have : s = 0 := by omega
              subst this; exact le_rfl
    | succ s' ih =>
      rcases Nat.lt_or_ge s (s' + 1) with h | h
      · have := ih (by omega) (by omega); have := step s' (by omega); omega
      · have : s = s' + 1 := by omega
        subst this; exact le_rfl
  have sep : ∀ s s', s < s' → s' ≤ t → A s + K ≤ A s' := by
    intro s s' h1 h2
    have := step s (by omega); have := mono (s + 1) s' (by omega) h2; omega
  have mono' : ∀ s s' : Fin (t + 1), s.val ≤ s'.val → a s ≤ a s' := by
    intro s s' h; rw [← hA s, ← hA s']; exact mono _ _ h (Nat.lt_succ_iff.mp s'.isLt)
  have hit : ∀ (j : Fin r) (s : Fin (t + 1)), ∃ q : Fin (len j + 1), a s ≤ (f (p j q)).val ∧ (f (p j q)).val < a s + K := by
    intro j s
    apply OGW_hit n K (a s) (len j) adj f (p j) hK (hpadj j)
    · exact lt_of_lt_of_le (hstart j) (mono' ⟨0, Nat.zero_lt_succ t⟩ s (Nat.zero_le _))
    · exact (Nat.add_le_add_right (mono' s ⟨t, Nat.lt_succ_self t⟩ (Nat.lt_succ_iff.mp s.isLt)) K).trans (hend j)
  choose q hq1 hq2 using hit
  let F : Fin r × Fin (t + 1) → Fin n := fun js => p js.1 (q js.1 js.2)
  have hmaps : ∀ js ∈ (Finset.univ : Finset (Fin r × Fin (t + 1))),
      F js ∈ Finset.univ.filter (fun v : Fin n => ∃ s : Fin (t + 1), a s ≤ (f v).val ∧ (f v).val < a s + K) := by
    intro js _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨js.2, hq1 js.1 js.2, hq2 js.1 js.2⟩
  have hinj : Set.InjOn F (Finset.univ : Finset (Fin r × Fin (t + 1))) := by
    rintro ⟨j, s⟩ _ ⟨j', s'⟩ _ h
    simp only [F] at h
    have hj : j = j' := by
      by_contra hne
      have hd := hV j j' hne
      exact Finset.disjoint_left.mp hd (hpV j _) (h ▸ hpV j' _)
    subst hj
    have e1 := hq1 j s; have e2 := hq2 j s; have e3 := hq1 j s'; have e4 := hq2 j s'
    rw [h] at e1 e2
    rw [← hA s] at e1 e2; rw [← hA s'] at e3 e4
    have hs : s = s' := by
      rcases lt_trichotomy s.val s'.val with hl | hl | hl
      · have := sep _ _ hl (Nat.lt_succ_iff.mp s'.isLt); omega
      · exact Fin.ext hl
      · have := sep _ _ hl (Nat.lt_succ_iff.mp s.isLt); omega
    rw [hs]
  have := Finset.card_le_card_of_injOn F hmaps hinj
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using this
