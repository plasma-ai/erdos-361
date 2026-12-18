module

public import Erdos361.UpperBound.LevInterval
public import Erdos361.UpperBound.Outer.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! # Lev's interval on a dilated translate

A finite set `A` of naturals in one class modulo `d`, with least point `X`, is the dilated
translate `X + d A'` of a normalized set `A'` that contains `0`. Lev's Theorem 2 for `A'` puts
every point of the lattice `H X + d ℤ` inside Lev's interval into the `H`-fold sums of `A`. In
terms of the spread `T = d (|A| - 1)`, this covers every such point `v` with
`H (X + Y - T) ≤ 2 v ≤ H (X + Y + T)` once `H ≥ 2 (κ + 1)`. -/

@[expose] public section

namespace Erdos361

/-- Normalizing a set `A` with least point `X` and a point `Y` above all others, in the class of
`X` modulo `d`, by `m ↦ (m - X) / d` keeps its size. The image contains `0` and
`(Y - X) / d`, lies in `[0, (Y - X) / d]`, and maps back into `A` by `a ↦ X + d a`. -/
theorem normalize_facts {A : Finset ℕ} {X Y d : ℕ} (hX : X ∈ A) (hY : Y ∈ A)
    (hA : ∀ m ∈ A, X ≤ m ∧ m ≤ Y ∧ m ≡ X [MOD d]) :
    (A.image fun m => (m - X) / d).card = A.card ∧ 0 ∈ A.image (fun m => (m - X) / d) ∧
      (Y - X) / d ∈ A.image (fun m => (m - X) / d) ∧
      A.image (fun m => (m - X) / d) ⊆ Finset.Icc 0 ((Y - X) / d) ∧
      ∀ a ∈ A.image (fun m => (m - X) / d), X + d * a ∈ A := by
  have hdvd (m : ℕ) (hm : m ∈ A) : d ∣ m - X :=
    (Nat.modEq_iff_dvd' (hA m hm).1).mp (hA m hm).2.2.symm
  have hback (m : ℕ) (hm : m ∈ A) : X + d * ((m - X) / d) = m := by
    rw [Nat.mul_div_cancel' (hdvd m hm)]
    have := (hA m hm).1
    omega
  refine ⟨Finset.card_image_of_injOn ?_, Finset.mem_image.mpr ⟨X, hX, by simp⟩,
    Finset.mem_image_of_mem _ hY, ?_, ?_⟩
  · intro m hm m' hm' heq
    have h₁ := hback m hm
    have h₂ := hback m' hm'
    simp only at heq
    rw [heq] at h₁
    omega
  · intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by have := hA m hm; omega)⟩
  · intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    rw [hback m hm]
    exact hm

/-- Lev's interval on the dilated translate `X + d A` of a set inside `S`. Let `0, L ∈ A ⊆ [0, L]`
have gcd one and at least three points, and let `κ` and `γ = κ (2L - 2 - (κ + 1)(|A| - 2))` be
Lev's parameters. For `H ≥ 2κ`, every `v ≡ H X (mod d)` with `H X + d γ ≤ v` and
`v + d γ ≤ H X + d H L` lies in `S`. -/
theorem mem_of_lev {S : AddSubmonoid ℕ} {A : Finset ℕ} {X d L H κ v : ℕ} (hd : 0 < d)
    (hA : ∀ a ∈ A, X + d * a ∈ S) (hzero : 0 ∈ A) (htop : L ∈ A)
    (hbounded : A ⊆ Finset.Icc 0 L) (hgcd : A.gcd id = 1) (hcard : 3 ≤ A.card)
    (hκ : κ = (L - 1) / (A.card - 2)) (hH : 2 * κ ≤ H) (hv : v ≡ H * X [MOD d])
    (hlow : H * X + d * (κ * (2 * L - 2 - (κ + 1) * (A.card - 2))) ≤ v)
    (hhigh : v + d * (κ * (2 * L - 2 - (κ + 1) * (A.card - 2))) ≤ H * X + d * (H * L)) :
    v ∈ S := by
  set γ := κ * (2 * L - 2 - (κ + 1) * (A.card - 2))
  have hHX : H * X ≤ v := le_trans (Nat.le_add_right _ _) hlow
  obtain ⟨t, ht⟩ : d ∣ v - H * X := (Nat.modEq_iff_dvd' hHX).mp hv.symm
  have htv : H * X + d * t = v := by omega
  have hγt : γ ≤ t := Nat.le_of_mul_le_mul_left (by omega : d * γ ≤ d * t) hd
  have htop' : t + γ ≤ H * L := by
    have : d * (t + γ) ≤ d * (H * L) := by
      rw [Nat.mul_add]
      omega
    exact Nat.le_of_mul_le_mul_left this hd
  rw [← htv]
  exact mem_of_hasRepeatedSum hA (lev_thm2 hzero htop hbounded hgcd hcard hκ hH hγt htop')

/-- Lev's interval in terms of the spread of `A`. Let `A ⊆ S` have least point `X`, greatest
point `Y` and at least three points, all in the class of `X` modulo `d`, with normalized gcd one.
Put `T = d (|A| - 1)` and `κ = ((Y - X) / d - 1) / (|A| - 2)`. If `H ≥ 2 (κ + 1)`,
`v ≡ H X (mod d)` and `H (X + Y - T) ≤ 2 v ≤ H (X + Y + T)`, then `v ∈ S`. -/
theorem mem_of_window {S : AddSubmonoid ℕ} {A : Finset ℕ} {X Y d H v : ℕ} (hd : 0 < d)
    (hAS : ∀ a ∈ A, a ∈ S) (hX : X ∈ A) (hY : Y ∈ A)
    (hA : ∀ a ∈ A, X ≤ a ∧ a ≤ Y ∧ a ≡ X [MOD d])
    (hgcd : (A.image fun a => (a - X) / d).gcd id = 1) (hcard : 3 ≤ A.card)
    (hH : 2 * (((Y - X) / d - 1) / (A.card - 2) + 1) ≤ H) (hv : v ≡ H * X [MOD d])
    (hlow : H * (X + Y - d * (A.card - 1)) ≤ 2 * v)
    (hhigh : 2 * v ≤ H * (X + Y + d * (A.card - 1))) : v ∈ S := by
  obtain ⟨hcardA', h0, hLA, hsub, hback⟩ := normalize_facts hX hY hA
  set A' := A.image fun a => (a - X) / d
  obtain ⟨L, hL⟩ : ∃ L, L = (Y - X) / d := ⟨_, rfl⟩
  rw [← hL] at hLA hsub hH
  obtain ⟨c, hc⟩ : ∃ c, c = A.card := ⟨_, rfl⟩
  rw [← hc] at hcardA' hcard hH hlow hhigh
  have hXY : X ≤ Y := (hA Y hY).1
  have hdL : d * L = Y - X := by
    rw [hL]
    exact Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hXY).mp (hA Y hY).2.2.symm)
  have hcL : c ≤ L + 1 := by
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc, hcardA'] at this
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (L - 1) / (c - 2) := ⟨_, rfl⟩
  rw [← hκ] at hH
  -- `κ (c - 2) ≤ L - 1 < (κ + 1)(c - 2)`, so `γ ≤ (κ + 1)(L + 1 - c)`.
  have hκ1 : κ * (c - 2) ≤ L - 1 := hκ ▸ Nat.div_mul_le_self (L - 1) (c - 2)
  have hκ2 : L - 1 < κ * (c - 2) + (c - 2) := hκ ▸ Nat.lt_div_mul_add (by omega)
  have hγ : κ * (2 * L - 2 - (κ + 1) * (c - 2)) ≤ (κ + 1) * (L + 1 - c) := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hκ1 hκ2
    have e₁ : 2 * (L' + 1) - 2 = 2 * L' := by omega
    have e₂ : L' + 1 + 1 - (c' + 2) = L' - c' := by omega
    rw [e₁, e₂, Nat.add_sub_cancel]
    have hc'L : c' ≤ L' := by omega
    have hle : (κ + 1) * c' ≤ 2 * L' := by
      have : (κ + 1) * c' = κ * c' + c' := by ring
      omega
    rcases Nat.eq_zero_or_pos κ with h0 | hpos
    · subst h0
      simp
    · zify [hle, hc'L]
      have h₁ : (0 : ℤ) ≤ κ - 1 := by
        have : (1 : ℤ) ≤ κ := by exact_mod_cast hpos
        linarith
      have h₂ : (0 : ℤ) ≤ (κ + 1) * c' - L' := by
        have : (L' : ℤ) < κ * c' + c' := by exact_mod_cast hκ2
        linarith
      nlinarith [mul_nonneg h₁ h₂]
  set γ := κ * (2 * L - 2 - (κ + 1) * (c - 2))
  -- With `w = Y - X - T`, Lev's margin satisfies `2 d γ ≤ H w`.
  have hT : d * (c - 1) ≤ Y - X := by
    rw [← hdL]
    exact Nat.mul_le_mul_left d (by omega)
  obtain ⟨w, hw⟩ : ∃ w, w = Y - X - d * (c - 1) := ⟨_, rfl⟩
  have hdw : d * (L + 1 - c) = w := by
    rw [hw, ← hdL, ← Nat.mul_sub]
    congr 1
    omega
  have h2γ : 2 * (d * γ) ≤ H * w := by
    have h₁ : d * γ ≤ (κ + 1) * w := by
      rw [← hdw]
      calc d * γ ≤ d * ((κ + 1) * (L + 1 - c)) := Nat.mul_le_mul_left d hγ
        _ = (κ + 1) * (d * (L + 1 - c)) := by ring
    have h₂ : 2 * (κ + 1) * w ≤ H * w := Nat.mul_le_mul_right w hH
    calc 2 * (d * γ) ≤ 2 * ((κ + 1) * w) := Nat.mul_le_mul_left 2 h₁
      _ = 2 * (κ + 1) * w := by ring
      _ ≤ H * w := h₂
  have hlow' : H * X + d * γ ≤ v := by
    have e : X + Y - d * (c - 1) = 2 * X + w := by omega
    have e' : H * (2 * X + w) = 2 * (H * X) + H * w := by ring
    rw [e, e'] at hlow
    omega
  have hhigh' : v + d * γ ≤ H * X + d * (H * L) := by
    have e : X + Y + d * (c - 1) + w = 2 * Y := by omega
    have e' : H * (X + Y + d * (c - 1)) + H * w = 2 * (H * Y) := by
      rw [← Nat.mul_add, e]
      ring
    have e'' : H * Y = H * X + d * (H * L) := by
      have hY' : Y = X + d * L := by omega
      rw [hY']
      ring
    omega
  refine mem_of_lev (κ := κ) hd (fun a ha => hAS _ (hback a ha)) h0 hLA hsub hgcd (by omega)
    (by rw [hcardA']; exact hκ) (by omega) hv (by rw [hcardA']; exact hlow')
    (by rw [hcardA']; exact hhigh')

end Erdos361
