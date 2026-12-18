module

public import Erdos361.UpperBound.General.RepeatedSlots
import Erdos361.UpperBound.General.ConsecutiveTriple
import Erdos361.UpperBound.General.OrderNine
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row24.Triple
public import Erdos361.UpperBound.Rows.Row24.UpperPackingSupport
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The deficit arms of the upper packing words -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The finite deficit at order `e` after dropping the nonnegative excess-budget offset. -/
noncomputable def upperPackingDeficitAt (s a p : ℝ) (e : ℕ) : ℝ :=
  ((repeatRank e : ℝ) * (s - 4 * a) - e * p) / (e * ((repeatRank e : ℝ) - 1))

/-- The deficit is zero, an upper bound for large orders, or one of the finite arms. -/
def UpperPackingDeficit (s a p d : ℝ) : Prop :=
  d = 0 ∨ d = repeatLargeDeficit (s - 4 * a) p ∨
    ∃ e ∈ repeatOrders 420, d = upperPackingDeficitAt s a p e

/-- Every deficit arm is at most one ninth of the donor window width. -/
theorem UpperPackingDeficit.le_ninth {s a u d : ℝ} (h : UpperPackingDeficit s a u d)
    (hW : 0 ≤ s - 4 * a) (hu : (s - 4 * a) / 8 ≤ u) : d ≤ (s - 4 * a) / 9 := by
  rcases h with rfl | rfl | ⟨e, he, rfl⟩
  · linarith
  · unfold repeatLargeDeficit
    linarith
  · obtain ⟨h₀, h₁⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
    have hk : 2 ≤ repeatRank e := by
      unfold repeatRank
      split <;> omega
    have he' : (9 : ℝ) ≤ e := by exact_mod_cast h₀
    have he₀ : (0 : ℝ) < e := by linarith
    have hk' : (2 : ℝ) ≤ repeatRank e := by exact_mod_cast hk
    have hk₀ : (0 : ℝ) < (repeatRank e : ℝ) - 1 := by linarith
    have hu₀ : 0 ≤ u := by linarith
    have heW : s - 4 * a ≤ e * u := by
      linarith [mul_le_mul_of_nonneg_right he' hu₀]
    apply le_trans _ (div_le_div_of_nonneg_left hW (by norm_num) he')
    unfold upperPackingDeficitAt
    rw [div_le_iff₀ (mul_pos he₀ hk₀)]
    have hcancel : (s - 4 * a) / (e : ℝ) * (e * ((repeatRank e : ℝ) - 1)) =
        (s - 4 * a) * ((repeatRank e : ℝ) - 1) := by
      rw [← mul_assoc, div_mul_cancel₀ _ he₀.ne']
    rw [hcancel]
    nlinarith

/-- Orders nine and eleven, together with zero, dominate every deficit arm. -/
theorem UpperPackingDeficit.le_frontier {s a u d : ℝ} (h : UpperPackingDeficit s a u d)
    (hW : 0 ≤ s - 4 * a) :
    d ≤ 0 ∨ d ≤ upperPackingDeficitAt s a u 9 ∨ d ≤ upperPackingDeficitAt s a u 11 := by
  let W := s - 4 * a
  have h₁₁ : upperPackingDeficitAt s a u 11 = ((4 / 11) * W - u) / 3 := by
    norm_num [upperPackingDeficitAt, repeatRank, W]
    ring
  rcases h with rfl | rfl | ⟨e, he, rfl⟩
  · exact Or.inl le_rfl
  · rcases le_total ((4 / 11) * W) u with h | h
    · left
      unfold repeatLargeDeficit
      change 0 ≤ W at hW
      change ((33 / 32) * W - 3 * u) / 30 ≤ 0
      linarith
    · right
      right
      rw [h₁₁]
      change 0 ≤ W at hW
      change ((33 / 32) * W - 3 * u) / 30 ≤ ((4 / 11) * W - u) / 3
      linarith
  · by_cases h₉ : e = 9
    · subst e
      exact Or.inr (Or.inl le_rfl)
    obtain ⟨heIcc, hndvd⟩ := Finset.mem_filter.mp he
    have h₉e := (Finset.mem_Icc.mp heIcc).1
    have he₁₁ : 11 ≤ e := by
      by_contra! he₀
      have h₁₀ : e = 10 := by omega
      exact hndvd (by rw [h₁₀]; decide)
    let q := repeatRank e
    have hq : 4 ≤ q := by
      unfold q repeatRank
      simp only [h₉, ite_false]
      omega
    have hqe : 3 * q ≤ e + 1 := by
      unfold q repeatRank
      simp only [h₉, ite_false]
      omega
    have he' : (11 : ℝ) ≤ e := by exact_mod_cast he₁₁
    have he₀ : (0 : ℝ) < e := by linarith
    have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
    have hqe' : (3 : ℝ) * q ≤ e + 1 := by exact_mod_cast hqe
    have hrank : (q : ℝ) / e ≤ 4 / 11 := by
      apply (div_le_iff₀ he₀).mpr
      linarith
    have hshape : upperPackingDeficitAt s a u e = ((q : ℝ) / e * W - u) / ((q : ℝ) - 1) := by
      change ((q : ℝ) * W - e * u) / (e * ((q : ℝ) - 1)) =
        ((q : ℝ) / e * W - u) / ((q : ℝ) - 1)
      have hd : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp [he₀.ne', hd]
    have hnum := sub_le_sub_right (mul_le_mul_of_nonneg_right hrank hW) u
    have hden : 0 < (q : ℝ) - 1 := by linarith
    have hmain := div_le_div_of_nonneg_right hnum hden.le
    rw [hshape]
    rcases le_total ((4 / 11) * W) u with h | h
    · exact Or.inl (hmain.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hden.le))
    · right
      right
      rw [h₁₁]
      exact hmain.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr h) (by norm_num) (by linarith))

/-- A multiple of four not divisible by eight is `4` modulo eight. -/
private theorem eq_four_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) (h8 : (n : ZMod 8) ≠ 0) :
    (n : ZMod 8) = 4 := by
  obtain ⟨m, rfl⟩ := h4
  push_cast at h8 ⊢
  generalize (m : ZMod 8) = x at h8 ⊢
  revert x
  decide

/-- Either trimmed repeated triple has its excess bounded by a packing deficit arm. -/
theorem packing_trimmed_deficit (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) {s B ε : ℝ} {t : Fin 3 → ℝ}
    (hword : t = ![s - ε, s - a, s - a] ∨ t = ![s - ε / 2, s - ε / 2, s - 2 * a])
    (he₀ : 0 ≤ ε) (he₁ : ε < a) (h4a : 4 * a ≤ s) (_hs : s ≤ 1)
    (hbud : 3 * s - 2 * a - ε ≤ 1 + a) (_h2s : 2 * s < 1 + a)
    (hfloor : s - 4 * a < 9 * P (s - 3 * a))
    (hdiam : t 0 - a ≤ max (4 * t 0 - 1) (1 - 4 * a))
    (h8 : (t 0 - a) / 8 + 2 * (max (t 0 - 1 / 4) (1 / 4 - a) / 8) + s - t 0 ≤ B)
    (hexcess : B < P s) :
    ∃ d, UpperPackingDeficit s a (P (s - 3 * a)) d ∧
      (∑ i, windowMass P a (t i)) ≤ a + d ∧
      (d = 0 ∨ ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k) := by
  classical
  by_contra hnone
  have hbad (d : ℝ) (hd : UpperPackingDeficit s a (P (s - 3 * a)) d)
      (hsupport : d = 0 ∨ ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k) :
      a + d < ∑ i, windowMass P a (t i) :=
    lt_of_not_ge (fun h => hnone ⟨d, hd, h, hsupport⟩)
  have hgt : a < ∑ i, windowMass P a (t i) := by simpa using hbad 0 (Or.inl rfl) (Or.inl rfl)
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  set p := P (s - 3 * a) with hpdef
  have ht0 : t 0 ≤ s := by rcases hword with rfl | rfl <;> simp <;> linarith
  have ht0lo : a ≤ t 0 := by rcases hword with rfl | rfl <;> simp <;> linarith
  have ht21 : t 2 ≤ t 1 := by
    rcases hword with rfl | rfl
    · simp
    · simp
      linarith
  have ht10 : t 1 ≤ t 0 := by
    rcases hword with rfl | rfl
    · simp
      linarith
    · simp
  have ht2 : s - 2 * a ≤ t 2 := by
    rcases hword with rfl | rfl
    · simp
      linarith
    · simp
  have hsumt : ∑ i, t i = 3 * s - 2 * a - ε := by
    rw [Fin.sum_univ_three]
    rcases hword with rfl | rfl <;> simp <;> ring
  obtain ⟨T, hTle, hTlim, hTbud, hTnest, hR⟩ := inwardTrim U S P y a (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp <;> linarith) (by rw [hsumt]; linarith)
  set δ := ∑ i, windowMass P a (t i) - a with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : ∑ i, windowMass P a (t i) = a + δ := by simp only [δ]; ring
  obtain ⟨e, b, A, θ, he, -, hθ, hev, ⟨hb0, he8⟩, ⟨h0, hcardA, hsumA, hnest⟩, ⟨hholes, -⟩, -,
    hpure⟩ := saturatedTriple U S P a y a δ t T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [hsumt] at hpure
  rw [sumFinset_three] at hsumA
  have hbn : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hev.mono fun n hn => hn.2.1
  have heD : ¬ e ∣ 420 := fun h => by
    obtain ⟨n, hn, hDn⟩ := (hbn.and h420).exists
    exact hb0 (hn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (h.trans hDn)))
  have h21 : A 2 ⊆ A 1 := hnest 2 1 ht21
  have h10 : A 1 ⊆ A 0 := hnest 1 0 ht10
  have hA : A 1 = A 2 ∨ A 1 = A 0 := by
    rcases hword with rfl | rfl
    · exact Or.inl (Finset.Subset.antisymm (hnest 1 2 (by simp)) h21)
    · exact Or.inr (Finset.Subset.antisymm h10 (hnest 0 1 (by simp)))
  have hc21 := Finset.card_le_card h21
  have hc10 := Finset.card_le_card h10
  rw [Fin.sum_univ_three] at hcardA
  have hb : b ∉ A 0 + A 1 + A 2 := fun h => (hsumA b).mp h rfl
  rcases Nat.lt_or_ge e 9 with he9 | he9
  · -- Order eight: all supports are one set of rank three, with odd nonzero labels.
    obtain rfl : e = 8 := by omega
    have hb4 : b = 4 := by
      obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
      rw [← hn]
      exact eq_four_of_four_dvd ((by norm_num : 4 ∣ 420).trans h420n) (hn ▸ hb0)
    -- All three supports are one set of rank three.
    have hall : A 0 = A 1 ∧ A 1 = A 2 ∧ (A 0).card = 3 := by
      rcases hA with hA | hA
      · -- `U₁`: the two-slot bound gives `|Γ₀| ≤ 4`.
        have hc := two_mul_card_lt_of_holes hP ha he (T := T 0) (s := t 0) (by linarith)
          (by linarith) hδ (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 0⟩)
          (hR 0) hholes (Eventually.of_forall fun n => by
            rw [Fin.sum_univ_three]
            have h₁ : (0 : ℝ) ≤ ∑ α ∈ A 1, (windowHoles (S n) (y n) 8 (T 1 n) α : ℝ) := by
              positivity
            have h₂ : (0 : ℝ) ≤ ∑ α ∈ A 2, (windowHoles (S n) (y n) 8 (T 2 n) α : ℝ) := by
              positivity
            linarith)
        rw [hA] at hcardA hc10
        have h3 : (A 0).card = 3 := by omega
        refine ⟨(Finset.eq_of_subset_of_card_le h10 (by rw [hA]; omega)).symm, hA, h3⟩
      · -- `U₂`: the half-word bound gives `|Γ₀| ≤ 3`.
        have hb00 : b ∉ A 0 + A 0 := fun h => hb (Finset.mem_add.mpr ⟨b, by rwa [hA], 0, h0 2,
          add_zero b⟩)
        obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
        have hhalf := (halfWordZMod 8 n (A 0) (hn ▸ hb00)).2 (by decide)
          ((even_iff_two_dvd).mpr ((by norm_num : 2 ∣ 420).trans h420n))
        rw [hA] at hcardA hc21
        have h3 : (A 0).card = 3 := by omega
        exact ⟨hA.symm, (Finset.eq_of_subset_of_card_le h21 (by rw [hA]; omega)).symm, h3⟩
    obtain ⟨h01, h12, h3⟩ := hall
    -- Every nonzero label reaches the target in four copies.
    have hfour : ∀ γ ∈ A 0, γ ≠ 0 → ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 * γ := by
      intro γ hγ hγ0
      have hmem (β : ZMod 8) (hβ : β ∈ A 0) : γ + β ≠ 4 := fun h => hb (by
        rw [hb4, ← h, ← h12, ← h01]
        exact Finset.mem_add.mpr ⟨γ + β, Finset.add_mem_add hγ hβ, 0, h01 ▸ h12 ▸ h0 2,
          add_zero _⟩)
      have h4 := four_mul_eq_four γ hγ0 (by simpa using hmem 0 (h0 0)) (hmem γ hγ)
      exact hbn.mono fun n hn => by
        calc
          (n : ZMod 8) = 4 := hn.trans hb4
          _ = γ + γ + (γ + γ) := h4.symm
          _ = 4 * γ := by ring
    have hlabel : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T 0 n → (z : ZMod 8) ∈ A 0 := by
      filter_upwards [hev] with n hn z hz _ hzT
      have : ZMod.cast (z : ZMod (y n)) ∈ A 0 := by
        rw [← hn.2.2.1 0]
        exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
      rwa [ZMod.cast_natCast hn.1] at this
    have hle := profile_le_of_orderEight_labels hP ht0lo (T := T 0)
      (hTlim 0) (h0 0) hlabel hfour hdiam
    rw [h3] at hle
    norm_num at hle
    linarith [profile_sub_le hP.toIsProfile ht0]
  -- Orders at least nine: the short donor packs into the short support.
  set k := (A 2).card
  have h3k : 3 * k ≤ e + 1 := by omega
  have hsupport : ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k := by
    refine ⟨e, k, he9, h3k, T 2, A 2, t 2, by linarith, rfl, hTlim 2, ?_⟩
    filter_upwards [hev] with n hn
    refine ⟨hn.1, fun z hz hzT => ?_⟩
    rw [← hn.2.2.1 2]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hz hzT, ZMod.cast_natCast hn.1 z⟩
  have hlarge := hbad _ (Or.inr (Or.inl rfl)) (Or.inr hsupport)
  have hfin (f : ℕ) (hf : f ∈ repeatOrders 420) :=
    hbad _ (Or.inr (Or.inr ⟨f, hf, rfl⟩)) (Or.inr hsupport)
  set c := 1 - 3 * s + 3 * a + ε
  set W := s - 4 * a
  have hW0 : 0 ≤ W := by simp only [W]; linarith
  have hp0 : 0 < p := by linarith
  have hWe : W < e * p := by
    have : (9 : ℝ) ≤ e := by exact_mod_cast he9
    nlinarith
  have hpack := mul_profile_le_of_support hP he (h0 2) (T := T 2) (t := s - 3 * a)
    (hTlim 2) (by linarith) (by linarith) (by linarith) hθ
    (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 2⟩) hpure
  rw [show s - 3 * a - a = W by ring, max_eq_right hW0,
    show s - 3 * a - (1 - (3 * s - 2 * a - ε) + 2 * a + e * δ) = W - c - e * δ by ring] at hpack
  rcases Nat.lt_or_ge e 32 with he32 | he32
  · -- A finite order: the rank is at most `repeatRank e`.
    have hkK : k ≤ repeatRank e := by
      rcases Nat.lt_or_ge e 10 with he10 | he10
      · obtain rfl : e = 9 := by omega
        rw [show repeatRank 9 = 2 from rfl]
        by_contra! hk
        have hk3 : k = 3 := by omega
        rcases hA with hA | hA
        · have hb39 : b = 3 ∨ b = 6 := by
            obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
            rw [← hn]
            exact eq_three_or_six_of_three_dvd ((by norm_num : 3 ∣ 420).trans h420n) (hn ▸ hb0)
          refine hb ?_
          rw [hA]
          exact orderNineTripleMem_of_subset (h0 2) hk3 (h21.trans h10) hb39
        · rw [hA] at hcardA
          omega
      · simp only [repeatRank, show e ≠ 9 by omega, ↓reduceIte]
        omega
    have hkK' : (k : ℝ) ≤ (repeatRank e : ℝ) := by exact_mod_cast hkK
    obtain ⟨hK1, hmain⟩ := deficit_le_of_packing hWe hkK' hpack
    have hδle : δ ≤ upperPackingDeficitAt s a p e := by
      unfold upperPackingDeficitAt
      rw [le_div_iff₀ (mul_pos he' hK1)]
      have hc : 0 ≤ c := by simp only [c]; linarith
      have hprod := mul_nonneg hK1.le hc
      change δ * ((e : ℝ) * ((repeatRank e : ℝ) - 1)) ≤ (repeatRank e : ℝ) * (s - 4 * a) - e * p
      rw [← show W = s - 4 * a from rfl]
      nlinarith only [hmain, hprod]
    have := hfin e (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he9, by omega⟩, heD⟩)
    linarith
  · -- A large order: substitute `k ≤ (e + 1)/3` and drop the offset.
    have hkK : (k : ℝ) ≤ ((e : ℝ) + 1) / 3 := by
      have : ((3 * k : ℕ) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast h3k
      push_cast at this
      linarith
    obtain ⟨hK1, hmain⟩ := deficit_le_of_packing hWe hkK hpack
    have he32' : (32 : ℝ) ≤ e := by exact_mod_cast he32
    have heδ : 0 < (e : ℝ) * δ := mul_pos he' hδ
    have hc0 : 0 ≤ c := by simp only [c]; linarith
    have h₁ : 30 * ((e : ℝ) * δ) ≤ ((e : ℝ) + 1) * W - 3 * e * p := by nlinarith
    have h₂ : (e : ℝ) * (30 * δ) ≤ e * ((33 / 32) * W - 3 * p) := by nlinarith
    have h₃ : 30 * δ ≤ (33 / 32) * W - 3 * p := le_of_mul_le_mul_left h₂ he'
    have : δ ≤ repeatLargeDeficit W p := by
      unfold repeatLargeDeficit
      rw [le_div_iff₀ (by norm_num)]
      linarith
    linarith


end Erdos361.Row24
