module

public import Erdos361.UpperBound.General.LeastWindows
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.Rows.Row6.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Row 6 on `[227/1932, 17/140]` by three windows at the fixed edge

At `b = s = 37/84`, write `z₀, z₁, z₂` for the least windows below `s`, `U₁ = z₀ + 2 z₁`,
`U₂ = 2 z₀ + z₂`, `w = s - 3 a`, `χ = 4 s - 1 - 6 a` and `g = (5 s - 1 - 10 a)₊`, so
`L̄ = a + g/16`.

* Branch I, `U₁ > a`: the saturated triple has order `e ≥ 8` not dividing `4620`. The excess
  gives `z₀ > 3 a/8` and `z₁ > a/4`, which exclude orders eight and nine by ranks. For
  `e ≥ 13`, `4 P(s) = 2 U₁ + U₂ + 3 z₂` with the purity packing of `z₂` (the bound `B4(13)`).
* Branch IIa, `U₁ ≤ a < U₂`: the saturated outer triple `(t₀, t₀, t₂)` packs `z₂` into a
  support of rank at most `(e + 1)/3`; order eight is the worst case.
* Branch IIb, `U₁, U₂ ≤ a`: for `a ≤ 5/42`, `5 P(s) = U₁ + 2 U₂ + 3 (z₁ + z₂) ≤ 9 a/2`; above
  it the five-slot word `(t₁ - g, t₂, t₂, t₂, t₂)`, trimmed to the budget `1 + a`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The saturated outer triple.** In the three-window range with the triple budget, suppose
`U₂ = 2 z₀ + z₂ = a + δ` with `δ > 0`. The saturated triple `(t₀, t₀, t₂)` gives an order
`e ≥ 8` and a rank `k` with `3 k ≤ e + 1` such that `e δ ≤ a` and the last window packs above
the purity height `H₄ + e δ`: `e z₂ ≤ s - 3 a + (k - 1)(4 s - 1 - 6 a - e δ)₊`. -/
theorem outerTriple_saturated (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) {s : ℝ} (hs4 : s ≤ 4 * a) (h3a : 3 * a ≤ s) (hbudget : 3 * s - 2 * a ≤ 1 + a)
    (hsat : a < 2 * leastWindow P s a 0 + leastWindow P s a 2) :
    ∃ e k : ℕ, 8 ≤ e ∧ 3 * k ≤ e + 1 ∧
      e * (2 * leastWindow P s a 0 + leastWindow P s a 2 - a) ≤ a ∧
      e * leastWindow P s a 2 ≤ s - 3 * a + ((k : ℝ) - 1) *
        max 0 (4 * s - 1 - 6 * a - e * (2 * leastWindow P s a 0 + leastWindow P s a 2 - a)) := by
  classical
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  set t : Fin 3 → ℝ := ![s, s, s - 2 * a] with htdef
  have hsumt : ∑ i, t i = 3 * s - 2 * a := by
    simp only [htdef, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  obtain ⟨T, hTle, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp [htdef] <;> linarith) (by rw [hsumt]; linarith)
  obtain ⟨-, hz₂, -⟩ := threeLeastWindows hP ha.le hs4
  set δ := 2 * leastWindow P s a 0 + leastWindow P s a 2 - a with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : ∑ i, windowMass P a (t i) = a + δ := by
    simp only [htdef, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, δ, leastWindow, leastWindowTop,
      Nat.cast_zero, Nat.cast_ofNat, zero_mul, sub_zero]
    ring
  obtain ⟨e, _b, A, θ, he, heδ, hθ, hev, ⟨-, he8⟩, ⟨h0, hcardA, -, hnest⟩, -, -, hpure⟩ :=
    saturatedTriple U S P a y a δ t T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  have : NeZero e := ⟨he.ne'⟩
  rw [hsumt] at hpure
  have h01 : A 0 = A 1 := Finset.Subset.antisymm (hnest 0 1 (by simp [htdef]))
    (hnest 1 0 (by simp [htdef]))
  have h20 : A 2 ⊆ A 0 := hnest 2 0 (by simp [htdef]; linarith)
  rw [Fin.sum_univ_three, ← h01] at hcardA
  have hk := Finset.card_le_card h20
  -- The last window packs into the support of its own slot.
  have hpack := mul_profile_le_of_labels hP he (h0 2) (t := s - 2 * a) (hTlim 2) hθ (by
      filter_upwards [hev] with n hn z hz _ hzT
      have : ZMod.cast (z : ZMod (y n)) ∈ A 2 := by
        rw [← hn.2.2.1 2]
        exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
      rwa [ZMod.cast_natCast hn.1] at this) (by
      filter_upwards [hpure] with n hn z hz _ hzT hz0
      refine hn z hz ?_ hz0
      have h₁ : (T 2 n : ℝ) ≤ (s - 2 * a) * n := by simpa [htdef] using hTle 2 n
      have h₂ : (z : ℝ) ≤ T 2 n := by exact_mod_cast hzT
      have h₃ : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (z : ℝ) ≤ n := by nlinarith
      exact_mod_cast this)
  rw [max_eq_right (show 0 ≤ s - 2 * a - a by linarith),
    show s - 2 * a - (1 - (3 * s - 2 * a) + 2 * a + e * δ) = 4 * s - 1 - 6 * a - e * δ by ring,
    show s - 2 * a - a = s - 3 * a by ring] at hpack
  refine ⟨e, (A 2).card, he8, by omega, (le_div_iff₀ hδ).mp heδ, ?_⟩
  rw [hz₂]
  simpa [leastWindowTop] using hpack

/-- **The trimmed five-slot word.** In the three-window range with `U₁ ≤ a` and `U₂ ≤ a`,
trim the slot `t₁` by `g ∈ [0, a]` so that the word `(t₁ - g, t₂, t₂, t₂, t₂)` is within the
budget `1 + a`. If `15 a + 3 g ≤ 17 B`, `3 a + 3 (s - 3 a)/4 ≤ 4 B` and
`4 a s + 3 (s - 3 a) g ≤ B (13 a + s)`, then `P(s) ≤ B`. -/
theorem profile_le_of_trimmedFiveSlot (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) {s B g : ℝ} (hs4 : s ≤ 4 * a) (h3a : 3 * a < s)
    (hg : 0 ≤ g) (hga : g ≤ a) (hbudget : 5 * s - 9 * a - g ≤ 1 + a)
    (hU₁ : leastWindow P s a 0 + 2 * leastWindow P s a 1 ≤ a)
    (hU₂ : 2 * leastWindow P s a 0 + leastWindow P s a 2 ≤ a)
    (hB₁ : 15 * a + 3 * g ≤ 17 * B) (hB₂ : 3 * a + 3 * (s - 3 * a) / 4 ≤ 4 * B)
    (hB₃ : 4 * a * s + 3 * (s - 3 * a) * g ≤ B * (13 * a + s)) : P s ≤ B := by
  classical
  by_contra! hm
  have hl := hP.le_atTop
  obtain ⟨-, hz₂, hsum⟩ := threeLeastWindows hP ha.le hs4
  set z₀ := leastWindow P s a 0
  set z₁ := leastWindow P s a 1
  set z₂ := leastWindow P s a 2
  have hz₁' : windowMass P a (s - a) = z₁ := by
    simp only [z₁, leastWindow, leastWindowTop]
    norm_num
  have hz₂' : windowMass P a (s - 2 * a) = z₂ := by
    simp only [z₂, leastWindow, leastWindowTop]
    norm_num
  have hz₂s : z₂ = P (s - 2 * a) := by
    rw [hz₂, leastWindowTop]
    norm_num
  -- The trimmed slot keeps all but `g` of the middle window.
  have htrim : z₁ - g ≤ windowMass P a (s - a - g) := by
    have h₁ := profile_sub_le hP.toIsProfile (show s - a - g ≤ s - a by linarith)
    have h₂ := profile_monotone hP.toIsProfile (show s - a - g - a ≤ s - a - a by linarith)
    rw [← hz₁']
    simp only [windowMass]
    linarith
  rcases le_or_gt (windowMass P a (s - a - g) + 4 * z₂) a with hV | hV
  · have : 17 * P s = 7 * (z₀ + 2 * z₁) + 5 * (2 * z₀ + z₂) + 3 * (z₁ + 4 * z₂) := by
      rw [hsum]
      ring
    linarith
  have hy := leastPositive_actualPeriod hP ha
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  set t : Fin 5 → ℝ := ![s - a - g, s - 2 * a, s - 2 * a, s - 2 * a, s - 2 * a] with htdef
  have hsumt : ∑ i, t i = 5 * s - 9 * a - g := by
    simp only [Fin.sum_univ_five, t]
    norm_num
    ring
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 5 t
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp [t] <;> linarith) (by rw [hsumt]; linarith)
  have hsum5 : a < ∑ i, windowMass P a (t i) := by
    simp only [Fin.sum_univ_five, t]
    norm_num
    rw [hz₂']
    linarith
  obtain ⟨e, b, A, he8, hb0, hev, h0, -, -, hrank, hnest, hZA⟩ :=
    surplusWord hP h420 hy (by norm_num) hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum5
  have : NeZero e := ⟨(by omega : 0 < e).ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hA2 : A 2 = A 1 := Finset.Subset.antisymm (hnest 2 1 (by simp [t]))
    (hnest 1 2 (by simp [t]))
  have hA3 : A 3 = A 1 := Finset.Subset.antisymm (hnest 3 1 (by simp [t]))
    (hnest 1 3 (by simp [t]))
  have hA4 : A 4 = A 1 := Finset.Subset.antisymm (hnest 4 1 (by simp [t]))
    (hnest 1 4 (by simp [t]))
  have h10 : A 1 ⊆ A 0 := hnest 1 0 (by simp [t]; linarith)
  set r₁ := (A 0).card
  set r₂ := (A 1).card
  have hr₂ : r₂ ≤ r₁ := Finset.card_le_card h10
  have hsum5' : r₁ + 4 * r₂ ≤ e + 3 := by
    rw [Fin.sum_univ_five, hA2, hA3, hA4] at hrank
    omega
  -- The trimmed slot carries at most `r₁ a/e`; the short slots pack into `Γ₂` at `(s - 3 a)/e`.
  have hz₁e : e * windowMass P a (s - a - g) ≤ r₁ * a := by
    have := hZA 0
    simp only [t, Matrix.cons_val_zero] at this
    rw [le_div_iff₀ he'] at this
    linarith
  have hz₂e : e * z₂ ≤ r₂ * (s - 3 * a) := by
    have h := mul_profile_le_of_labels hP (by omega) (h0 1) (T := T 1) (t := s - 2 * a)
      (η := a) (θ := fun n => |(y n : ℝ) - a * n| + 1) (hTlim 1) (by
        have h₁ : Tendsto (fun n : ℕ => |(y n : ℝ) / n - a| + 1 / (n : ℝ)) U
            (𝓝 (|a - a| + 0)) :=
          ((hy.tendsto.sub tendsto_const_nhds).abs).add
            ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl)
        simp only [sub_self, abs_zero, add_zero] at h₁
        refine h₁.congr' ?_
        filter_upwards [hl (eventually_gt_atTop 0)] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [show (y n : ℝ) / n - a = ((y n : ℝ) - a * n) / n by field_simp, abs_div,
          abs_of_pos hn']
        field_simp) (by
        filter_upwards [hev] with n hn z hz _ hzT
        have : ZMod.cast (z : ZMod (y n)) ∈ A 1 := by
          rw [← hn.2.2 1]
          exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
        rwa [ZMod.cast_natCast hn.1] at this) (Eventually.of_forall fun n z hz hz0 _ _ => by
        have hyz : y n ≤ z := Nat.sInf_le ⟨hz0, hz⟩
        have h₁ : (y n : ℝ) ≤ z := by exact_mod_cast hyz
        have h₂ := neg_abs_le ((y n : ℝ) - a * n)
        linarith)
    rw [show s - 2 * a - a = s - 3 * a by ring, max_eq_right (by linarith), ← hz₂s] at h
    have : ((r₂ : ℝ) - 1) * (s - 3 * a) + (s - 3 * a) = r₂ * (s - 3 * a) := by ring
    linarith
  rcases Nat.lt_or_ge e 9 with he9 | he9
  · -- Order eight: `r₂ ≤ 2`.
    obtain rfl : e = 8 := by omega
    have hr₂2 : r₂ ≤ 2 := by omega
    have hr₂2' : (r₂ : ℝ) ≤ 2 := by exact_mod_cast hr₂2
    have : (r₂ : ℝ) * (s - 3 * a) ≤ 2 * (s - 3 * a) :=
      mul_le_mul_of_nonneg_right hr₂2' (by linarith)
    have : 4 * P s = 2 * (z₀ + 2 * z₁) + (2 * z₀ + z₂) + 3 * z₂ := by
      rw [hsum]
      ring
    push_cast at hz₂e
    linarith
  · -- Orders at least nine: the trimmed slot over `a` plus `4 z₂/(s - 3 a)` is at most `4/3`.
    have he9' : (9 : ℝ) ≤ e := by exact_mod_cast he9
    have hsum5'' : (r₁ : ℝ) + 4 * r₂ ≤ e + 3 := by exact_mod_cast hsum5'
    have hW : 0 < s - 3 * a := by linarith
    have hΨ : e * ((s - 3 * a) * windowMass P a (s - a - g) + 4 * a * z₂) ≤
        e * (4 / 3 * a * (s - 3 * a)) := by
      have h₁ := mul_le_mul_of_nonneg_left hz₁e hW.le
      have h₂ := mul_le_mul_of_nonneg_left hz₂e (by linarith : (0 : ℝ) ≤ 4 * a)
      have haW : 0 ≤ a * (s - 3 * a) := mul_nonneg ha.le hW.le
      have h₃ : ((r₁ : ℝ) + 4 * r₂) * (a * (s - 3 * a)) ≤ (e + 3) * (a * (s - 3 * a)) :=
        mul_le_mul_of_nonneg_right hsum5'' haW
      have h₄ := mul_nonneg (sub_nonneg.mpr he9') haW
      linarith
    have hΨ' := le_of_mul_le_mul_left hΨ he'
    have hid : (13 * a + s) * P s = (a + s) * (2 * z₀ + z₂) + (11 * a - s) * (z₀ + 2 * z₁) +
        3 * ((s - 3 * a) * z₁ + 4 * a * z₂) := by
      rw [hsum]
      ring
    have h₁ := mul_le_mul_of_nonneg_left hU₂ (by linarith : (0 : ℝ) ≤ a + s)
    have h₂ := mul_le_mul_of_nonneg_left hU₁ (by linarith : (0 : ℝ) ≤ 11 * a - s)
    have h₃ := mul_lt_mul_of_pos_left hm (by linarith : (0 : ℝ) < 13 * a + s)
    have h₄ := mul_le_mul_of_nonneg_left htrim hW.le
    linarith

/-- **Row 6 on `[227/1932, 17/140]`.** On multiples of `4620`, `P(37/84) ≤ 3/28`. -/
theorem profile_le_fixedEdge (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 227 / 1932 ≤ a) (ha' : a ≤ 17 / 140) :
    P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have ha0 : 0 < a := by linarith only [ha]
  have hcap := leastWindowPairCap hP hclass hexcess (by linarith only [ha])
  obtain ⟨hsum, -, hQ, hU₂⟩ := threeWindows hP h420 hcap ha0 (s := 37 / 84)
    (by linarith only [ha]) (by linarith only [ha']) (by linarith only [ha])
    (by linarith only [ha])
  -- The cap is `L̄ = a + g/16` with `g = (101/84 - 10 a)₊`, which vanishes from `101/840`.
  set g := max 0 (101 / 84 - 10 * a)
  have hL : threeWindowCap (37 / 84) a = a + g / 16 := by
    rw [threeWindowCap, show 5 * (37 / 84 : ℝ) - 1 - 10 * a = 101 / 84 - 10 * a by ring]
  rw [hL] at hU₂
  have hg0 : 0 ≤ g := le_max_left _ _
  have hg1 : 101 / 84 - 10 * a ≤ g := le_max_right _ _
  have hgc : (a ≤ 101 / 840 ∧ g = 101 / 84 - 10 * a) ∨ (101 / 840 ≤ a ∧ g = 0) := by
    rcases le_total a (101 / 840) with h | h
    · exact Or.inl ⟨h, max_eq_right (by linarith only [h])⟩
    · exact Or.inr ⟨h, max_eq_left (by linarith only [h])⟩
  rcases lt_or_ge a (leastWindow P (37 / 84) a 0 + 2 * leastWindow P (37 / 84) a 1) with
    hsat | hR
  · -- Branch I: ranks exclude orders eight and nine, and the purity packing closes the rest.
    obtain ⟨e, b, Γ₀, Γ₁, he8, heD, hb0, hbn, h0, hsub, hb, hrank, hz₀e, hz₁e, hδe, hz₂e⟩ :=
      threeWindows_saturated hP h420 hclass ha0 (by linarith only [ha])
        (by linarith only [ha']) (by linarith only [ha]) hsat
    set z₀ := leastWindow P (37 / 84) a 0
    set z₁ := leastWindow P (37 / 84) a 1
    set z₂ := leastWindow P (37 / 84) a 2
    have hz₀ : 3 / 8 * a < z₀ := by linarith
    have hz₁ : 1 / 4 * a < z₁ := by rcases hgc with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have he' : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hr₀ : 3 * e < 8 * Γ₀.card := by
      have h := lt_card_of_window ha0 he' hz₀ hz₀e
      have : ((3 * e : ℕ) : ℝ) < ((8 * Γ₀.card : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hr₁ : e < 4 * Γ₁.card := by
      have h := lt_card_of_window ha0 he' hz₁ hz₁e
      have : ((e : ℕ) : ℝ) < ((4 * Γ₁.card : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rcases Nat.lt_or_ge e 13 with he13 | he13
    · rcases small_orders he8 (by omega) (not_dvd_of_label hb0 hbn h420) with
        rfl | rfl | rfl | rfl
      · omega
      · exact threeWindows_not_orderNine h420 hb0 hbn h0 hsub hb (by omega)
      · exact heD (by norm_num)
      · omega
    · -- `4 P(s) = 2 U₁ + U₂ + 3 z₂`, and `e ≥ 13` with `3 |Γ₁| ≤ e + 1`.
      have he13' : (13 : ℝ) ≤ e := by exact_mod_cast he13
      have hk : 3 * (Γ₁.card : ℝ) ≤ e + 1 := by
        have : Γ₁.card ≤ Γ₀.card := Finset.card_le_card hsub
        have : 3 * Γ₁.card ≤ e + 1 := by omega
        exact_mod_cast this
      have h4 : e * (4 * P (37 / 84)) =
          2 * (e * (z₀ + 2 * z₁)) + e * (2 * z₀ + z₂) + 3 * (e * z₂) := by
        rw [hsum]
        ring
      have hm := mul_lt_mul_of_pos_left hexcess he'
      have hU₂e := mul_le_mul_of_nonneg_left hU₂ he'.le
      rcases le_or_gt (4 * (37 / 84) - 1 - 6 * a - e * (z₀ + 2 * z₁ - a)) 0 with hχ | hχ
      · rw [max_eq_left hχ, mul_zero, add_zero] at hz₂e
        have hX : 0 ≤ 4 * (3 / 28) - 3 * a - g / 16 := by
          rcases hgc with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have hX' : 2 * a + 3 * (37 / 84 - 3 * a) ≤ 13 * (4 * (3 / 28) - 3 * a - g / 16) := by
          rcases hgc with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have hXe := mul_le_mul_of_nonneg_right he13' hX
        linarith
      · rw [max_eq_right hχ.le] at hz₂e
        have hk1 := mul_le_mul_of_nonneg_right (show (Γ₁.card : ℝ) - 1 ≤ (e - 2) / 3 by linarith)
          hχ.le
        have hδ : 0 ≤ (e - 4) * (e * (z₀ + 2 * z₁ - a)) :=
          mul_nonneg (by linarith) (mul_nonneg he'.le (by linarith))
        have hX : 0 ≤ 4 * (3 / 28) - 3 * a - g / 16 - (4 * (37 / 84) - 1 - 6 * a) := by
          rcases hgc with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have hX' : 3 * (37 / 84 - 3 * a) - 2 * (4 * (37 / 84) - 1 - 6 * a) ≤
            13 * (4 * (3 / 28) - 3 * a - g / 16 - (4 * (37 / 84) - 1 - 6 * a)) := by
          rcases hgc with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have hXe := mul_le_mul_of_nonneg_right he13' hX
        linarith
  · rcases lt_or_ge a (2 * leastWindow P (37 / 84) a 0 + leastWindow P (37 / 84) a 2) with
      hLsat | hL'
    · -- Branch IIa: the saturated outer triple, worst at order eight.
      obtain ⟨e, k, he8, hk, hδe, hz₂e⟩ := outerTriple_saturated hP h420 ha0
        (by linarith only [ha]) (by linarith only [ha']) (by linarith only [ha]) hLsat
      set z₀ := leastWindow P (37 / 84) a 0
      set z₁ := leastWindow P (37 / 84) a 1
      set z₂ := leastWindow P (37 / 84) a 2
      have he' : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
      have he8' : (8 : ℝ) ≤ e := by exact_mod_cast he8
      have hk' : 3 * (k : ℝ) ≤ e + 1 := by exact_mod_cast hk
      have h4 : e * (4 * P (37 / 84)) =
          2 * (e * (z₀ + 2 * z₁)) + e * (2 * z₀ + z₂) + 3 * (e * z₂) := by
        rw [hsum]
        ring
      have hm := mul_lt_mul_of_pos_left hexcess he'
      have hRe := mul_le_mul_of_nonneg_left hR he'.le
      rcases le_or_gt (4 * (37 / 84) - 1 - 6 * a - e * (2 * z₀ + z₂ - a)) 0 with hχ | hχ
      · rw [max_eq_left hχ, mul_zero, add_zero] at hz₂e
        have hU₂e := mul_le_mul_of_nonneg_left hU₂ he'.le
        have hX : 0 ≤ 4 * (3 / 28) - 3 * a - g / 16 := by
          rcases hgc with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have hX' : 3 * (37 / 84 - 3 * a) ≤ 8 * (4 * (3 / 28) - 3 * a - g / 16) := by
          rcases hgc with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
        have hXe := mul_le_mul_of_nonneg_right he8' hX
        linarith
      · rw [max_eq_right hχ.le] at hz₂e
        have hk1 := mul_le_mul_of_nonneg_right (show (k : ℝ) - 1 ≤ (e - 2) / 3 by linarith)
          hχ.le
        have hδ : 0 ≤ (e - 3) * (e * (2 * z₀ + z₂ - a)) :=
          mul_nonneg (by linarith) (mul_nonneg he'.le (by linarith))
        have hX : 0 ≤ 4 * (3 / 28) - 3 * a - (4 * (37 / 84) - 1 - 6 * a) := by
          linarith only [ha, ha']
        have hX' : 3 * (37 / 84 - 3 * a) - 2 * (4 * (37 / 84) - 1 - 6 * a) ≤
            8 * (4 * (3 / 28) - 3 * a - (4 * (37 / 84) - 1 - 6 * a)) := by
          linarith only [ha, ha']
        have hXe := mul_le_mul_of_nonneg_right he8' hX
        linarith
    · -- Branch IIb: `9 a/10` up to `5/42`, then the trimmed five-slot word.
      rcases le_or_gt a (5 / 42) with h542 | h542
      · have : 5 * P (37 / 84) = (leastWindow P (37 / 84) a 0 + 2 * leastWindow P (37 / 84) a 1) +
            2 * (2 * leastWindow P (37 / 84) a 0 + leastWindow P (37 / 84) a 2) +
            3 * (leastWindow P (37 / 84) a 1 + leastWindow P (37 / 84) a 2) := by
          rw [hsum]
          ring
        linarith
      · have h := profile_le_of_trimmedFiveSlot hP h420 ha0 (s := 37 / 84) (B := 3 / 28) (g := g)
          (by linarith only [ha]) (by linarith only [ha']) hg0
          (by rcases hgc with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith) (by linarith only [hg1]) hR hL'
          (by rcases hgc with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith)
          (by linarith only [ha, ha'])
          (by
            rcases hgc with ⟨h, hg⟩ | ⟨_, hg⟩
            · rw [hg]
              nlinarith [mul_nonneg (sub_nonneg.mpr h542.le) (sub_nonneg.mpr h)]
            · rw [hg]
              linarith)
        linarith

end Erdos361.Row6
