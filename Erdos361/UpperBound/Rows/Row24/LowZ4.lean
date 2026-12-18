module

public import Erdos361.UpperBound.Rows.Row24.Terminal
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.Rows.Row24.Cap
import Erdos361.UpperBound.Rows.Row6.W33Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: the low-scale three-window region

Below `11ρ/10`, the saturated triple and its rank test control the two
long windows. Above that scale, the repeated-slot bounds of row 6 apply
at the moving prefix maximum. A surplus in the five-slot word forces
the short window into at most one quarter of the labels. This suffices
through `17ρ/15`.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}

private theorem low_rank_onlyNine {e r₀ r₁ : ℕ} (he : 8 ≤ e) (hdvd : ¬ e ∣ 420)
    (hrank : r₀ + 2 * r₁ = e + 1) (h₀ : 9 * e < 22 * r₀) (h₁ : 6 * e < 19 * r₁) :
    e = 9 ∧ r₀ = 4 ∧ r₁ = 3 := by
  have he' : e < 26 := by omega
  interval_cases e <;> omega

/-- A saturated top-and-middle triple cannot have both long windows above the two rank gates. -/
private theorem low_rank_exclusion (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (hb₀ : 3 * a ≤ b) (hb₁ : b ≤ 4 * a) (hbud : 3 * b - 3 * a ≤ 1)
    (hR : a < windowMass P a b + 2 * windowMass P a (b - a))
    (hX : 9 / 22 * a < windowMass P a b) (hZ : 6 / 19 * a < windowMass P a (b - a)) : False := by
  have hs : a < leastWindow P b a 0 + 2 * leastWindow P b a 1 := by
    simpa [leastWindow, leastWindowTop] using hR
  obtain ⟨e, β, A₀, A₁, he, hdvd, hβ, hβn, h0, hsub, hmiss, hrank, hcap₀, hcap₁, -, -⟩ :=
    threeWindows_saturated hP h420 h420 ha hb₁ hb₀ (by linarith) hs
  have he' : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have h₀ := lt_card_of_window ha he' hX
    (by simpa [leastWindow, leastWindowTop] using hcap₀ :
      windowMass P a b ≤ (A₀.card : ℝ) * a / e)
  have h₁ := lt_card_of_window ha he' hZ
    (by simpa [leastWindow, leastWindowTop] using hcap₁ :
      windowMass P a (b - a) ≤ (A₁.card : ℝ) * a / e)
  have h₀' : 9 * e < 22 * A₀.card := by
    have h : ((9 * e : ℕ) : ℝ) < ((22 * A₀.card : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  have h₁' : 6 * e < 19 * A₁.card := by
    have h : ((6 * e : ℕ) : ℝ) < ((19 * A₁.card : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  obtain ⟨rfl, -, hcard⟩ := low_rank_onlyNine he hdvd hrank h₀' h₁'
  exact threeWindows_not_orderNine h420 hβ hβn h0 hsub hmiss hcard

/-- A surplus in the five-slot word leaves at most a quarter of the labels for the short
prefix. The bound uses only nesting and the surplus rank inequality. -/
private theorem short_le_of_five_surplus (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    (hb₀ : 3 * a ≤ b) (hb₁ : b ≤ 4 * a) (hbud : 5 * b - 10 * a ≤ 1)
    (hsurplus : a < windowMass P a (b - a) + 4 * P (b - 2 * a)) :
    4 * P (b - 2 * a) ≤ b - 3 * a := by
  classical
  have hl := hP.le_atTop
  let y (n : ℕ) := leastPositive (S n)
  have hy := leastPositive_actualPeriod hP ha
  let t : Fin 5 → ℝ := ![b - a, b - 2 * a, b - 2 * a, b - 2 * a, b - 2 * a]
  have hsumt : ∑ i, t i = 5 * b - 9 * a := by
    simp only [Fin.sum_univ_five, t]
    norm_num
    ring
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y a (fun n => n) 1 5 t
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp [t] <;> linarith) (by rw [hsumt]; linarith)
  have hz : windowMass P a (b - 2 * a) = P (b - 2 * a) := by
    rw [windowMass, profileZeroBelowScale U S P a hP.toIsProfile hP.scale _
      (by linarith : b - 2 * a - a ≤ a), sub_zero]
  have hsum : a < ∑ i, windowMass P a (t i) := by
    simp only [Fin.sum_univ_five, t]
    norm_num
    rw [hz]
    linarith
  obtain ⟨e, β, A, he, -, hev, h0, -, -, hrank, hnest, -⟩ :=
    surplusWord hP h420 hy (by norm_num) hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum
  have he0 : 0 < e := by omega
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  have hA2 : A 2 = A 1 := (hnest 2 1 (by simp [t])).antisymm (hnest 1 2 (by simp [t]))
  have hA3 : A 3 = A 1 := (hnest 3 1 (by simp [t])).antisymm (hnest 1 3 (by simp [t]))
  have hA4 : A 4 = A 1 := (hnest 4 1 (by simp [t])).antisymm (hnest 1 4 (by simp [t]))
  have hsub : A 1 ⊆ A 0 := hnest 1 0 (by simp [t]; linarith)
  have hcard := Finset.card_le_card hsub
  rw [Fin.sum_univ_five, hA2, hA3, hA4] at hrank
  have hquarter : 4 * (A 1).card ≤ e := by omega
  have hquarter' : 4 * ((A 1).card : ℝ) ≤ e := by exact_mod_cast hquarter
  let θ (n : ℕ) : ℝ := a * n - (y n : ℝ) + 1
  have hθ : Tendsto (fun n : ℕ => θ n / n) U (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := a)).sub hy.tendsto).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl)
    rw [sub_self, zero_add] at h
    refine h.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [θ, y, add_div, sub_div, mul_div_cancel_right₀ _ hn']
  have hpack := mul_profile_le_of_labels hP he0 (h0 1) (T := T 1) (t := b - 2 * a)
    (η := a) (θ := θ) (hTlim 1) hθ (by
      filter_upwards [hev] with n hn z hz _ hzT
      have : ZMod.cast (z : ZMod (y n)) ∈ A 1 := by
        rw [← hn.2.2 1]
        exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
      rwa [ZMod.cast_natCast hn.1] at this) (Eventually.of_forall fun n z hz hz0 _ _ => by
      have hyz : y n ≤ z := Nat.sInf_le ⟨hz0, hz⟩
      have h : (y n : ℝ) ≤ z := by exact_mod_cast hyz
      dsimp only [θ]
      linarith)
  rw [max_eq_right (by linarith : 0 ≤ b - 2 * a - a)] at hpack
  have hmul := mul_le_mul_of_nonneg_right hquarter' (show 0 ≤ b - 3 * a by linarith)
  apply le_of_mul_le_mul_left _ he'
  nlinarith only [hpack, hmul]

/-- The low piece of Z4 is bounded by the ramp on its entire closed scale range. -/
theorem profile_le_z4_low (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9) (ha₀ : s / 4 < a) (ha₁ : a ≤ 17 / 133)
    (halo : a ≤ 17 / 15 * ((5 * s - 1) / 11)) : P s ≤ (5 * s - 1) / 11 := by
  by_contra! hex
  obtain ⟨-, b, hb₀, hb₁, hPb, -, -⟩ := exists_z4_prefixTop hP h420 hs₀ ha₀ hex
  have ha : 0 < a := by linarith
  have hcap := windowPairCap hP h420 hs₀ hs₁.le hex (by linarith)
  let X := windowMass P a b
  let Z := windowMass P a (b - a)
  let V := windowMass P a (b - 2 * a)
  obtain ⟨hb₃, hb₄, hm, hp, hQ, hbud, hpair, htwo⟩ :=
    z4_windowRows hP h420 hs₀ hs₁.le ha₀ ha₁ hex hb₀ hb₁ hPb
  change P s = X + Z + V at hm
  change P (b - 2 * a) = V at hp
  change Z + V ≤ a / 2 at hQ
  rcases le_or_gt a (11 / 10 * ((5 * s - 1) / 11)) with hlow | hhigh
  · have hL : 2 * X + V ≤ a + (5 * s - 1 - 10 * a) / 16 := by
      obtain ⟨-, -, -, hL⟩ := threeWindows hP h420 hcap ha hb₄.le hb₃.le
        (by linarith) (by linarith)
      have hLv : 2 * X + V ≤ threeWindowCap b a := by
        simpa [X, V, leastWindow, leastWindowTop] using hL
      have hmax : max 0 (5 * b - 1 - 10 * a) ≤ 5 * s - 1 - 10 * a :=
        max_le (by linarith) (by linarith)
      unfold threeWindowCap at hLv
      linarith
    rcases le_or_gt (X + 2 * Z) a with hR | hR
    · have hbound : P s ≤ 99 / 100 * ((5 * s - 1) / 11) := by
        linear_combination hm + (3 / 5 : ℝ) * hQ + (2 / 5 : ℝ) * hL +
          (1 / 5 : ℝ) * hR + (13 / 20 : ℝ) * hlow
      linarith only [hbound, hex, hs₀]
    rcases le_or_gt X (9 / 22 * a) with hX | hX
    · linarith only [hm, hQ, hX, hlow, hex]
    rcases le_or_gt Z (6 / 19 * a) with hZ | hZ
    · have hbound : P s ≤ 759 / 760 * ((5 * s - 1) / 11) := by
        linear_combination hm + (1 / 2 : ℝ) * hQ + (1 / 2 : ℝ) * hL +
          (1 / 2 : ℝ) * hZ + (181 / 304 : ℝ) * hlow
      linarith only [hbound, hex, hs₀]
    exact low_rank_exclusion hP h420 ha hb₃.le hb₄.le hbud.le hR hX hZ
  · have hL := Row6.twoTop_le_of_gates hP h420 ha (s := b) (by linarith)
      hb₃.le hb₄.le hbud.le (by linarith)
    have hR := Row6.topMid_le_of_gates hP h420 ha (s := b) (r := (5 * s - 1) / 11)
      (by linarith) hb₃.le hbud.le htwo.le hL (by linarith) (by linarith)
      (fun _ => ⟨by linarith, by linarith⟩)
    rw [hp] at hL
    change 2 * X + V ≤ a at hL
    change X + 2 * Z ≤ a at hR
    have hW : Z + 4 * V ≤ a := by
      by_contra! hW
      have hsurplus : a < windowMass P a (b - a) + 4 * P (b - 2 * a) := by
        rw [hp]
        exact hW
      have hV := short_le_of_five_surplus hP h420 ha hb₃.le hb₄.le (by linarith) hsurplus
      rw [hp] at hV
      linarith only [hm, hL, hR, hV, halo, hb₁, hs₀, hex]
    linarith only [hm, hL, hR, hW, halo, hex]

/-- The entire Z4 zone, including its low, sixfold and terminal pieces. -/
theorem profile_le_z4 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : s / 4 < a) (ha₁ : a ≤ 17 / 133) :
    P s ≤ (5 * s - 1) / 11 :=
  profile_le_z4_of_low hP h420 hs₀ hs₁ ha₀ ha₁
    (fun hs ha => profile_le_z4_low hP h420 hs₀ hs ha₀ ha₁ ha)

/-- The bound on packing band O suffices for row 24. -/
theorem holds_of_packing
    (hO : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → (∀ᶠ n in U, ¬ 11 ∣ n) →
      61 / 140 ≤ s → s ≤ 4 / 9 → (18 - 24 * s) / 77 < a →
      a < min ((24 * s - 7) / 33) (27 / 250) → P s ≤ (5 * s - 1) / 11) :
    (⟨420, 61 / 140, 4 / 9, 5 / 11, -1 / 11⟩ : MiddleRow).Holds :=
  holds_of_Z3_Z4 (zoneBound_Z3_of_packing hO)
    (fun _ _ _ _ _ hP h420 _ hs₀ hs₁ ha₀ ha₁ => profile_le_z4 hP h420 hs₀ hs₁ ha₀ ha₁)

end Erdos361.Row24
