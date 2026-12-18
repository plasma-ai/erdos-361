module

public import Erdos361.UpperBound.Rows.Row17.MediumLowerCutoffs
public import Erdos361.Certificates.Row17MediumUpper.RankData
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Anchors.A10.P8HighCount
import Erdos361.UpperBound.Rows.Row17.MediumLowerPacking
import Erdos361.UpperBound.Rows.Row17.MediumUpperBand
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Certificates.Row17MediumLower.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected fourfold and mixed-triple caps in the upper medium band -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row17

open Shared
open A10 (mixedLabels mixedLabels_mono mixed_const_or_tendsto seven_le_of_not_dvd_sixty)
open Certificates (NQ)
open Certificates.Row17MediumUpper

private theorem medium_period_positive {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ : ℝ} (D : LowerCutoffs U S P a τ) : ∀ᶠ n in U, 0 < D.x n := by
  filter_upwards [D.period.tendsto.eventually (lt_mem_nhds D.period.pos)] with n hn
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hn
  exact (lt_irrefl 0) hn

private theorem fixed_middle_bands {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ : ℝ} (hP : StandingProfile U S P a) (D : LowerCutoffs U S P a τ)
    {e : ℕ} (he : 0 < e) (C : Finset (ZMod e)) (hC : (C.card : ℝ) / e ≤ 2 / 7)
    (hev : ∀ᶠ n in U, e ∣ D.x n ∧ mixedLabels (S n) (D.x n) (D.T₁ n) e = C)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hcut : lo ≤ hi) (hhi : hi ≤ τ - a) :
    P hi - P lo ≤ (2 / 7) * (hi - lo) := by
  have hstrict {u : ℝ} (hu₀ : lo ≤ u) (hu₁ : u < τ - a) :
      P u - P lo ≤ (2 / 7) * (u - lo) := by
    apply (upperBand_label_bound hP.toIsProfile he C hlo hu₀ ?_).trans
      (mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hu₀))
    filter_upwards [hev, D.scale₁.eventually (lt_mem_nhds hu₁), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hT hn₀
    intro z hz _ hz₁
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hzT : z ≤ D.T₁ n := Nat.cast_le.mp (hz₁.trans ((lt_div_iff₀ hnR).mp hT).le)
    rw [← hn.2, ← ZMod.cast_natCast hn.1 z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  rcases hcut.eq_or_lt with h | h
  · simp [h]
  apply le_of_forall_pos_le_add
  intro ε hε
  let u := max lo (hi - ε)
  have hlu : lo ≤ u := le_max_left _ _
  have huh : u < hi := max_lt h (by linarith)
  have hmass := hstrict hlu (huh.trans_le hhi)
  have hd := profile_sub_le hP.toIsProfile huh.le
  have hw : hi - u ≤ ε := by linarith [le_max_right lo (hi - ε)]
  linarith

/-- A fixed fourfold index caps all intervals up to the middle cutoff. A growing
index caps the whole middle window by one quarter of its period. -/
theorem LowerCutoffs.upper_middle_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ : ℝ} (hP : StandingProfile U S P a) (D : LowerCutoffs U S P a τ) (h60 : ∀ᶠ n in U, 60 ∣ n) :
    (∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ τ - a → P hi - P lo ≤ (2 / 7) * (hi - lo)) ∨
      windowMass P a (τ - a) ≤ a / 4 := by
  classical
  let f (n : ℕ) := Classical.epsilon (LowerFourRanks (S n) n (D.x n) (D.T₁ n))
  have hF : ∀ᶠ n in U, LowerFourRanks (S n) n (D.x n) (D.T₁ n) (f n) := by
    filter_upwards [D.period.mem, medium_period_positive D, D.budgets, hP.omits] with n hS hpos hb hnot
    exact Classical.epsilon_spec (exists_lowerFourRanks hnot hS hpos hb.2.2.1)
  rcases mixed_const_or_tendsto U f with ⟨e, heq⟩ | hGrow
  · left
    have hf : ∀ᶠ n in U, LowerFourRanks (S n) n (D.x n) (D.T₁ n) e := by
      filter_upwards [hF, heq] with n hn hq
      simpa only [hq] using hn
    obtain ⟨n, hn⟩ := hf.exists
    have he := hn.2.1
    let _ : NeZero e := ⟨he.ne'⟩
    have hE : ∀ᶠ n in U, ∃ C : Finset (ZMod e), mixedLabels (S n) (D.x n) (D.T₁ n) e = C :=
      Eventually.of_forall fun n => ⟨_, rfl⟩
    obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hE
    obtain ⟨n, hn, hc, hd⟩ := (hf.and (hC.and h60)).exists
    have hn60 : ¬ e ∣ 60 := fun hh => hn.2.2.1 (hh.trans hd)
    have hk : 4 * C.card ≤ e + 2 := by rw [← hc]; exact hn.2.2.2.1
    have hrate := Certificates.Row17MediumLower.fourfold_rate (seven_le_of_not_dvd_sixty he hn60) hn60 hk
    intro lo hi hlo hcut hhi
    exact fixed_middle_bands hP D he C hrate ((hf.mono fun _ h => h.1).and hC) hlo hcut hhi
  · right
    have hr := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).comp hGrow
    have hc : Tendsto (fun n => ((1 / 4 : ℝ) + (1 / 2 : ℝ) / f n) * ((D.x n : ℝ) / n))
        U (𝓝 (a / 4)) := by
      rw [show a / 4 = ((1 / 4 : ℝ) + 0) * a by ring]
      exact (tendsto_const_nhds.add hr).mul D.period.tendsto
    apply le_of_tendsto_of_tendsto D.mass₁ hc
    filter_upwards [hF] with n hf
    obtain ⟨_, he, _, hK, hcap⟩ := hf
    have hR : (4 : ℝ) * (mixedLabels (S n) (D.x n) (D.T₁ n) (f n)).card ≤ (f n : ℝ) + 2 := by
      exact_mod_cast hK
    have heR : (0 : ℝ) < f n := Nat.cast_pos.mpr he
    have hFrac : (mixedLabels (S n) (D.x n) (D.T₁ n) (f n)).card / (f n : ℝ) ≤
        1 / 4 + (1 / 2 : ℝ) / f n := by
      rw [div_le_iff₀ heR, add_mul, div_mul_cancel₀ _ heR.ne']
      linarith only [hR]
    exact (phase_le_of_card (n := n) he hcap).trans (mul_le_mul_of_nonneg_right hFrac (by positivity))

/-- The first two windows obey the upper mixed rate corresponding to the available
independent middle-window cap. -/
theorem LowerCutoffs.upper_mixed_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a τ : ℝ} (hP : StandingProfile U S P a) (D : LowerCutoffs U S P a τ) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hshort : max 0 (τ - (1 + a) / 3) ≤ (1 / 4) * a) (growing : Bool)
    (hMid : windowMass P a (τ - a) ≤ middleRate growing * a) :
    windowMass P a τ + windowMass P a (τ - a) ≤ mixedRate growing * a := by
  classical
  let v₀ := windowMass P a τ
  let v₁ := windowMass P a (τ - a)
  have ha := D.period.pos.le
  let E (n : ℕ) := Classical.epsilon (LowerMixedRanks (S n) n (D.x n) (D.T₀ n) (D.T₁ n))
  have hE : ∀ᶠ n in U, LowerMixedRanks (S n) n (D.x n) (D.T₀ n) (D.T₁ n) (E n) := by
    filter_upwards [D.period.mem, medium_period_positive D, D.budgets, hP.omits, h60] with n hS hp hb hnot hn
    have h2 := even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn)
    exact Classical.epsilon_spec (exists_lowerMixedRanks hnot hS hp h2 hb.2.2.2.1)
  rcases mixed_const_or_tendsto U E with ⟨e, heEq⟩ | hGrow
  · have hFixed : ∀ᶠ n in U, LowerMixedRanks (S n) n (D.x n) (D.T₀ n) (D.T₁ n) e := by
      filter_upwards [hE, heEq] with n hn he
      simpa only [he] using hn
    obtain ⟨n, hn, hn60⟩ := (hFixed.and h60).exists
    have he := hn.2.1
    have hno : ¬ e ∣ 60 := fun h => hn.2.2.1 (h.trans hn60)
    have hseven := seven_le_of_not_dvd_sixty he hno
    have hex : ∀ᶠ n in U, e ∣ D.x n := hFixed.mono fun _ h => h.1
    let _ : NeZero e := ⟨he.ne'⟩
    obtain ⟨i, hi⟩ := forall_card_const (S := S) (U := U) D.x D.T₀ e
    obtain ⟨j, hj⟩ := forall_card_const (S := S) (U := U) D.x D.T₁ e
    obtain ⟨n, hr, hi', hj', hpos⟩ := (hFixed.and (hi.and (hj.and (medium_period_positive D)))).exists
    obtain ⟨_, _, _, hhalf, hK, _, _⟩ := hr
    rw [hi'] at hhalf hK
    rw [hj'] at hK
    have hi₀ : 1 ≤ i := by rw [← hi']; exact Finset.card_pos.mpr ⟨0, zero_mem_windowLabels _ _ _ _ hpos⟩
    have hj₀ : 1 ≤ j := by rw [← hj']; exact Finset.card_pos.mpr ⟨0, zero_mem_windowLabels _ _ _ _ hpos⟩
    have hji : j ≤ i := by
      rw [← hi', ← hj']
      exact Finset.card_le_card (mixedLabels_mono _ _ _ (D.nested n).2.2)
    have hcert : (i : ℝ) / e + min ((j : ℝ) / e) (middleRate growing) - topDeficit e i ≤ mixedRate growing := by
      by_cases hsmall : e ≤ 60
      · exact bounded_mixed_rank hseven hsmall hno hi₀ hhalf hj₀ hji hK growing
      · exact large_mixed_rank (by omega) hK growing
    have hV₀ : v₀ ≤ ((i : ℝ) / e - topDeficit e i) * a := by
      cases hhit : topTripleTest e i
      · simp only [topDeficit, hhit, Bool.false_eq_true, ite_false, sub_zero]
        apply le_of_tendsto_of_tendsto D.mass₀ (D.period.tendsto.const_mul _)
        filter_upwards [hFixed, hi] with n hd hc
        simpa only [hc] using phase_le_of_card (n := n) he hd.2.2.2.2.2.1
      · have hhit' : ∀ᶠ n : ℕ in U, (n : ZMod e) ∈ mixedLabels (S n) (D.x n) (D.T₀ n) e +
            mixedLabels (S n) (D.x n) (D.T₀ n) e + mixedLabels (S n) (D.x n) (D.T₀ n) e := by
          filter_upwards [h60, medium_period_positive D, hi] with n hN hp hc
          apply kneser_triple_hit he _ (zero_mem_windowLabels _ _ _ _ hp)
          intro d hde hd
          have hd₇ := seven_le_of_not_dvd_sixty (Nat.pos_of_dvd_of_pos hde he) (fun hh => hd (hh.trans hN))
          have hh := topTripleTest_sound he hhit (d := d) (by omega) hde (fun hh => hd (hh.trans hN))
          rw [hc]
          omega
        have ht := D.top_charge_of_trim hP hshort he hex hi hhit'
        rw [topDeficit, hhit, ite_eq_left rfl]
        convert ht using 1
        ring
    have hV₁ : v₁ ≤ (j : ℝ) / e * a := by
      apply le_of_tendsto_of_tendsto D.mass₁ (D.period.tendsto.const_mul _)
      filter_upwards [hFixed, hj] with n hd hc
      simpa only [hc] using phase_le_of_card (n := n) he hd.2.2.2.2.2.2
    have hm := mul_le_mul_of_nonneg_right hcert ha
    have hmid : v₁ ≤ min ((j : ℝ) / e) (middleRate growing) * a := by
      rw [min_mul_of_nonneg _ _ ha]
      exact le_min hV₁ hMid
    linarith only [hV₀, hmid, hm]
  · have hleft := (D.mass₀.const_mul 2).add D.mass₁
    have hr := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hGrow
    have hright : Tendsto (fun n => (1 + (1 : ℝ) / E n) * ((D.x n : ℝ) / n)) U (𝓝 a) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hr).mul D.period.tendsto
    have hm : 2 * v₀ + v₁ ≤ a := le_of_tendsto_of_tendsto hleft hright
      (hE.mono fun n h => lowerMixed_large_phase (n := n) h)
    have hc : (1 + middleRate growing) / 2 ≤ mixedRate growing := by
      cases growing <;> norm_num [middleRate, mixedRate, middleRateQ, mixedRateQ, NQ.val, NQ.ofFrac, NQ.den]
    have hc' := mul_le_mul_of_nonneg_right hc ha
    linarith only [hm, hMid, hc']

end Erdos361.Row17
