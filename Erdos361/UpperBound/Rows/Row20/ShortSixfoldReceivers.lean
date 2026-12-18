module

public import Erdos361.UpperBound.Rows.Row20.ShortSixfoldCore
public import Erdos361.UpperBound.Rows.Row20.ShortTripledEleven
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical reflected receivers for the two order-eleven boost inputs -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open Shared A15 T6 Certificates.A15Powers

/-- Width in units of one normalized residue class at the counting cutoff. -/
noncomputable def boostMass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s e u E) (r : ℕ) : ℝ :=
  if r = 0 ∨ r ∈ E then D.mass r else 0

theorem boostMass_nonnegative {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s e u E) (r : ℕ) :
    0 ≤ boostMass D r := by
  unfold boostMass
  split
  · exact D.mass_nonneg r
  · rfl

private theorem floor_ratio {U : Ultrafilter ℕ} (hl : (U : Filter ℕ) ≤ atTop) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) U (𝓝 c) :=
  tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hc))

private theorem anchor_floor_large {U : Ultrafilter ℕ} (hl : (U : Filter ℕ) ≤ atTop) :
    ∀ᶠ n : ℕ in U, (59 / 200 : ℝ) * n ≤ ⌊anchor * n⌋₊ := by
  have hpos : (0 : ℝ) ≤ anchor := by norm_num [anchor]
  have h := (floor_ratio hl hpos).eventually (lt_mem_nhds (by norm_num [anchor] :
    (59 / 200 : ℝ) < anchor))
  filter_upwards [h, hl (eventually_gt_atTop 0)] with n hn hn₀
  have hR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  exact ((lt_div_iff₀ hR).mp hn).le

private theorem normalized_reflection_congruence {n u k : ℕ} {r v : ZMod 11}
    (hu : IsUnit (u : ZMod 11)) (hn : (u : ZMod 11) * (n : ZMod 11) = 1)
    (hres : (k : ZMod 11) * r + v = 1) :
    (k : ZMod 11) * ((u : ZMod 11)⁻¹ * r) + (u : ZMod 11)⁻¹ * v = n := by
  apply hu.mul_left_cancel
  have hc (q : ZMod 11) : (u : ZMod 11) * ((u : ZMod 11)⁻¹ * q) = q := by
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
  rw [mul_add, mul_left_comm (u : ZMod 11) (k : ZMod 11), hc, hc, hres, hn]

private theorem shifted_reflection_limit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a ℓ μ ν : ℝ} {u h k r v : ℕ} {A R : ℕ → Finset ℕ} {L : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod 11)) (hℓ : ℓ < anchor)
    (hclass : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n))
    (hbn : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1)
    (hk : 1 ≤ k) (hkh : k ≤ h) (hres : (h : ZMod 11) * (r : ZMod 11) + (v : ZMod 11) = 1)
    (hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 ℓ))
    (hAμ : Tendsto (fun n : ℕ => (11 : ℝ) * (A n).card / n) U (𝓝 μ))
    (hRμ : Tendsto (fun n : ℕ => (11 : ℝ) * (R n).card / n) U (𝓝 ν))
    (hA : ∀ᶠ n : ℕ in U, ∀ z ∈ A n, z ∈ S n ∧ (z : ZMod 11) = (u : ZMod 11)⁻¹ * r)
    (hR : ∀ᶠ n : ℕ in U, ∀ z ∈ R n, z ∈ S n ∧ L n ≤ z ∧ z ≤ ⌊anchor * n⌋₊ ∧
      (z : ZMod 11) = (u : ZMod 11)⁻¹ * v)
    (hmax : ∀ᶠ n : ℕ in U, ∀ z ∈ A n, h * z + L n ≤ n)
    (hspan : ∀ᶠ n : ℕ in U, ∀ x ∈ A n, ∀ z ∈ A n,
      k * z + leastPositive (S n) + L n ≤ k * x + ⌊anchor * n⌋₊) :
    (k : ℝ) * μ + ν ≤ anchor - ℓ := by
  let T (n : ℕ) := ⌊anchor * n⌋₊
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 anchor) :=
    floor_ratio hP.le_atTop (by norm_num [anchor])
  have hp := (hT.sub hL).eventually (lt_mem_nhds (sub_pos.mpr hℓ))
  have hLT : ∀ᶠ n : ℕ in U, L n ≤ T n := by
    filter_upwards [hp, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    exact_mod_cast ((div_lt_div_iff_of_pos_right hnR).mp (sub_pos.mp hn)).le
  have hε : Tendsto (fun n : ℕ => (11 : ℝ) * (k : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat ((11 : ℝ) * (k : ℝ))).mono_left hP.le_atTop
  have hlim := le_of_tendsto_of_tendsto ((hAμ.const_mul (k : ℝ)).add hRμ) ((hT.sub hL).add hε) (by
    filter_upwards [hP.omits, hclass, hbn, hLT, hA, hR, hmax, hspan] with n hn hc hbn hLT hA hR hmax hspan
    have hres' := normalized_reflection_congruence hu hbn hres
    have hcast := (ZMod.natCast_eq_zero_iff _ 11).mpr hc.2
    have h := shifted_reflection_charge hn hLT hc.1 (Row2.leastPositive_mem hc.1)
      hcast hk hkh hres' hA hR hmax hspan
    have hR' : (11 : ℝ) * ((k : ℝ) * (A n).card + (R n).card) ≤
        (T n : ℝ) - L n + 11 * (k : ℝ) := by exact_mod_cast h
    have hR'' : (k : ℝ) * (11 * ((A n).card : ℝ)) + 11 * ((R n).card : ℝ) ≤
        (T n : ℝ) - L n + 11 * (k : ℝ) := by linarith only [hR']
    simpa only [add_div, sub_div, mul_div_assoc] using div_le_div_of_nonneg_right hR'' (Nat.cast_nonneg n))
  simpa only [add_zero] using hlim

private theorem first_floor_of_boost_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a anchor 11 u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod 11))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1)
    {r j h k : ℕ} {lo : ℝ} (hr : r ∈ E) (hk : 0 < k)
    (ht : ProfileTail U S (u : ZMod 11) (j : ZMod 11) (height (boostGate 11 1 2) h).val)
    (hres : (k : ZMod 11) * r + (j : ZMod 11) = 1)
    (hlo : (k : ℝ) * lo ≤ 1 - (height (boostGate 11 1 2) h).val) :
    lo ≤ D.height r := by
  have hH : (0 : ℝ) ≤ (height (boostGate 11 1 2) h).val :=
    by exact_mod_cast Certificates.NQ.val_nonneg _
  have hword := first_word_ge_of_tail D hP hu hH ht hb (fun _ : Fin k => r) (fun _ => hr)
    (by simpa [Finset.sum_const, nsmul_eq_mul] using hres)
  have h' : 1 - (height (boostGate 11 1 2) h).val ≤ (k : ℝ) * D.height r := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hword
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < k by exact_mod_cast hk)).mp (hlo.trans h')

private theorem label_lower_eventually {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a anchor 11 u E)
    (hP : StandingProfile U S P a) {r : ℕ} (hr : r ∈ E) {lo : ℝ} (hlo : lo < D.height r) :
    ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) ⌊anchor * n⌋₊ 11 ((u : ZMod 11)⁻¹ * r),
      lo * n ≤ z := by
  have h := (D.first_limit r hr).eventually (lt_mem_nhds hlo)
  filter_upwards [h, D.first_mem_min r hr, hP.le_atTop (eventually_gt_atTop 0)] with n hn hmin hn₀ z hz
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  exact ((lt_div_iff₀ hnR).mp hn).le.trans (by exact_mod_cast hmin.2 z hz)

private theorem least_period_upper {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : a ≤ 27 / 1000) :
    ∀ᶠ n : ℕ in U, (leastPositive (S n) : ℝ) ≤ (3 / 100 : ℝ) * n := by
  have h := hP.scale.eventually (gt_mem_nhds (ha.trans_lt (by norm_num : (27 / 1000 : ℝ) < 3 / 100)))
  filter_upwards [h, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
  exact ((div_lt_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn₀)).mp hn).le

private theorem point_upper {S : AddSubmonoid ℕ} {n r z : ℕ} {u : ℕ}
    (hz : z ∈ labelMembers S ⌊anchor * n⌋₊ 11 ((u : ZMod 11)⁻¹ * r)) :
    (z : ℝ) ≤ anchor * n :=
  (show (z : ℝ) ≤ ⌊anchor * n⌋₊ by exact_mod_cast (mem_labelMembers.mp hz).1.2).trans
    (Nat.floor_le (mul_nonneg (by norm_num [anchor]) (Nat.cast_nonneg n)))

private theorem boost_floor_four : (2 : ℚ) * (273 / 1000) ≤ 1 - (height (boostGate 11 1 2) 3).val := by
  decide +kernel

private theorem boost_floor_eight : (3 : ℚ) * (23 / 100) ≤ 1 - (height (boostGate 11 1 2) 2).val := by
  decide +kernel

private theorem boost_floor_ten : (8 : ℚ) * (17 / 200) ≤ 1 - (height (boostGate 11 1 2) 2).val := by
  decide +kernel

/-- In the first exceptional boost input, the class-four donor pays for its
full width through holes in the zero receiver. -/
theorem boostEleven_four_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s 11 u E)
    (hs : s = anchor)
    (hP : StandingProfile U S P a) (ha₀ : 267 / 10000 ≤ a) (ha₁ : a ≤ 27 / 1000)
    (hu : IsUnit (u : ZMod 11))
    (hclass : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1)
    (htails : ∀ h, 2 ≤ h → ∀ r ∈ power 11 [0, 5] h,
      ProfileTail U S (u : ZMod 11) (r : ZMod 11) (height (boostGate 11 1 2) h).val) :
    boostMass D 0 + boostMass D 4 ≤ anchor - 267 / 10000 := by
  subst s
  by_cases h4 : 4 ∈ E
  · let A (n : ℕ) := labelMembers (S n) ⌊anchor * n⌋₊ 11 ((u : ZMod 11)⁻¹ * 4)
    let R (n : ℕ) := labelMembers (S n) ⌊anchor * n⌋₊ 11 0
    have hFloor : (273 / 1000 : ℝ) ≤ D.height 4 := by
      apply first_floor_of_boost_tail D hP hu hb h4 (k := 2) (by decide) (j := 4)
        (htails 3 (by decide) 4 (by decide +kernel)) (by decide +kernel)
      have hc := (Rat.cast_le (K := ℝ)).mpr boost_floor_four
      push_cast at hc
      exact hc
    have hlo := label_lower_eventually D hP h4
      (show (27 / 100 : ℝ) < D.height 4 by linarith only [hFloor])
    have hp := least_period_upper hP ha₁
    have hT := anchor_floor_large hP.le_atTop
    have hμ : Tendsto (fun n : ℕ => (11 : ℝ) * (A n).card / n) U (𝓝 (boostMass D 4)) := by
      simpa [A, boostMass, h4] using D.mass_limit 4
    have hν : Tendsto (fun n : ℕ => (11 : ℝ) * (R n).card / n) U (𝓝 (boostMass D 0)) := by
      simpa [R, boostMass] using D.mass_limit 0
    have hresult := shifted_reflection_limit (h := 3) (k := 3) (r := 4) (v := 0)
      hP hu (ha₁.trans_lt (by norm_num [anchor])) hclass hb (by decide) (by decide)
      (by decide +kernel) hP.scale hμ hν
      (Eventually.of_forall fun _ z hz => (mem_labelMembers.mp hz).2)
      (Eventually.of_forall fun n z hz => by
        have hm := mem_labelMembers.mp hz
        refine ⟨hm.2.1, Nat.sInf_le ⟨hm.1.1, hm.2.1⟩, hm.1.2, ?_⟩
        simpa only [Nat.cast_zero, mul_zero] using hm.2.2)
      (by
        filter_upwards [hp] with n hpn z hz
        have hzR := point_upper hz
        norm_num [anchor] at hzR
        exact_mod_cast (show 3 * (z : ℝ) + (leastPositive (S n) : ℝ) ≤ n by
          nlinarith only [hzR, hpn, Nat.cast_nonneg (α := ℝ) n]))
      (by
        filter_upwards [hlo, hp, hT] with n hl hpn hTn x hx z hz
        have hxR := hl x hx
        have hzR := point_upper hz
        norm_num [anchor] at hzR
        exact_mod_cast (show
          3 * (z : ℝ) + (leastPositive (S n) : ℝ) + (leastPositive (S n) : ℝ) ≤
            3 * (x : ℝ) + (⌊anchor * n⌋₊ : ℝ) by
          nlinarith only [hxR, hzR, hpn, hTn, Nat.cast_nonneg (α := ℝ) n]))
    norm_num at hresult
    linarith only [hresult, boostMass_nonnegative D 4, ha₀]
  · have haS : (267 / 10000 : ℝ) ≤ anchor := by norm_num [anchor]
    simpa [boostMass, h4] using D.zero_mass.trans (sub_le_sub_left (le_min ha₀ haS) anchor)

/-- In the second exceptional boost input, class eight and early class ten
both charge the same late class-ten receiver. -/
theorem boostEleven_eight_ten {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s 11 u E)
    (hs : s = anchor)
    (hP : StandingProfile U S P a) (ha₁ : a ≤ 27 / 1000) (hu : IsUnit (u : ZMod 11))
    (hclass : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1)
    (htails : ∀ h, 2 ≤ h → ∀ r ∈ power 11 [0, 10] h,
      ProfileTail U S (u : ZMod 11) (r : ZMod 11) (height (boostGate 11 1 2) h).val) :
    boostMass D 8 + boostMass D 10 ≤ anchor - 1 / 10 := by
  subst s
  classical
  let L (n : ℕ) := ⌊(1 / 10 : ℝ) * n⌋₊
  let F (r n : ℕ) := if r ∈ E then
    labelMembers (S n) ⌊anchor * n⌋₊ 11 ((u : ZMod 11)⁻¹ * r) else ∅
  let A (n : ℕ) := (F 10 n).filter (· ≤ L n)
  let R (n : ℕ) := F 10 n \ A n
  obtain ⟨E₀, _, ⟨D₀⟩⟩ := exists_massData (s := 1 / 10) hP (by norm_num) (by decide : 0 < 11) hu
  let μ : ℝ := if 10 ∈ E then D₀.mass 10 else 0
  have hμ₀ : 0 ≤ μ := by
    unfold μ
    split
    · exact D₀.mass_nonneg 10
    · rfl
  have hsub (r n : ℕ) : F r n ⊆ labelMembers (S n) ⌊anchor * n⌋₊ 11 ((u : ZMod 11)⁻¹ * r) := by
    unfold F
    split
    · rfl
    · exact Finset.empty_subset _
  have hAsub (n : ℕ) : A n ⊆ F 10 n := Finset.filter_subset _ _
  have hscaleL (n : ℕ) : (L n : ℝ) ≤ (1 / 10 : ℝ) * n :=
    Nat.floor_le (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 (1 / 10)) :=
    floor_ratio hP.le_atTop (by norm_num)
  have hLsub (n : ℕ) : L n ≤ ⌊anchor * n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num [anchor]) (Nat.cast_nonneg n))
  have hFull (r : ℕ) (hr : r ≠ 0) :
      Tendsto (fun n : ℕ => (11 : ℝ) * (F r n).card / n) U (𝓝 (boostMass D r)) := by
    by_cases hE : r ∈ E
    · simpa [F, boostMass, hE] using D.mass_limit r
    · simp only [F, hE, hr, or_self, ite_false, Finset.card_empty, Nat.cast_zero,
        mul_zero, zero_div, boostMass]
      exact tendsto_const_nhds
  have hA : Tendsto (fun n : ℕ => (11 : ℝ) * (A n).card / n) U (𝓝 μ) := by
    by_cases hE : 10 ∈ E
    · have hAeq (n : ℕ) : A n = labelMembers (S n) (L n) 11 ((u : ZMod 11)⁻¹ * 10) := by
        ext z
        simp only [A, F, hE, ite_true, Finset.mem_filter, mem_labelMembers]
        constructor
        · exact fun ⟨⟨⟨hz, _⟩, hm, hr⟩, hL⟩ => ⟨⟨hz, hL⟩, hm, hr⟩
        · exact fun ⟨⟨hz, hL⟩, hm, hr⟩ => ⟨⟨⟨hz, hL.trans (hLsub n)⟩, hm, hr⟩, hL⟩
      simpa only [μ, hE, ite_true, hAeq, L, Nat.cast_ofNat] using D₀.mass_limit 10
    · simp only [A, F, μ, hE, ite_false, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
        mul_zero, zero_div]
      exact tendsto_const_nhds
  have hR : Tendsto (fun n : ℕ => (11 : ℝ) * (R n).card / n) U (𝓝 (boostMass D 10 - μ)) := by
    refine ((hFull 10 (by decide)).sub hA).congr' (Eventually.of_forall fun n => ?_)
    simp only [R, Finset.card_sdiff_of_subset (hAsub n), Nat.cast_sub (Finset.card_le_card (hAsub n)),
      mul_sub, sub_div]
  have hRmem : ∀ᶠ n : ℕ in U, ∀ z ∈ R n, z ∈ S n ∧ L n ≤ z ∧ z ≤ ⌊anchor * n⌋₊ ∧
      (z : ZMod 11) = (u : ZMod 11)⁻¹ * 10 := Eventually.of_forall fun n z hz => by
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp hz
    have h := mem_labelMembers.mp (hsub 10 n hz₁)
    have hnL : ¬ z ≤ L n := fun hzL => hz₂ (Finset.mem_filter.mpr ⟨hz₁, hzL⟩)
    exact ⟨h.2.1, by omega, h.1.2, h.2.2⟩
  have hlo8 : ∀ᶠ n : ℕ in U, ∀ z ∈ F 8 n, (22 / 100 : ℝ) * n ≤ z := by
    by_cases hE : 8 ∈ E
    · have hFloor : (23 / 100 : ℝ) ≤ D.height 8 := by
        apply first_floor_of_boost_tail D hP hu hb hE (k := 3) (by decide) (j := 10)
          (htails 2 (by decide) 10 (by decide +kernel)) (by decide +kernel)
        have hc := (Rat.cast_le (K := ℝ)).mpr boost_floor_eight
        push_cast at hc
        exact hc
      exact (label_lower_eventually D hP hE (by linarith only [hFloor])).mono
        (fun n hn z hz => hn z (hsub 8 n hz))
    · exact Eventually.of_forall fun n z hz => by simp [F, hE] at hz
  have hlo10 : ∀ᶠ n : ℕ in U, ∀ z ∈ A n, (2 / 25 : ℝ) * n ≤ z := by
    by_cases hE : 10 ∈ E
    · have hFloor : (17 / 200 : ℝ) ≤ D.height 10 := by
        apply first_floor_of_boost_tail D hP hu hb hE (k := 8) (by decide) (j := 9)
          (htails 2 (by decide) 9 (by decide +kernel)) (by decide +kernel)
        have hc := (Rat.cast_le (K := ℝ)).mpr boost_floor_ten
        push_cast at hc
        exact hc
      exact (label_lower_eventually D hP hE (by linarith only [hFloor])).mono
        (fun n hn z hz => hn z (hsub 10 n (hAsub n hz)))
    · exact Eventually.of_forall fun n z hz => by simp [A, F, hE] at hz
  have hp := least_period_upper hP ha₁
  have hT := anchor_floor_large hP.le_atTop
  have h8 := shifted_reflection_limit (h := 3) (k := 2) (r := 8) (v := 10)
    hP hu (by norm_num [anchor]) hclass hb (by decide) (by decide) (by decide +kernel)
    hL (hFull 8 (by decide)) hR
    (Eventually.of_forall fun n z hz => (mem_labelMembers.mp (hsub 8 n hz)).2) hRmem
    (Eventually.of_forall fun n z hz => by
      have hzr := point_upper (hsub 8 n hz)
      norm_num [anchor] at hzr
      exact_mod_cast (show 3 * (z : ℝ) + (L n : ℝ) ≤ n by
        nlinarith only [hzr, hscaleL n, Nat.cast_nonneg (α := ℝ) n]))
    (by
      filter_upwards [hlo8, hp, hT] with n hlow hpn hTn x hx z hz
      have hxr := hlow x hx
      have hzr := point_upper (hsub 8 n hz)
      norm_num [anchor] at hzr
      exact_mod_cast (show 2 * (z : ℝ) + (leastPositive (S n) : ℝ) + (L n : ℝ) ≤
        2 * (x : ℝ) + (⌊anchor * n⌋₊ : ℝ) by
        nlinarith only [hxr, hzr, hpn, hTn, hscaleL n, Nat.cast_nonneg (α := ℝ) n]))
  have h10 := shifted_reflection_limit (h := 9) (k := 5) (r := 10) (v := 10)
    hP hu (by norm_num [anchor]) hclass hb (by decide) (by decide) (by decide +kernel)
    hL hA hR
    (Eventually.of_forall fun n z hz => (mem_labelMembers.mp (hsub 10 n (hAsub n hz))).2) hRmem
    (Eventually.of_forall fun n z hz => by
      have hzL : (z : ℝ) ≤ L n := by exact_mod_cast (Finset.mem_filter.mp hz).2
      exact_mod_cast (show 9 * (z : ℝ) + (L n : ℝ) ≤ n by linarith only [hzL, hscaleL n]))
    (by
      filter_upwards [hlo10, hp, hT] with n hlow hpn hTn x hx z hz
      have hxr := hlow x hx
      have hzL : (z : ℝ) ≤ L n := by exact_mod_cast (Finset.mem_filter.mp hz).2
      exact_mod_cast (show 5 * (z : ℝ) + (leastPositive (S n) : ℝ) + (L n : ℝ) ≤
        5 * (x : ℝ) + (⌊anchor * n⌋₊ : ℝ) by
        nlinarith only [hxr, hzL, hpn, hTn, hscaleL n, Nat.cast_nonneg (α := ℝ) n]))
  norm_num at h8 h10
  linarith only [h8, h10, hμ₀]

end Erdos361.Row20
