module

public import Erdos361.UpperBound.Anchors.A10.DonorPadding
import Erdos361.UpperBound.Anchors.A10.P8HighTop
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Translated high donors at cutoff two sevenths -/

@[expose] public section

open Filter Topology

namespace Erdos361.A10

open Shared

private theorem p8_lattice {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (D : PrefixDonor U S P a t) {h : ℕ}
    (hh : D.d ∣ h) (h60 : D.d ∣ 60) (hS : ∀ᶠ n in U, 60 ∣ n) :
    ∀ᶠ n : ℕ in U, (n : ZMod D.d) = h * D.r := by
  filter_upwards [hS] with n hn
  rw [(ZMod.natCast_eq_zero_iff n D.d).mpr (h60.trans hn),
    (ZMod.natCast_eq_zero_iff h D.d).mpr hh, zero_mul]

private theorem p8_mixed_step_three {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 3 / 28 ≤ a) (ha₁ : a ≤ 1 / 8)
    (D : PrefixDonor U S P a (2 / 7 - a)) (hp : 0 < P (2 / 7 - a))
    (hd : D.d = 3) (h3 : ∀ᶠ n in U, ¬ 3 ∣ leastPositive (S n)) :
    P (2 / 7) ≤ 3 / 56 := by
  let s : ℝ := 2 / 7
  let t := s - a
  let x := fun n => leastPositive (S n)
  let r : ZMod 3 := D.r.cast
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP (by linarith)
  have ht : 0 ≤ t := by dsimp [t, s]; linarith
  have hts : t ≤ s := by dsimp [t]; linarith
  obtain ⟨V, T, _, hTbound, _, hT, hbud, hVm, hTm⟩ :=
    exists_mixedFourCutoffs hP hx ht hts (by dsimp [s, t]; linarith)
  obtain ⟨e, he⟩ := exists_mixedFourProfile hP hx hbud
  have hbelow : P (t - a) = 0 :=
    Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by dsimp [s, t]; linarith)
  have htMass : windowMass P a t = P t := by unfold windowMass; rw [hbelow, sub_zero]
  rw [htMass] at hTm
  have hm := Shared.profileAlongCutoffs U S P hP.toIsProfile T t hT
  have hclass : ∀ᶠ n in U, ∀ z, 0 < z → z ≤ T n → z ∈ S n → (z : ZMod 3) = r := by
    filter_upwards [D.prefix_class] with n hn
    intro z hz hzT hzS
    have hTn := Nat.le_floor (hTbound n)
    have hz' := hn z hz (hzT.trans hTn) hzS
    have h3d : 3 ∣ D.d := by simp [hd]
    simpa [r, ZMod.cast_natCast h3d] using
      congrArg (ZMod.cast : ZMod D.d → ZMod 3) hz'
  have hxT : ∀ᶠ n in U, x n ≤ T n := by
    filter_upwards [hm.eventually (lt_mem_nhds hp)] with n hn
    have hcount : 0 < semigroupPrefixCard (S n) (T n) := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hn
    exact (leastPositive_le_of_semigroupPrefixCard_pos hcount).2
  have hsite (n z : ℕ) (hz : 0 < z) (hSz : z ∈ S n) : x n ≤ z :=
    Nat.sInf_le ⟨hz, hSz⟩
  have herror (c : ℝ) := (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hP.le_atTop
  rcases mixed_const_or_tendsto U e with ⟨d, hde⟩ | hdiv
  · have hD : ∀ᶠ n in U, MixedFourRanks (S n) n (x n) (T n) (V n) d := by
      filter_upwards [he, hde] with n hn h
      rwa [← h]
    obtain ⟨_, hn, hn3, hddata⟩ := (hS.and (h3.and hD)).exists
    have hpos := hddata.2.2.1
    have h7 := seven_le_of_not_dvd_sixty hpos fun h => hddata.2.1 (h.trans hn.1)
    have hcop : Nat.Coprime 3 d := Nat.prime_three.coprime_iff_not_dvd.mpr
      fun h => hn3 (h.trans hddata.1)
    let : NeZero d := ⟨hpos.ne'⟩
    let K₀ := fun n => (mixedLabels (S n) (x n) (V n) d).card
    let K₁ := fun n => (mixedLabels (S n) (x n) (T n) d).card
    have hbound (F : ℕ → ℕ) : ∀ᶠ n in U, (mixedLabels (S n) (x n) (F n) d).card ≤ d :=
      Eventually.of_forall fun n => by
        simpa [ZMod.card] using Finset.card_le_univ (mixedLabels (S n) (x n) (F n) d)
    obtain ⟨k₀, _, hk₀⟩ := Shared.boundedEventuallyConst U K₀ d (hbound V)
    obtain ⟨k₁, _, hk₁⟩ := Shared.boundedEventuallyConst U K₁ d (hbound T)
    have hrank : 3 * k₀ + k₁ ≤ d + 2 := by
      obtain ⟨n, hn, hn₀, hn₁⟩ := (hD.and (hk₀.and hk₁)).exists
      have hr := hn.2.2.2.2.1
      change 3 * K₀ n + K₁ n ≤ d + 2 at hr
      rwa [hn₀, hn₁] at hr
    have htop : windowMass P a s * (d : ℝ) ≤ a * k₀ := by
      apply le_of_tendsto_of_tendsto (hVm.mul tendsto_const_nhds) (hx.tendsto.mul tendsto_const_nhds)
      filter_upwards [hD, hk₀] with n hn hn₀
      have hr := hn.2.2.2.2.2.1
      change (rowResidues (S n) (x n) (V n)).card * d ≤ K₀ n * x n at hr
      rw [hn₀, Nat.mul_comm k₀] at hr
      simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right
        (by exact_mod_cast hr : ((rowResidues (S n) (x n) (V n)).card : ℝ) * d ≤ x n * k₀)
        (Nat.cast_nonneg n)
    have hlow : 3 * (d : ℝ) * P t ≤ (t - a) * k₁ + 0 := by
      apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hm)
        (((hT.sub hx.tendsto).mul tendsto_const_nhds).add (herror (k₁ * (3 * (d : ℝ)))))
      filter_upwards [hD, hk₁, hclass, hxT] with n hn hn₁ hc hxt
      have hr := prefix_card_three_mixed hpos hn.1 hcop r (hsite n) hc
      change _ ≤ K₁ n * _ at hr
      rw [hn₁] at hr
      have hr' : ((3 * d * semigroupPrefixCard (S n) (T n) : ℕ) : ℝ) ≤
          ((k₁ * (T n - x n + 3 * d) : ℕ) : ℝ) := Nat.cast_le.mpr hr
      push_cast [Nat.cast_sub hxt] at hr'
      have hscaled := div_le_div_of_nonneg_right hr' (Nat.cast_nonneg n)
      convert hscaled using 1 <;> ring
    have h' : (t - a) * k₁ ≤ a * k₁ := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      dsimp [s, t]
      linarith
    have hrank' : 3 * (k₀ : ℝ) + k₁ ≤ (d : ℝ) + 2 := by exact_mod_cast hrank
    have h7' : (7 : ℝ) ≤ d := by exact_mod_cast h7
    have hd' : (0 : ℝ) < d := by exact_mod_cast hpos
    have hm' : 3 * (d : ℝ) * P s ≤ a * ((d : ℝ) + 2) := by
      unfold windowMass at htop
      change (P s - P t) * d ≤ a * k₀ at htop
      have ht' := mul_le_mul_of_nonneg_left hrank' (by linarith : 0 ≤ a)
      linarith
    have hc : a * ((d : ℝ) + 2) ≤ (3 * (d : ℝ)) * (3 / 56) := by
      have h := mul_le_mul_of_nonneg_right ha₁ (by positivity : 0 ≤ ((d : ℝ) + 2))
      linarith
    exact le_of_mul_le_mul_left (hm'.trans hc) (by positivity)
  · have hmix := mixed_diverging_le hx.tendsto hVm hTm hdiv he
    have hlow : 3 * P t ≤ (t - a) + 0 := by
      apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hm)
        ((hT.sub hx.tendsto).add (herror 3))
      filter_upwards [hclass, hxT] with n hc hxt
      have hf := prefix_card_three r (hsite n) hc
      have hf' : ((3 * semigroupPrefixCard (S n) (T n) : ℕ) : ℝ) ≤
          ((T n - x n + 3 : ℕ) : ℝ) := Nat.cast_le.mpr hf
      push_cast [Nat.cast_sub hxt] at hf'
      have hscaled := div_le_div_of_nonneg_right hf' (Nat.cast_nonneg n)
      convert hscaled using 1 <;> ring
    unfold windowMass at hmix
    change 3 * (P s - P t) + P t ≤ a at hmix
    dsimp [s, t] at hlow ⊢
    linarith

/-- The high minimum range at cutoff two sevenths. -/
theorem p8_high_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 3 / 28 ≤ a) (hhi : a ≤ 1 / 8) : P (2 / 7) ≤ 3 / 56 := by
  by_contra! hm
  have htop := p8_topWindow_le hP hS hlo hhi
  unfold windowMass at htop
  have hp : 1 / 56 < P (2 / 7 - a) := by linarith
  obtain ⟨D⟩ := exists_prefixDonor hP (t := 2 / 7 - a) (by linarith) (by linarith)
  have hb := D.b_le
  have hspan := D.span
  have ha : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha
  have h60 := hS.mono fun _ hn => hn.1
  have hprod : D.d * D.k ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast (show 4 ≤ D.d * D.k by omega)
    have h'' := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ P (2 / 7 - a))
    linarith
  have hd_pos := D.d_pos
  have hk_pos := D.k_pos
  have hd_le := (Nat.le_mul_of_pos_right _ hk_pos).trans hprod
  have hk_le := (Nat.le_mul_of_pos_left _ hd_pos).trans hprod
  interval_cases hd : D.d <;> interval_cases hk : D.k
  · apply D.no_padded hP (h := 7) (by omega) hx
      (p8_lattice D (by simp [hd]) (by simp [hd]) h60) (by simp [hd])
    norm_num [PrefixDonor.left, PrefixDonor.right, hd, hk]
    norm_num [hd, hk] at hspan
    exact ⟨by linarith, by linarith⟩
  · apply D.no_padded hP (h := 7) (by omega) hx
      (p8_lattice D (by simp [hd]) (by simp [hd]) h60) (by simp [hd])
    norm_num [PrefixDonor.left, PrefixDonor.right, hd, hk]
    norm_num [hd, hk] at hspan
    exact ⟨by linarith, by linarith⟩
  · apply D.no_straddle_of_dvd hP (h := 7) (by omega) (by simp [hd]) (by simp [hd])
    norm_num [PrefixDonor.left, PrefixDonor.right, hd, hk]
    norm_num [hd, hk] at hspan
    exact ⟨by linarith, by linarith⟩
  · have hy : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
      refine ⟨hx.mem.mono (fun n hn => ?_), ?_, by positivity⟩
      · simpa using (S n).nsmul_mem hn 2
      · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using
          (tendsto_const_nhds.mul hx.tendsto : Tendsto
            (fun n => 2 * ((leastPositive (S n) : ℝ) / n)) U (𝓝 (2 * a)))
    apply D.no_padded hP (h := 8) (by omega) hy
      (p8_lattice D (by simp [hd]) (by simp [hd]) h60) (by simp [hd])
    norm_num [PrefixDonor.left, PrefixDonor.right, hd, hk]
    norm_num [hd, hk] at hspan
    exact ⟨by linarith, by linarith⟩
  · omega
  · omega
  · rcases U.em (fun n => 3 ∣ leastPositive (S n)) with hdiv | hnot
    · apply D.no_padded hP (h := 6) (by omega) hx
        (p8_lattice D (by simp [hd]) (by simp [hd]) h60) (by simpa [hd] using hdiv)
      norm_num [PrefixDonor.left, PrefixDonor.right, hd, hk]
      norm_num [hd, hk] at hspan
      exact ⟨by linarith, by linarith⟩
    · exact hm.not_ge (p8_mixed_step_three hP hS hlo hhi D (by linarith) hd hnot)
  · omega
  · omega

end Erdos361.A10
