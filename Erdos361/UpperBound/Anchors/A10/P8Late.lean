module

public import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.Certificates.A10.P8Late.Data
import Erdos361.UpperBound.Anchors.A10.P8LateGeometry
import Erdos361.UpperBound.Anchors.A10.P8Sample
import Erdos361.UpperBound.Shared.Hits
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The late translated donor at cutoff two sevenths -/

@[expose] public section

open Filter Topology

namespace Erdos361.A10

open Shared

private theorem profile_charge {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) (u v : ℝ) : max 0 (P v - P u) ≤ max 0 (v - u) := by
  rcases le_total u v with h | h
  · exact max_le_max (le_refl _) (profile_sub_le hP h)
  · rw [max_eq_left (sub_nonpos.mpr (profile_monotone hP h)), max_eq_left (sub_nonpos.mpr h)]

/-- Reflection of a nonempty unit-step Lev interval removes the profile mass between its
complementary endpoints. -/
private theorem reflectedDonor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (D : PrefixDonor U S P a t) (hP : StandingProfile U S P a)
    (hd : D.d = 1) {h : ℕ} (hh : 2 * D.k ≤ h) (hwidth : D.left h < D.right h) :
    P (1 - D.right h) = P (1 - D.left h) := by
  let L : ℝ := 1 - D.right h
  let H : ℝ := 1 - D.left h
  have hLH : L < H := by dsimp [L, H]; linarith
  have hexclude := (Shared.exclusion U S P L H hP.toIsProfile hP.omits (by
    intro z ζ hL hH hz htend
    have hdiff : Tendsto (fun n => 1 - (z n : ℝ) / n) U (𝓝 (1 - ζ)) :=
      tendsto_const_nhds.sub htend
    have hbefore := (D.lower_limit h).eventually_lt hdiff (by
      change D.left h < 1 - ζ
      dsimp [H] at hH
      linarith)
    have hafter := hdiff.eventually_lt (D.upper_limit h) (by
      change 1 - ζ < D.right h
      dsimp [L] at hL
      linarith)
    filter_upwards [hz, hbefore, hafter, D.contains h hh, hP.le_atTop (eventually_gt_atTop 0)]
      with n hz hbefore hafter hmember hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show 1 - (z n : ℝ) / n = ((n : ℝ) - z n) / n by rw [sub_div, div_self hn'.ne']]
      at hbefore hafter
    have hlo := (div_lt_div_iff_of_pos_right hn').mp hbefore
    have hhi := (div_lt_div_iff_of_pos_right hn').mp hafter
    have hzn : z n ≤ n := by
      have : (0 : ℝ) ≤ D.lower h n := Nat.cast_nonneg _
      exact_mod_cast (show (z n : ℝ) ≤ n by linarith)
    have hq : ((n - z n : ℕ) : ℝ) = (n : ℝ) - z n := Nat.cast_sub hzn
    have hzero (k : ℕ) : (k : ZMod D.d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hd.symm ▸ one_dvd k)
    have hhclass : ((n - z n : ℕ) : ZMod D.d) = h * D.r := by
      simp only [hzero, zero_mul]
    have hhit := hmember (n - z n) hhclass
      (by exact_mod_cast (show (D.lower h n : ℝ) ≤ (n - z n : ℕ) by rw [hq]; exact hlo.le))
      (by rw [hq]; exact hhi.le)
    simpa [Nat.add_sub_of_le hzn] using (S n).add_mem hz hhit)).2
  let mid := (L + H) / 2
  have hmL : L < mid := by dsimp [mid]; linarith
  have hmH : mid < H := by dsimp [mid]; linarith
  have hconst : Set.EqOn P (fun _ => P mid) (Set.Ioo L H) :=
    fun z hz => hexclude z mid hz.1 hz.2 hmL hmH
  have hcont := (profileMonotoneLipschitz U S P hP.toIsProfile).2.1.continuous
  have hclosed := hconst.closure hcont continuous_const
  rw [closure_Ioo (ne_of_lt hLH)] at hclosed
  exact (hclosed (show L ∈ Set.Icc L H from ⟨le_rfl, hLH.le⟩)).trans
    (hclosed (show H ∈ Set.Icc L H from ⟨hLH.le, le_rfl⟩)).symm

private theorem late_envelope {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (D : PrefixDonor U S P a (2 / 7 - 2 * a)) (hp : 0 < P (2 / 7 - 2 * a))
    (hd : D.d = 1) (hk : D.k = 1) :
    P (2 / 7) ≤
      P (2 / 7 - 2 * a) + max 0 (1 - 2 / 7 - 7 * D.b - 2 * P (2 / 7 - 2 * a)) +
      max 0 (max (5 * a - 4 * D.b - 4 * P (2 / 7 - 2 * a))
        (max (2 / 7 - 1 + 6 * a + 2 * D.b - 2 * P (2 / 7 - 2 * a))
          (max (-3 / 2 + 25 / 2 * a + 4 * D.b - 4 * P (2 / 7 - 2 * a))
            (1 / 2 + 2 / 7 - 3 / 2 * a - 6 * D.b - 2 * P (2 / 7 - 2 * a))))) := by
  let s : ℝ := 2 / 7
  let t := s - 2 * a
  let l := P t
  let b := D.b
  change P s ≤ l + max 0 (1 - s - 7 * b - 2 * l) + _
  let A := 1 - (2 * a + 7 * b + 2 * l)
  let B := 1 - (7 * a + 2 * b - 2 * l)
  let C := 1 - (2 * a + 6 * b + 2 * l)
  let E := 1 - (6 * a + 2 * b - 2 * l)
  have hAB : P A = P B := by
    convert reflectedDonor D hP hd (h := 9) (by omega) (by
      norm_num [PrefixDonor.left, PrefixDonor.right, hd, hk]
      have h := D.span
      norm_num [hd, hk] at h
      linarith) using 2 <;>
      norm_num [A, B, s, t, l, b, PrefixDonor.left, PrefixDonor.right, hd, hk] <;> ring
  have hCE : P C = P E := by
    convert reflectedDonor D hP hd (h := 8) (by omega) (by
      norm_num [PrefixDonor.left, PrefixDonor.right, hd, hk]
      have h := D.span
      norm_num [hd, hk] at h
      linarith) using 2 <;>
      norm_num [C, E, s, t, l, b, PrefixDonor.left, PrefixDonor.right, hd, hk] <;> ring
  have hD : P A - P t ≤ max 0 (1 - s - 7 * b - 2 * l) := by
    have hp := profile_charge hP.toIsProfile t A
    rw [show A - t = 1 - s - 7 * b - 2 * l by dsimp [A, t]; ring] at hp
    exact (le_max_right _ _).trans hp
  let V := max 0 (max (5 * a - 4 * b - 4 * l) (max (s - 1 + 6 * a + 2 * b - 2 * l)
    (max (-3 / 2 + 25 / 2 * a + 4 * b - 4 * l) (1 / 2 + s - 3 / 2 * a - 6 * b - 2 * l))))
  have hm : P C - P B ≤ V := by
    have h := profile_charge hP.toIsProfile B C
    rw [show C - B = 5 * a - 4 * b - 4 * l by dsimp [B, C]; ring] at h
    exact (le_max_right _ _).trans (h.trans (max_le_max (le_refl _) (le_max_left _ _)))
  have hu : P s - P E ≤ V := by
    have h := profile_charge hP.toIsProfile E s
    rw [show s - E = s - 1 + 6 * a + 2 * b - 2 * l by dsimp [E]; ring] at h
    exact (le_max_right _ _).trans (h.trans
      (max_le_max (le_refl _) ((le_max_left _ _).trans (le_max_right _ _))))
  have hbands : (P C - P B) + (P s - P E) ≤ V := by
    by_cases hmid : P B < P C
    · by_cases hhigh : P E < P s
      · have h := bandPair_le_radius hP ha hmid hhigh
        apply h.trans
        rw [show (1 - a) / 2 - (B + E) = -3 / 2 + 25 / 2 * a + 4 * b - 4 * l by
          dsimp [B, E]; ring,
          show C + s - (1 - a) / 2 = 1 / 2 + s - 3 / 2 * a - 6 * b - 2 * l by
            dsimp [C]; ring]
        exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · linarith
    · linarith
  change P s ≤ l + max 0 (1 - s - 7 * b - 2 * l) + V
  dsimp [l] at *
  linarith

/-- The late donor closes the minimum interval between the projected mesh and the site bound. -/
theorem p8_late_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 27 / 308 ≤ a) (hhi : a ≤ 13 / 140) : P (2 / 7) ≤ 3 / 56 := by
  by_contra! hexcess
  have hsamp := p8_sample_cap hP hS (by linarith) (by linarith) hexcess
  unfold windowMass at hsamp
  rw [show 2 / 7 - a - a = (2 / 7 : ℝ) - 2 * a by ring] at hsamp
  let t : ℝ := 2 / 7 - 2 * a
  have hl : 3 / 56 - a / 2 < P t := by dsimp [t]; linarith
  have hp : 0 < P t := by linarith
  obtain ⟨D⟩ := exists_prefixDonor hP (t := t) (by dsimp [t]; linarith) hp
  have hb := D.b_le
  have hspan := D.span
  have hprod : D.d * D.k ≤ 2 := by
    by_contra! hn
    have hn' : (3 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast (show 3 ≤ D.d * D.k by omega)
    have hw := mul_le_mul_of_nonneg_right hn' hp.le
    dsimp [t] at hb
    linarith
  have hd_le : D.d ≤ 2 := (Nat.le_mul_of_pos_right _ D.k_pos).trans hprod
  have hk_le : D.k ≤ 2 := (Nat.le_mul_of_pos_left _ D.d_pos).trans hprod
  have hd_pos := D.d_pos
  have hk_pos := D.k_pos
  have hdvd (d : ℕ) (hd : d ∣ 60) : ∀ᶠ n in U, d ∣ n := hS.mono fun _ hn => hd.trans hn.1
  interval_cases hd : D.d <;> interval_cases hk : D.k
  · have hL : D.left 10 < 1 := by
      norm_num [PrefixDonor.left, hd, hk]
      dsimp [t] at hb
      linarith
    have hR : 1 < D.right 11 := by
      norm_num [PrefixDonor.right, hd, hk]
      norm_num [hd, hk] at hspan
      linarith
    have hU10 : D.right 10 ≤ 1 := by
      by_contra! h
      exact D.no_straddle_of_dvd hP (h := 10) (by omega) (by simp [hd]) (hdvd _ (by simp [hd]))
        ⟨hL, h⟩
    have hL11 : 1 ≤ D.left 11 := by
      by_contra! h
      exact D.no_straddle_of_dvd hP (h := 11) (by omega) (by simp [hd]) (hdvd _ (by simp [hd]))
        ⟨h, hR⟩
    norm_num [PrefixDonor.right, hd, hk] at hU10
    norm_num [PrefixDonor.left, hd, hk] at hL11
    have hrow := Certificates.A10.P8Late.rowsHold hlo hhi hl.le
      (by norm_num [hd, hk] at hspan; linarith : a + P t ≤ D.b) hb (by linarith) (by linarith)
    have hcap := Certificates.A10.P8Late.envelope_le Certificates.A10.P8Late.data_ok hrow
    have hmass := late_envelope hP (by linarith) D hp hd hk
    change P (2 / 7) ≤ _ at hmass
    linarith
  · have h := D.no_straddle_of_dvd hP (h := 10) (by omega) (by simp [hd]) (hdvd _ (by simp [hd]))
    apply h
    norm_num [PrefixDonor.left, PrefixDonor.right, hd, hk]
    norm_num [hd, hk] at hspan
    dsimp [t] at hb
    exact ⟨by linarith, by linarith⟩
  · have h := D.no_straddle_of_dvd hP (h := 10) (by omega) (by simp [hd]) (hdvd _ (by simp [hd]))
    apply h
    norm_num [PrefixDonor.left, PrefixDonor.right, hd, hk]
    norm_num [hd, hk] at hspan
    dsimp [t] at hb
    exact ⟨by linarith, by linarith⟩
  · omega

end Erdos361.A10
