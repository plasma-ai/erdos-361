module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
public import Erdos361.UpperBound.Rows.T7.DenseWord
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.Rows.Row6.O1Gap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical rows for a step-one O2 donor

The actual Lev block is full, and its reflected pullbacks contain no members. A positive
parameter-one donor supplies a strict `3/8` density witness before its top. The dense-word
bound applies to both lengths of word in the parameter-one certificates. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- The interval of a step-one Lev block has full limiting site density. -/
theorem o2_unit_fill (hP : StandingProfile U S P a) (D : A10.PrefixDonor U S P a t)
    (hd : D.d = 1) {h : ℕ} (hh : 2 * D.k ≤ h) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hL : D.left h ≤ u) (hR : v ≤ D.right h) : P u - P v ≤ -(v - u) := by
  by_contra! hexcess
  have huv' : u < v := lt_of_le_of_ne huv (fun he => by rw [he] at hexcess; linarith)
  let ε := min ((v - u) / 3) ((v - u - (P v - P u)) / 3)
  have hε₀ : 0 < ε := lt_min (by linarith) (by linarith)
  have hε₁ : ε ≤ (v - u) / 3 := min_le_left _ _
  have hε₂ : ε ≤ (v - u - (P v - P u)) / 3 := min_le_right _ _
  have : Subsingleton (ZMod D.d) := by rw [hd]; infer_instance
  have h := profile_eq_add_of_filled hP.toIsProfile (s := u + ε) (σ := v - ε)
    (by linarith) (by linarith) (D.lower_limit h) (D.upper_limit h)
    (hL.trans_lt (lt_add_of_pos_right u hε₀)) ((sub_lt_self v hε₀).trans_le hR) (by
      filter_upwards [D.contains h hh] with n hn
      intro z h₁ h₂
      exact hn z (Subsingleton.elim _ _) (by exact_mod_cast h₁) h₂)
  have h₁ := profile_monotone hP.toIsProfile (show u ≤ u + ε by linarith)
  have h₂ := profile_monotone hP.toIsProfile (show v - ε ≤ v by linarith)
  linarith

/-- The pullback of the reflected interior of a step-one donor block has no mass. -/
theorem o2_unit_empty (hP : StandingProfile U S P a) (D : A10.PrefixDonor U S P a t)
    (hd : D.d = 1) {h j : ℕ} (hh : 2 * D.k ≤ h) (hj : 0 < j) {u v : ℝ}
    (huv : u ≤ v) (hL : (1 - D.right h) / j ≤ u) (hR : v ≤ (1 - D.left h) / j) :
    P v - P u ≤ 0 := by
  have : Subsingleton (ZMod D.d) := by rw [hd]; infer_instance
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hvac := forbiddenInterval_of_limitFree hP.le_atTop (L := u) (R := v) (fun ξ hξ₁ hξ₂ => by
    intro z hz hlim
    have hleft : D.left h < 1 - j * ξ := by
      have h := (lt_div_iff₀ hj').mp (hξ₂.trans_le hR)
      linarith
    have hright : 1 - j * ξ < D.right h := by
      have h := (div_lt_iff₀ hj').mp (hL.trans_lt hξ₁)
      linarith
    have hmul : Tendsto (fun n => ((j * z n : ℕ) : ℝ) / n) U (𝓝 ((j : ℝ) * ξ)) := by
      simpa only [Nat.cast_mul, mul_div_assoc] using hlim.const_mul (j : ℝ)
    have hcomp := (tendsto_natCast_div_self hP.le_atTop).sub hmul
    have hhit : ∀ᶠ n in U, n ∈ S n := by
      filter_upwards [(D.lower_limit h).eventually_lt hcomp hleft, hcomp.eventually_lt (D.upper_limit h) hright,
        D.contains h hh, hz, hP.le_atTop (eventually_gt_atTop 0)] with n hnL hnR hnD hnS hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← sub_div, div_lt_div_iff_of_pos_right hn'] at hnL hnR
      have hzn : j * z n ≤ n := by
        exact_mod_cast (show ((j * z n : ℕ) : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) (D.lower h n)])
      have hzL : D.lower h n ≤ n - j * z n := by
        exact_mod_cast (show (D.lower h n : ℝ) ≤ ((n - j * z n : ℕ) : ℝ) by
          rw [Nat.cast_sub hzn]; linarith)
      have hzR : ((n - j * z n : ℕ) : ℝ) ≤ D.upper h n := by rw [Nat.cast_sub hzn]; linarith
      have hpad := hnD _ (Subsingleton.elim _ _) hzL hzR
      have hsum := (S n).add_mem hpad (by simpa only [smul_eq_mul] using (S n).nsmul_mem hnS j)
      rwa [Nat.sub_add_cancel hzn] at hsum
    obtain ⟨n, hn, hm⟩ := (hP.omits.and hhit).exists
    exact hn hm)
  exact sub_nonpos.mpr (profile_le_of_forbidden hP.toIsProfile huv hvac)

/-- A positive step-one donor of parameter one supplies a dense interval below its top. -/
theorem o2_unit_dense (hP : StandingProfile U S P a) (D : O2Donor U S P a) (ha : 0 < a)
    (hd : D.d = 1) (hk : D.k = 1) (hp : 0 < P (37 / 84 - 3 * a)) :
    T7.DenseBelow P (3 / 8) D.b := by
  rcases T7.slopeUpTo_or_denseBelow hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 3 / 8) D.b with h | h
  · have h' := h a D.b ha.le D.b_ge le_rfl
    have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
    have hspan := D.span_hi
    rw [← D.mass_eq, hzero, sub_zero] at h'
    rw [hd, hk] at hspan
    norm_num at hspan
    linarith
  · exact h

/-- A three-slot word whose cutoffs reach the positive donor top. -/
theorem o2_unit_word_three (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 0 < a) {b u v w : ℝ} (hD : T7.DenseBelow P (3 / 8) b) (hb : 0 ≤ b)
    (hu : b ≤ u) (hv : b ≤ v) (hw : b ≤ w) (hbud : u + v + w ≤ 1 + a) :
    windowMass P a u + windowMass P a v + windowMass P a w ≤ a := by
  have h := T7.denseWord_le hP h420 (leastPositive_actualPeriod hP ha)
    (Or.inl ⟨rfl, rfl⟩) hD ![u, v, w]
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by simpa [Fin.sum_univ_three] using hbud)
    (by
      rw [Fin.sum_univ_three]
      change 3 ≤ (if b ≤ u then 1 else 0) + (if b ≤ v then 1 else 0) + (if b ≤ w then 1 else 0)
      simp [hu, hv, hw])
  simpa [Fin.sum_univ_three] using h

/-- A four-slot word with three cutoffs reaching the positive donor top. -/
theorem o2_unit_word_four (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 0 < a) {b u v w x : ℝ} (hD : T7.DenseBelow P (3 / 8) b) (hb : 0 ≤ b)
    (hu : b ≤ u) (hv : b ≤ v) (hw : b ≤ w) (hx : 0 ≤ x) (hbud : u + v + w + x ≤ 1 + a) :
    windowMass P a u + windowMass P a v + windowMass P a w + windowMass P a x ≤ a := by
  have h := T7.denseWord_le hP h420 (leastPositive_actualPeriod hP ha)
    (Or.inl ⟨rfl, rfl⟩) hD ![u, v, w, x]
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by simpa [Fin.sum_univ_four] using hbud)
    (by
      rw [Fin.sum_univ_four]
      change 3 ≤ (if b ≤ u then 1 else 0) + (if b ≤ v then 1 else 0) +
        (if b ≤ w then 1 else 0) + (if b ≤ x then 1 else 0)
      simpa only [ite_eq_left hu, ite_eq_left hv, ite_eq_left hw] using
        Nat.le_add_right 3 (if b ≤ x then 1 else 0))
  simpa [Fin.sum_univ_four] using h

/-- The profile rows used by the seven parameter-one cells. -/
structure O2UnitRows (P : ℝ → ℝ) (a p w : ℝ) : Prop where
  monotone : ∀ u v : ℝ, u ≤ v → P u - P v ≤ 0
  site : ∀ u v : ℝ, u ≤ v → P v - P u ≤ v - u
  donor : ∀ u : ℝ, a + w ≤ u → u ≤ 37 / 84 - 3 * a → P u = p
  empty : ∀ (h j : ℕ) (u v : ℝ), 2 ≤ h → 0 < j → u ≤ v →
    (1 - (h * a + (h - 2) * w + 2 * p)) / j ≤ u →
    v ≤ (1 - (h * a + 2 * w - 2 * p)) / j → P v - P u ≤ 0
  full : ∀ (h : ℕ) (u v : ℝ), 2 ≤ h → 0 ≤ u → u ≤ v →
    h * a + 2 * w - 2 * p ≤ u → v ≤ h * a + (h - 2) * w + 2 * p → P u - P v ≤ -(v - u)
  three : ∀ u v z : ℝ, a + w ≤ u → a + w ≤ v → a + w ≤ z → u + v + z ≤ 1 + a →
    windowMass P a u + windowMass P a v + windowMass P a z ≤ a
  four : ∀ u v z x : ℝ, a + w ≤ u → a + w ≤ v → a + w ≤ z → 0 ≤ x → u + v + z + x ≤ 1 + a →
    windowMass P a u + windowMass P a v + windowMass P a z + windowMass P a x ≤ a

/-- The rows hold for the actual donor of type `(1,1)`. -/
theorem o2_unit_rows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : 0 < a) (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 1)
    (hp : 0 < P (37 / 84 - 3 * a)) : O2UnitRows P a (P (37 / 84 - 3 * a)) (D.b - a) := by
  have htop : a + (D.b - a) = D.b := by ring
  have hdense := o2_unit_dense hP D ha hd hk hp
  have hL (h : ℕ) : D.toPrefixDonor.left h = h * a + 2 * (D.b - a) - 2 * P (37 / 84 - 3 * a) := by
    have hd' : D.toPrefixDonor.d = 1 := hd
    have hk' : D.toPrefixDonor.k = 1 := hk
    norm_num [A10.PrefixDonor.left, hd', hk']
  have hR (h : ℕ) : D.toPrefixDonor.right h = h * a + (h - 2) * (D.b - a) + 2 * P (37 / 84 - 3 * a) := by
    have hd' : D.toPrefixDonor.d = 1 := hd
    have hk' : D.toPrefixDonor.k = 1 := hk
    norm_num [A10.PrefixDonor.right, hd', hk']
  have hh' (h : ℕ) (hh : 2 ≤ h) : 2 * D.toPrefixDonor.k ≤ h := by
    have hk' : D.toPrefixDonor.k = 1 := hk
    simpa only [hk', mul_one] using hh
  refine ⟨fun u v huv => sub_nonpos.mpr (profile_monotone hP.toIsProfile huv),
    fun u v huv => profile_sub_le hP.toIsProfile huv, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu hu'
    rw [htop] at hu
    exact le_antisymm (profile_monotone hP.toIsProfile hu') (D.mass_eq.le.trans
      (profile_monotone hP.toIsProfile hu))
  · intro h j u v hh hj huv hu hv
    exact o2_unit_empty hP D.toPrefixDonor hd (hh' h hh) hj huv (by simpa only [hR h] using hu)
      (by simpa only [hL h] using hv)
  · intro h u v hh hu huv hu' hv
    exact o2_unit_fill hP D.toPrefixDonor hd (hh' h hh) hu huv (by simpa only [hL h] using hu')
      (by simpa only [hR h] using hv)
  · intro u v z hu hv hz hbud
    rw [htop] at hu hv hz
    exact o2_unit_word_three hP h420 ha hdense (ha.le.trans D.b_ge) hu hv hz hbud
  · intro u v z x hu hv hz hx hbud
    rw [htop] at hu hv hz
    exact o2_unit_word_four hP h420 ha hdense (ha.le.trans D.b_ge) hu hv hz hx hbud

end Erdos361.Row6
