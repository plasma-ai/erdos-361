module

public import Erdos361.UpperBound.Rows.Row6.O1
import Erdos361.Certificates.Row6O1.Interval0
import Erdos361.Certificates.Row6O1.Interval1
import Erdos361.Certificates.Row6O1.Interval2
import Erdos361.Certificates.Row6O1.Interval3
import Erdos361.UpperBound.Rows.Row6.O1Donor
import Erdos361.UpperBound.Rows.Row6.O1Eight
import Erdos361.UpperBound.Rows.Row6.O1GapRows
import Erdos361.UpperBound.Rows.Row6.O1Growth
import Erdos361.UpperBound.Rows.Row6.O1GrowthDouble
import Erdos361.UpperBound.Rows.Row6.O1Small
import Erdos361.UpperBound.Rows.Row6.O1Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The O1 range of Row 6

Under excess, the saturated index-4 case is excluded by `o1_noSat`. The remaining cases split
by donor mass, difference step and Lev product. The small, wide and eight cases use their own
checked bounds. For a low-product donor, its actual Lev blocks give a checked type. Its empty
certificate is impossible, and its nonempty certificate bounds the profile by `3/28`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

open Certificates Certificates.Row6O1 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The rows used in nonempty low-product cases. -/
private def levRow (d k : ℕ) : Row → Bool
  | .site .. | .zero .. | .pos .. | .translate .. | .reflect .. | .sumgrowth .. | .sumreflect ..
  | .density .. | .wmon .. | .pair .. | .T4 .. | .pure .. | .soft .. | .g31 .. => true
  | .gap _ _ kind K j p m i => decide ((kind, K, j, p, m, i) ∈ o1GapTypes)
  | .growth m h => decide (m = h ∧ ((h = 2 ∧ 2 ≤ k) ∨ (h = 3 ∧ d = 1 ∧ 4 ≤ k)))
  | _ => false

/-- Empty polytopes do not use the profile rows. -/
private def acceptsLevRows (c : Case) : Bool :=
  match c.kind with
  | .lev d k _ _ => c.rows.all (fun r => levRow d k r.2)
  | _ => true

/-- The actual donor step controls the mass of each interval within the donor prefix. -/
private theorem o1_density_lev (hP : StandingProfile U S P a) (ha : 0 < a) (D : O1Donor U S P a)
    {u v : Pt} {g t : ℕ} (hg : ∀ f ∈ (Row.density u v).gates, 0 ≤ f.real a) :
    (Row.density u v).Holds P a (Kind.lev D.d D.k g t).prm := by
  simp [Row.gates] at hg
  have huv : u.real a ≤ v.real a := by linarith [hg.2.2]
  have hdens := o1_donor_density hP ha.le D (by linarith [hg.1]) huv (by linarith [hg.2.1])
  have hd : (0 : ℝ) < D.d := Nat.cast_pos.mpr D.d_pos
  have h : P (v.real a) - P (u.real a) ≤ (v.real a - u.real a) / (D.d : ℝ) := by
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    exact hdens
  simp [Kind.prm, Row.Holds, Row.terms, Row.cost, termsReal, costReal,
    Cert8A.val_frac 1 D.d_pos, div_eq_inv_mul]
  rw [div_eq_inv_mul] at h
  linarith only [h]

/-- Two copies give the exact growth weight for Lev parameter at least two. -/
private theorem o1_growth_two_row (hP : StandingProfile U S P a) (D : O1Donor U S P a)
    (hk : 2 ≤ D.k) {g t : ℕ} : (Row.growth 2 2).Holds P a (Kind.lev D.d D.k g t).prm := by
  have h := o1_growth_two hP D hk
  have hw : wgt D.k 2 = 3 := by
    rw [wgt, show List.range 2 = [0, 1] by decide]
    simp [min_eq_left hk, min_eq_left (show 1 ≤ D.k by omega)]
  norm_num [Kind.prm, Row.Holds, Row.terms, Row.cost, termsReal, costReal, SQ.val_ofNat, hw]
  rw [show 2 * a + 2 * (37 / 84 - 5 * a) = 2 * (37 / 84 - 4 * a) by ring]
  linarith only [h]

/-- Three copies give the exact growth weight for step one and Lev parameter at least four. -/
private theorem o1_growth_three_row (hP : StandingProfile U S P a) (D : O1Donor U S P a)
    (hd : D.d = 1) (hk : 4 ≤ D.k) {g t : ℕ} :
    (Row.growth 3 3).Holds P a (Kind.lev D.d D.k g t).prm := by
  have hspan := D.span_lo
  rw [hd, Nat.cast_one, one_mul] at hspan
  have hk' : (4 : ℝ) ≤ D.k := by exact_mod_cast hk
  have hwide : 3 * P (37 / 84 - 4 * a) < D.b - a :=
    (mul_lt_mul_of_pos_right (by linarith : (3 : ℝ) < D.k) D.mass_pos).trans_le hspan
  have hmass := hP.tendsto (37 / 84 - 4 * a)
  have hmass' : Tendsto (fun n => ((o1DonorMembers S a n).card : ℝ) / n) U
      (𝓝 (P (37 / 84 - 4 * a))) := by simpa [o1DonorMembers, card_prefixMembers, prefixDensity] using hmass
  have h := o1_growth_stepOne_of_width hP D.mass_pos D.b_le hwide hmass' D.top_limit (by
    filter_upwards [D.members, D.type_const] with n hn hT
    exact ⟨fun z hz => (mem_prefixMembers.mp hz).2, hn.1, hn.2.1, hn.2.2, hT.1.trans hd⟩)
    (Or.inr rfl : (3 : ℕ) = 2 ∨ 3 = 3)
  have hw : wgt D.k 3 = 6 := by
    rw [wgt, show List.range 3 = [0, 1, 2] by decide]
    simp [min_eq_left (show 1 ≤ D.k by omega), min_eq_left (show 2 ≤ D.k by omega),
      min_eq_left (show 3 ≤ D.k by omega)]
  norm_num [Kind.prm, Row.Holds, Row.terms, Row.cost, termsReal, costReal, SQ.val_ofNat, hw] at h ⊢
  rw [show 3 * a + 3 * (37 / 84 - 5 * a) = 3 * (37 / 84 - 4 * a) by ring]
  linarith only [h]

/-- The physical constraints of a donor whose type has been selected from a checked interval. -/
private theorem o1_lev_cons (D : O1Donor U S P a) {c : Case} {g t : ℕ}
    (hkind : c.kind = .lev D.d D.k g t ∨ c.kind = .empty D.d D.k g t)
    (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val) (hp : (c.p0.val : ℝ) ≤ P (37 / 84 - 4 * a))
    (hlev : ∀ r ∈ levCons D.d D.k g t, 0 ≤ r.real a (P (37 / 84 - 4 * a)) (D.b - a)) :
    ∀ r ∈ c.kind.cons c.lo c.hi c.p0, 0 ≤ r.real a (P (37 / 84 - 4 * a)) (D.b - a) := by
  intro r hr
  rcases hkind with h | h <;> rw [h] at hr <;>
    simp only [Kind.cons, List.cons_append, List.nil_append, List.mem_cons] at hr <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
  all_goals first
    | exact hlev r hr
    | (simp [Aff3.real, con, SQ.val_ofNQ, SQ.val_ofNat, SQ.val_negate]
       linarith [D.mass_pos, D.b_le, D.span_lo, D.span_hi])

/-- The branch corresponding to an existing donor is selected from its checked interval. -/
private theorem o1_lev_interval (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49)
    (D : O1Donor U S P a) (hdk : D.d * D.k ≤ 7) {lo hi p0 : NQ} {small eight : Case}
    {levs : List Case} (hiv : intervalOK lo hi p0 small eight levs = true)
    (hrows : levs.all acceptsLevRows = true) (hlo : (lo.val : ℝ) ≤ a) (hhi : a ≤ hi.val)
    (hp0 : (p0.val : ℝ) ≤ P (37 / 84 - 4 * a)) : P (37 / 84) ≤ 3 / 28 := by
  have ha : 0 < a := by linarith
  have ha' : 1 / 25 ≤ a := by linarith
  have hd : D.d < 8 := by nlinarith [D.k_pos]
  have hstep := D.smallStep hd
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hcaps : Row6Mid.ShortCaps U S P := fun _ _ hy hy₁ => windowPairCap hP hclass hexcess ha' hy hy₁
  have h4 := o1_noSat hP hclass hexcess ha₁ ha₂
  obtain ⟨g, t, htype, hlev⟩ := D.levType hP hclass ha.le hdk
  obtain ⟨⟨-, -, hall⟩, htypes⟩ := intervalOK_cases hiv
  obtain ⟨c, hc, hct⟩ := htypes _ htype
  obtain ⟨hok, hclo, hchi, hcp0⟩ := hall c (by simp [hc])
  have hcl := hclo.trans hlo
  have hch := hhi.trans hchi
  have hcp' : (c.p0.val : ℝ) = p0.val := by exact_mod_cast hcp0
  have hcp : (c.p0.val : ℝ) ≤ P (37 / 84 - 4 * a) := hcp'.trans_le hp0
  have hkind : c.kind = .lev D.d D.k g t ∨ c.kind = .empty D.d D.k g t := by
    cases h : c.kind <;> simp_all [Kind.type]
  have hcons := o1_lev_cons D hkind hcl hch hcp hlev
  rcases hkind with hkind | hkind
  swap
  · exact False.elim (o1_lev_empty_false hkind hok hcons)
  have hcRows := List.all_eq_true.mp hrows c hc
  simp only [acceptsLevRows, hkind] at hcRows
  refine c.sound hok hcl hch hcons rfl fun r hr hst hg => ?_
  have hmem := List.all_eq_true.mp hcRows r hr
  obtain ⟨q, r⟩ := r
  cases r <;> simp only [levRow, Bool.false_eq_true] at hmem
  · exact o1_site hP _ _ _
  · exact o1_zero hP _ _
  · exact o1_pos hP _ _
  · exact o1_translate hP ha _ hg
  · exact o1_reflect hP ha _ hg
  · exact o1_sumgrowth hP ha _ hst hg
  · exact o1_sumreflect hP ha _ hst hg
  · rw [hkind]
    exact o1_density_lev hP ha D hg
  · obtain ⟨rfl, ⟨rfl, hk⟩ | ⟨rfl, hd, hk⟩⟩ := of_decide_eq_true hmem
    · rw [hkind]
      exact o1_growth_two_row hP D hk
    · rw [hkind]
      exact o1_growth_three_row hP D hd hk
  · exact o1_wmon hP ha _ hg
  · exact o1_gap hP ha (by linarith) hcaps hexcess _ (of_decide_eq_true hmem) hg
  · exact o1_pair hP hclass hexcess ha' ha₂ _ hst hg
  · exact o1_T4 hP ha' ha₂ h4 _ hg
  · simp [hkind, Row.static] at hst
    exact o1_pure hP h420 ha₁ ha₂ hstep _ hst.1 hg
  · simp [hkind, Row.static] at hst
    exact o1_soft hP h420 ha₁ ha₂ hstep _ hst.1 hg
  · exact o1_g31 hP hclass ha' _ hst hg

/-- Row 6 throughout O1. -/
theorem profile_le_o1 (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49) : P (37 / 84) ≤ 3 / 28 := by
  by_cases hsmall : P (37 / 84 - 4 * a) ≤
      if a ≤ 79 / 1000 then 1 / 250 else if a ≤ 2 / 25 then 7 / 2000
      else if a ≤ 81 / 1000 then 3 / 1000 else 1 / 500
  · exact profile_le_o1_small hP hclass ha₁ ha₂ hsmall
  have hp : 0 < P (37 / 84 - 4 * a) := by
    have h := lt_of_not_ge hsmall
    split_ifs at h <;> linarith
  obtain ⟨D⟩ := exists_o1Donor hP (by linarith) hp
  rcases le_or_gt 8 D.d with hd | hd
  · exact profile_le_o1_wide hP hclass ha₁ ha₂ D hd
  rcases le_or_gt 8 (D.d * D.k) with hdk | hdk
  · exact profile_le_o1_eight hP hclass ha₁ ha₂ (D.smallStep hd) (D.massCap hdk)
  refine le_of_not_gt fun hexcess => ?_
  let hcase {lo hi p0 : NQ} {small eight : Case} {levs : List Case} :=
    @o1_lev_interval U S P a hP hclass hexcess ha₁ ha₂ D (by omega) lo hi p0 small eight levs
  have h := lt_of_not_ge hsmall
  refine hexcess.not_ge ?_
  split_ifs at h with h₁ h₂ h₃
  · exact hcase interval_0_ok (by decide +kernel)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith)
  · exact hcase interval_1_ok (by decide +kernel)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith)
  · exact hcase interval_2_ok (by decide +kernel)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith)
  · exact hcase interval_3_ok (by decide +kernel)
      (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
      (by norm_num [NQ.val, NQ.den]; linarith)

end Erdos361.Row6
