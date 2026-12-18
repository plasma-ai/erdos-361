module

public import Erdos361.UpperBound.Rows.Row6.O1
public import Erdos361.UpperBound.Rows.Row6.O1Donor
import Erdos361.Certificates.Row6O1.Wide
import Erdos361.UpperBound.Rows.Row6.O1GapRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 on O1 with donor step at least 8

The density of a donor of step at least `8` is at most `1/8` throughout its prefix. The seven
wide cases use this bound, the checked forbidden intervals and the profile rows. -/

@[expose] public section

namespace Erdos361.Row6

open Shared Certificates Certificates.Row6O1

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The donor prefix lies in one residue class of its actual step. -/
theorem o1_donor_density (hP : StandingProfile U S P a) (ha : 0 ≤ a) (D : O1Donor U S P a)
    {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ 37 / 84 - 4 * a) :
    (D.d : ℝ) * (P v - P u) ≤ v - u := by
  have hu₀ := ha.trans hu
  apply mul_sub_le_of_class hP D.d_pos (κ := D.r) hu₀ huv
  filter_upwards [D.prefixClass] with n hn
  intro z hz hz₁ hz₂
  have hz₀ : 0 < z := by
    have : (0 : ℝ) ≤ u * n := mul_nonneg hu₀ (Nat.cast_nonneg n)
    exact_mod_cast this.trans_lt hz₁
  apply hn z hz hz₀
  exact Nat.le_floor (hz₂.trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n)))

/-- A donor of step at least `8` satisfies the density rows at step `8`. -/
private theorem o1_density_wide (hP : StandingProfile U S P a) (ha : 0 < a) (D : O1Donor U S P a)
    (hD : 8 ≤ D.d) {u v : Pt} (hg : ∀ g ∈ (Row.density u v).gates, 0 ≤ g.real a) :
    (Row.density u v).Holds P a Kind.wide.prm := by
  simp [Row.gates] at hg
  have huv : u.real a ≤ v.real a := by linarith [hg.2.2]
  have hdens := o1_donor_density hP ha.le D (by linarith [hg.1]) huv (by linarith [hg.2.1])
  have hD' : (8 : ℝ) ≤ D.d := by exact_mod_cast hD
  have hle := (mul_le_mul_of_nonneg_right hD' (sub_nonneg.mpr (profile_monotone hP.toIsProfile huv))).trans hdens
  simp [Kind.prm, Row.Holds, Row.terms, Row.cost, termsReal, costReal,
    Cert8A.val_frac _ (by norm_num : 0 < 8), div_eq_inv_mul]
  linarith

/-- The profile rules used by the checked wide cases. -/
private def wideRow : Row → Bool
  | .site .. | .zero .. | .pos .. | .translate .. | .reflect .. | .sumgrowth .. | .sumreflect ..
  | .density .. | .pair .. | .T4 .. | .g31 .. => true
  | .gap _ _ kind K j p m i => decide ((kind, K, j, p, m, i) ∈ o1GapTypes)
  | _ => false

/-- The checked wide cases bound Row 6 throughout O1. -/
theorem profile_le_o1_wide (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49) (D : O1Donor U S P a) (hD : 8 ≤ D.d) :
    P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have ha : 0 < a := by linarith
  have ha' : 1 / 25 ≤ a := by linarith
  have h4 := o1_noSat hP hclass hexcess ha₁ ha₂
  have hcaps : Row6Mid.ShortCaps U S P := fun _ _ hy hy₁ => windowPairCap hP hclass hexcess ha' hy hy₁
  obtain ⟨c, hc, hkind, hok, hlo, hhi⟩ := wideCovers_mem (a := a) wide_ok
    (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
  have hrows : [wide_0, wide_1, wide_2, wide_3, wide_4, wide_5, wide_6].all
      (fun c => c.rows.all (fun r => wideRow r.2)) = true := by decide +kernel
  have hcRows := List.all_eq_true.mp hrows c hc
  refine hexcess.not_ge (c.sound hok hlo hhi (p := P (37 / 84 - 4 * a)) (w := D.b - a) ?_ rfl ?_)
  · intro r hr
    rw [hkind] at hr
    simp only [Kind.cons, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [Aff3.real, con, SQ.val_ofNQ, SQ.val_ofNat, SQ.val_negate] <;> linarith [D.mass_pos]
  · intro r hr hst hg
    have hmem := List.all_eq_true.mp hcRows r hr
    obtain ⟨q, r⟩ := r
    cases r <;> simp only [wideRow, Bool.false_eq_true] at hmem
    · exact o1_site hP _ _ _
    · exact o1_zero hP _ _
    · exact o1_pos hP _ _
    · exact o1_translate hP ha _ hg
    · exact o1_reflect hP ha _ hg
    · exact o1_sumgrowth hP ha _ hst hg
    · exact o1_sumreflect hP ha _ hst hg
    · rw [hkind]
      exact o1_density_wide hP ha D hD hg
    · exact o1_gap hP ha (by linarith) hcaps hexcess _ (of_decide_eq_true hmem) hg
    · exact o1_pair hP hclass hexcess ha' ha₂ _ hst hg
    · exact o1_T4 hP ha' ha₂ h4 _ hg
    · exact o1_g31 hP hclass ha' _ hst hg

end Erdos361.Row6
