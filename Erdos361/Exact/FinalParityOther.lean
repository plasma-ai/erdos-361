module

public import Erdos361.UpperBound.Rows.Row6.O1
public import Erdos361.UpperBound.Rows.Row6.O1Donor
public import Erdos361.UpperBound.Rows.Row6.O1Purity
import all Erdos361.UpperBound.Rows.Row6.O1Small
import all Erdos361.UpperBound.Rows.Row6.O1Wide
import all Erdos361.UpperBound.Rows.Row6.O1Eight
import Erdos361.UpperBound.Rows.Row6.O1GapRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.FinalPair
import Erdos361.Exact.FinalParityCommon
import Erdos361.Exact.FinalParityGaps
import Erdos361.Exact.FinalParitySound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict O1 bounds for small donors, wide steps and large Lev products -/

@[expose] public section

namespace Erdos361.Row6

open Shared Certificates Certificates.Row6O1 Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

/-- A passing small-donor case excludes equality. -/
private theorem o1_smallCase_eq (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha₁ : 1 / 25 ≤ a) (ha₂ : a ≤ 4 / 49)
    (h4 : NoSat P a 4) {c : Case} (hkind : c.kind = .small) (hc : c.ok = true)
    (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val)
    (hsmall : P (37 / 84 - 4 * a) ≤ c.p0.val)
    (hmar : parityMargin c = true)
    (hrows : c.rows.all (fun r => smallRow r.2) = true) : False := by
  refine hm.not_lt (c.sound_strict hc hlo hhi (p := P (37 / 84 - 4 * a)) (w := 0)
    ?_ rfl hmar (by simp [hkind, Kind.type]) ?_)
  · intro r hr
    rw [hkind] at hr
    simp only [Kind.cons, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [Aff3.real, con, SQ.val_ofNQ, SQ.val_ofNat, SQ.val_negate] <;>
      linarith [profile_nonneg hP.toIsProfile (37 / 84 - 4 * a)]
  · intro r hr hst hg
    have hmem := (List.all_eq_true.mp hrows) r hr
    obtain ⟨q, r⟩ := r
    cases r <;> simp only [smallRow, Bool.false_eq_true] at hmem
    · exact o1_site hP _ _ _
    · exact o1_wmon hP (by linarith) _ hg
    · exact o1_pair_eq hP hclass hm ha₁ ha₂ _ hst hg
    · exact o1_T4 hP ha₁ ha₂ h4 _ hg

/-- The four small-donor bounds on O1, at their respective mass thresholds. -/
theorem profile_le_o1_small_eq (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (h4 : NoSat P a 4)
    (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49)
    (hsmall : P (37 / 84 - 4 * a) ≤
      if a ≤ 79 / 1000 then 1 / 250 else if a ≤ 2 / 25 then 7 / 2000
      else if a ≤ 81 / 1000 then 3 / 1000 else 1 / 500) :
    False := by
  have hcase {c : Case} := o1_smallCase_eq hP hclass hm
    (by linarith only [ha₁]) ha₂ h4 (c := c)
  split_ifs at hsmall with h₁ h₂ h₃
  · exact hcase (c := small_0) rfl (by decide +kernel)
      (by norm_num [small_0, NQ.val, NQ.den]; linarith)
      (by norm_num [small_0, NQ.val, NQ.den]; linarith)
      (by norm_num [small_0, NQ.val, NQ.den]; linarith) (by decide +kernel) (by decide +kernel)
  · exact hcase (c := small_1) rfl (by decide +kernel)
      (by norm_num [small_1, NQ.val, NQ.den]; linarith)
      (by norm_num [small_1, NQ.val, NQ.den]; linarith)
      (by norm_num [small_1, NQ.val, NQ.den]; linarith) (by decide +kernel) (by decide +kernel)
  · exact hcase (c := small_2) rfl (by decide +kernel)
      (by norm_num [small_2, NQ.val, NQ.den]; linarith)
      (by norm_num [small_2, NQ.val, NQ.den]; linarith)
      (by norm_num [small_2, NQ.val, NQ.den]; linarith) (by decide +kernel) (by decide +kernel)
  · exact hcase (c := small_3) rfl (by decide +kernel)
      (by norm_num [small_3, NQ.val, NQ.den]; linarith)
      (by norm_num [small_3, NQ.val, NQ.den]; linarith)
      (by norm_num [small_3, NQ.val, NQ.den]; linarith) (by decide +kernel) (by decide +kernel)

/-- The checked wide cases bound Row 6 throughout O1. -/
theorem profile_le_o1_wide_eq (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (h4 : NoSat P a 4)
    (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49) (D : O1Donor U S P a) (hD : 8 ≤ D.d) :
    False := by
  have ha : 0 < a := by linarith
  have ha' : 1 / 25 ≤ a := by linarith
  have hcaps : Row6Mid.ShortCaps U S P :=
    fun _ _ hy _ => final_windowPairCap hP hclass hm ha' hy
  obtain ⟨c, hc, hkind, hok, hlo, hhi⟩ := wideCovers_mem (a := a) wide_ok
    (by norm_num [NQ.val, NQ.den]; linarith) (by norm_num [NQ.val, NQ.den]; linarith)
  have hrows : [wide_0, wide_1, wide_2, wide_3, wide_4, wide_5, wide_6].all
      (fun c => c.rows.all (fun r => wideRow r.2)) = true := by decide +kernel
  have hmar := List.all_eq_true.mp (show
      [wide_0, wide_1, wide_2, wide_3, wide_4, wide_5, wide_6].all parityMargin = true by
    decide +kernel) c hc
  have hcRows := List.all_eq_true.mp hrows c hc
  refine hm.not_lt (c.sound_strict hok hlo hhi (p := P (37 / 84 - 4 * a)) (w := D.b - a)
    ?_ rfl hmar (by simp [hkind, Kind.type]) ?_)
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
    · exact o1_gap_eq hP ha (by linarith) hcaps hm.ge _ (of_decide_eq_true hmem) hg
    · exact o1_pair_eq hP hclass hm ha' ha₂ _ hst hg
    · exact o1_T4 hP ha' ha₂ h4 _ hg
    · exact o1_g31 hP hclass ha' _ hst hg

/-- A passing large-product case excludes equality. -/
private theorem o1_eightCase_eq (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49)
    (hstep : O1SmallStep U S (37 / 84 - 4 * a)) (hcap :
      P (37 / 84 - 4 * a) ≤ (37 / 84 - 5 * a) / 8) {c : Case}
    (hkind : c.kind = .eight) (hc : c.ok = true) (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val)
    (hmar : parityMargin c = true)
    (hrows : c.rows.all (fun r => eightRow r.2) = true) : False := by
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  refine hm.not_lt (c.sound_strict hc hlo hhi (p := P (37 / 84 - 4 * a)) (w := 0)
    ?_ rfl hmar (by simp [hkind, Kind.type]) ?_)
  · intro r hr
    rw [hkind] at hr
    simp only [Kind.cons, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [Aff3.real, con, SQ.val_ofNQ, SQ.val_ofNat, SQ.val_negate] <;>
      linarith [profile_nonneg hP.toIsProfile (37 / 84 - 4 * a)]
  · intro r hr hst hg
    have hmem := (List.all_eq_true.mp hrows) r hr
    obtain ⟨q, r⟩ := r
    cases r <;> simp only [eightRow, Bool.false_eq_true] at hmem
    · exact o1_site hP _ _ _
    · exact o1_zero hP _ _
    · exact o1_translate hP (by linarith) _ hg
    · exact o1_reflect hP (by linarith) _ hg
    · simpa [hkind, Kind.prm, Row.Holds, Row.terms, Row.cost, termsReal, costReal,
        Cert8A.val_frac _ (by norm_num : 0 < 8), div_eq_inv_mul] using hcap
    · exact o1_pair_eq hP hclass hm (by linarith) ha₂ _ hst hg
    · simp [hkind, Row.static] at hst
      exact o1_pure hP h420 ha₁ ha₂ hstep _ hst.1 hg

/-- The four O1 bounds for small difference step and mass at most `(37/84 - 5a)/8`. -/
theorem profile_le_o1_eight_eq (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (_h4 : NoSat P a 4)
    (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49) (hstep : O1SmallStep U S (37 / 84 - 4 * a))
    (hcap : P (37 / 84 - 4 * a) ≤ (37 / 84 - 5 * a) / 8) : False := by
  have hcase (c : Case) := o1_eightCase_eq hP hclass hm ha₁ ha₂ hstep hcap (c := c)
  rcases le_or_gt a (79 / 1000) with h₁ | h₁
  · exact hcase eight_0 rfl (by decide +kernel)
      (by norm_num [eight_0, NQ.val, NQ.den]; linarith)
      (by norm_num [eight_0, NQ.val, NQ.den]; linarith) (by decide +kernel) (by decide +kernel)
  rcases le_or_gt a (2 / 25) with h₂ | h₂
  · exact hcase eight_1 rfl (by decide +kernel)
      (by norm_num [eight_1, NQ.val, NQ.den]; linarith)
      (by norm_num [eight_1, NQ.val, NQ.den]; linarith) (by decide +kernel) (by decide +kernel)
  rcases le_or_gt a (81 / 1000) with h₃ | h₃
  · exact hcase eight_2 rfl (by decide +kernel)
      (by norm_num [eight_2, NQ.val, NQ.den]; linarith)
      (by norm_num [eight_2, NQ.val, NQ.den]; linarith) (by decide +kernel) (by decide +kernel)
  · exact hcase eight_3 rfl (by decide +kernel)
      (by norm_num [eight_3, NQ.val, NQ.den]; linarith)
      (by norm_num [eight_3, NQ.val, NQ.den]; linarith) (by decide +kernel) (by decide +kernel)

end Erdos361.Row6
