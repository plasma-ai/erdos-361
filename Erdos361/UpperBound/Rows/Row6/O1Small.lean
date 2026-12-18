module

public import Erdos361.UpperBound.Rows.Row6.O1
import Erdos361.Certificates.Row6O1.Interval0
import Erdos361.Certificates.Row6O1.Interval1
import Erdos361.Certificates.Row6O1.Interval2
import Erdos361.Certificates.Row6O1.Interval3
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 on O1 with a small donor

Without a saturated triple of index `4`, the small-donor tables use only site, pair, T4 and
window-monotonicity rows. Their donor mass thresholds are `1/250`, `7/2000`, `3/1000` and `1/500`
on the four successive intervals. -/

@[expose] public section

namespace Erdos361.Row6

open Shared Certificates Certificates.Row6O1

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The rows used in the small-donor tables. -/
private def smallRow : Row → Bool
  | .site .. | .pair .. | .T4 .. | .wmon .. => true
  | _ => false

/-- A passing small-donor case contradicts excess. -/
private theorem o1_smallCase (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha₁ : 1 / 25 ≤ a) (ha₂ : a ≤ 4 / 49)
    (h4 : NoSat P a 4) {c : Case} (hkind : c.kind = .small) (hc : c.ok = true)
    (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val)
    (hsmall : P (37 / 84 - 4 * a) ≤ c.p0.val)
    (hrows : c.rows.all (fun r => smallRow r.2) = true) : False := by
  refine (not_lt_of_ge (c.sound hc hlo hhi (p := P (37 / 84 - 4 * a)) (w := 0) ?_ rfl ?_)) hexcess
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
    · exact o1_pair hP hclass hexcess ha₁ ha₂ _ hst hg
    · exact o1_T4 hP ha₁ ha₂ h4 _ hg

/-- The four small-donor bounds on O1, at their respective mass thresholds. -/
theorem profile_le_o1_small (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49)
    (hsmall : P (37 / 84 - 4 * a) ≤
      if a ≤ 79 / 1000 then 1 / 250 else if a ≤ 2 / 25 then 7 / 2000
      else if a ≤ 81 / 1000 then 3 / 1000 else 1 / 500) :
    P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have h4 := o1_noSat hP hclass hexcess ha₁ ha₂
  have hcase {c : Case} := o1_smallCase hP hclass hexcess (by linarith only [ha₁]) ha₂ h4 (c := c)
  split_ifs at hsmall with h₁ h₂ h₃
  · exact hcase (c := small_0) rfl (by decide +kernel)
      (by norm_num [small_0, NQ.val, NQ.den]; linarith)
      (by norm_num [small_0, NQ.val, NQ.den]; linarith)
      (by norm_num [small_0, NQ.val, NQ.den]; linarith) (by decide +kernel)
  · exact hcase (c := small_1) rfl (by decide +kernel)
      (by norm_num [small_1, NQ.val, NQ.den]; linarith)
      (by norm_num [small_1, NQ.val, NQ.den]; linarith)
      (by norm_num [small_1, NQ.val, NQ.den]; linarith) (by decide +kernel)
  · exact hcase (c := small_2) rfl (by decide +kernel)
      (by norm_num [small_2, NQ.val, NQ.den]; linarith)
      (by norm_num [small_2, NQ.val, NQ.den]; linarith)
      (by norm_num [small_2, NQ.val, NQ.den]; linarith) (by decide +kernel)
  · exact hcase (c := small_3) rfl (by decide +kernel)
      (by norm_num [small_3, NQ.val, NQ.den]; linarith)
      (by norm_num [small_3, NQ.val, NQ.den]; linarith)
      (by norm_num [small_3, NQ.val, NQ.den]; linarith) (by decide +kernel)

end Erdos361.Row6
