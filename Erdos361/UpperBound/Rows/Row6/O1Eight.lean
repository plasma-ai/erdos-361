module

public import Erdos361.UpperBound.Rows.Row6.O1
public import Erdos361.UpperBound.Rows.Row6.O1Purity
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.Certificates.Row6O1.Interval0
import Erdos361.Certificates.Row6O1.Interval1
import Erdos361.Certificates.Row6O1.Interval2
import Erdos361.Certificates.Row6O1.Interval3
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 on O1 with small step and large Lev product

The donor of difference step below `8` and Lev product at least `8` satisfies the pure triple
rows and the mass cap `(37/84 - 5a)/8`. The four checked eight cases use these rows with the
site, translation, reflection and pair rows. -/

@[expose] public section

namespace Erdos361.Row6

open Shared Certificates Certificates.Row6O1

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The two purity costs at a triple of tops. -/
private theorem purity_real (m : ℕ) (t u v : Pt) :
    (purity m t u v).1.real a = t.real a + u.real a + v.real a - 1 - m * a ∧
      (purity m t u v).2.real a =
        t.real a + u.real a + v.real a - 1 - 2 * (m * a) + (37 / 84 - 4 * a) := by
  simp [purity, SQ.val_ofNat]

/-- The pure row follows by trimming to both purity budgets. -/
theorem o1_pure (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49) (hstep : O1SmallStep U S (37 / 84 - 4 * a))
    (prm : ℕ × ℕ × ℕ) {m : ℕ} {t u v : Pt} (hm : 1 ≤ m)
    (hg : ∀ g ∈ (Row.pure m t u v).gates, 0 ≤ g.real a) :
    (Row.pure m t u v).Holds P a prm := by
  simp [Row.gates] at hg
  have h := o1_purity_pure hP h420 (Cert8A.actualPeriod_mul hP (by linarith) hm) (by linarith)
    (by linarith) (by linarith) hstep hg.1 hg.2.1 hg.2.2
  simp only [Row.Holds, Row.terms, Row.cost, termsReal_append, o1_win]
  simp [costReal, partReal, purity_real, max_comm, max_left_comm] at h ⊢
  linarith

/-- The soft row retains the scaled purity excess after trimming to the word budget. -/
theorem o1_soft (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49) (hstep : O1SmallStep U S (37 / 84 - 4 * a))
    (prm : ℕ × ℕ × ℕ) {m : ℕ} {t u v : Pt} (hm : 1 ≤ m)
    (hg : ∀ g ∈ (Row.soft m t u v).gates, 0 ≤ g.real a) :
    (Row.soft m t u v).Holds P a prm := by
  simp [Row.gates] at hg
  have h := o1_purity_soft hP h420 (Cert8A.actualPeriod_mul hP (by linarith) hm) (by linarith)
    (by linarith) (by linarith) hstep hg.1 hg.2.1 hg.2.2
  simp only [Row.Holds, Row.terms, Row.cost, termsReal_append, o1_win]
  simp [costReal, partReal, purity_real, Cert8A.val_frac _ (by norm_num : 0 < 8), div_eq_inv_mul,
    max_comm] at h ⊢
  linarith

/-- The rows used in the four large-product tables. -/
private def eightRow : Row → Bool
  | .site .. | .zero .. | .translate .. | .reflect .. | .pair .. | .capmass | .pure .. => true
  | _ => false

/-- A passing large-product case bounds the profile. -/
private theorem o1_eightCase (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49)
    (hstep : O1SmallStep U S (37 / 84 - 4 * a)) (hcap :
      P (37 / 84 - 4 * a) ≤ (37 / 84 - 5 * a) / 8) {c : Case}
    (hkind : c.kind = .eight) (hc : c.ok = true) (hlo : (c.lo.val : ℝ) ≤ a) (hhi : a ≤ c.hi.val)
    (hrows : c.rows.all (fun r => eightRow r.2) = true) : P (37 / 84) ≤ 3 / 28 := by
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  refine c.sound hc hlo hhi (p := P (37 / 84 - 4 * a)) (w := 0) ?_ rfl ?_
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
    · exact o1_pair hP hclass hexcess (by linarith) ha₂ _ hst hg
    · simp [hkind, Row.static] at hst
      exact o1_pure hP h420 ha₁ ha₂ hstep _ hst.1 hg

/-- The four O1 bounds for small difference step and mass at most `(37/84 - 5a)/8`. -/
theorem profile_le_o1_eight (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 783 / 10000 ≤ a) (ha₂ : a ≤ 4 / 49) (hstep : O1SmallStep U S (37 / 84 - 4 * a))
    (hcap : P (37 / 84 - 4 * a) ≤ (37 / 84 - 5 * a) / 8) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have hcase (c : Case) := o1_eightCase hP hclass hexcess ha₁ ha₂ hstep hcap (c := c)
  refine hexcess.not_ge ?_
  rcases le_or_gt a (79 / 1000) with h₁ | h₁
  · exact hcase eight_0 rfl (by decide +kernel)
      (by norm_num [eight_0, NQ.val, NQ.den]; linarith)
      (by norm_num [eight_0, NQ.val, NQ.den]; linarith) (by decide +kernel)
  rcases le_or_gt a (2 / 25) with h₂ | h₂
  · exact hcase eight_1 rfl (by decide +kernel)
      (by norm_num [eight_1, NQ.val, NQ.den]; linarith)
      (by norm_num [eight_1, NQ.val, NQ.den]; linarith) (by decide +kernel)
  rcases le_or_gt a (81 / 1000) with h₃ | h₃
  · exact hcase eight_2 rfl (by decide +kernel)
      (by norm_num [eight_2, NQ.val, NQ.den]; linarith)
      (by norm_num [eight_2, NQ.val, NQ.den]; linarith) (by decide +kernel)
  · exact hcase eight_3 rfl (by decide +kernel)
      (by norm_num [eight_3, NQ.val, NQ.den]; linarith)
      (by norm_num [eight_3, NQ.val, NQ.den]; linarith) (by decide +kernel)

end Erdos361.Row6
