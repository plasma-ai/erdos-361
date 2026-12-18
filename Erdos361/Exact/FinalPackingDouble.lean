module

public import Erdos361.UpperBound.Rows.Row24.PackingPrefix
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A short prefix with minimal doubling fills the tenfold interval -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row24

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The limiting Freiman bound forces a full progression of step one or two.
Its tenth power would contain the omitted target. -/
theorem final_packing_double (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p) (hm : P t = p) (hw : t - a < 3 * p)
    (ha : 10 * a < 1) (ha' : 1 < 10 * (a + p))
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U,
      (((2 : ℕ) • prefixMembers (S n) ⌊t * n⌋₊).card : ℝ) / n ≤ 2 * p + ε) : False := by
  subst p
  obtain ⟨D⟩ := exists_packingPrefix hP ht hp
  let X (n : ℕ) := prefixMembers (S n) ⌊t * n⌋₊
  let lo (n : ℕ) := leastPositive (S n)
  simp only [two_nsmul] at hd
  obtain ⟨c, -, -, hc⟩ := boundedTendsto U (fun n => ((X n + X n).card : ℝ) / n)
    0 (2 * P t + 1) ((hd 1 one_pos).mono fun _ h => ⟨by positivity, h⟩)
  have hc' : c ≤ 2 * P t := by
    by_contra! h
    have hε := le_of_tendsto hc (hd ((c - 2 * P t) / 2) (by linarith))
    linarith
  have hspan : Tendsto (fun n => ((D.top n - lo n : ℕ) : ℝ) / n) U (𝓝 (D.b - a)) := by
    apply (D.top_limit.sub hP.scale).congr'
    filter_upwards [D.members] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2 hn.1)).2, sub_div]
  have hfr := limitingFreiman U X D.d (P t) (D.b - a) c lo D.top (by
    filter_upwards [D.members, D.step_const] with n hn hs
    exact ⟨hn.1, hn.2.1, hn.2.2, hs⟩) D.d_pos hP.le_atTop (hP.tendsto t) hp hspan hc
  have hd0 := D.d_pos
  have hk0 := D.k_pos
  have hd' : (0 : ℝ) < D.d := by exact_mod_cast hd0
  have hwidth : D.b - a ≤ D.d * P t := by
    have hmin := (min_le_iff.mp (hfr.trans hc')).resolve_left (by linarith)
    have hdiv : (D.b - a) / D.d ≤ P t := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hd').mp hdiv
  have hk : D.k = 1 := by
    have hmul : (D.d : ℝ) * D.k ≤ D.d :=
      le_of_mul_le_mul_right (D.span.trans hwidth) hp
    have h : (D.k : ℝ) ≤ 1 := le_of_mul_le_mul_left (by simpa using hmul) hd'
    have : D.k ≤ 1 := by exact_mod_cast h
    omega
  have hfull : D.b - a = D.d * P t := by
    exact le_antisymm hwidth (by simpa [hk] using D.span)
  have hd2 : D.d ≤ 2 := by
    have : (D.d : ℝ) < 3 := lt_of_mul_lt_mul_right (by linarith [D.b_le]) hp.le
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  have h10 : D.d ∣ 10 := by
    rcases (show D.d = 1 ∨ D.d = 2 by omega) with h | h <;> rw [h] <;> decide
  have hdn : ∀ᶠ n in U, D.d ∣ n :=
    h420.mono fun _ hn => h10.trans ((by decide : 10 ∣ 420).trans hn)
  apply D.toPrefixDonor.no_straddle_of_dvd hP (by omega) h10 hdn
  have hlow : P t ≤ D.d * P t := le_mul_of_one_le_left hp.le (by exact_mod_cast hd0)
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hk]
  constructor <;> linarith


end Erdos361.Reciprocal
