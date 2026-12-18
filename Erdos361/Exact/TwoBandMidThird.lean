module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Rows.Row20.Basic
import Erdos361.Exact.TwoBandMidThirdRanks
import Erdos361.UpperBound.Anchors.A1.Labels
import all Erdos361.UpperBound.Anchors.A15.HighThirdRankTwo
import all Erdos361.UpperBound.Rows.Row21.LeftGrowth
import Erdos361.UpperBound.Rows.Row3.DoubleGrowth
import Erdos361.UpperBound.Rows.Row3.Doubling
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Doubling in the third interval of minimum scales

Orders eight and nine are excluded by the sixth power. At the two
exceptional prime orders the doubled tail puts every member of the
nonzero input class above the common floor of one fourteenth.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row20

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- At most ten copies of the nonzero label suffice to reach the
target when followed by two more copies from the doubled tail. -/
private theorem third_prime_floor {e : ℕ} {r : ZMod e} {t : ℝ}
    (hP : StandingProfile U S P a) (he : e = 11 ∨ e = 13) (hr : r ≠ 0)
    (ha : 0 < a) (ht : 7 * t < 1)
    (hmiss : ∀ᶠ n : ℕ in U, (n : ZMod e) ∉ ({0, r} : Finset (ZMod e)) + {0, r})
    (htail : ∀ H, 2 * t - a < H → ∀ᶠ n : ℕ in U, ∀ y : ℕ,
      (y : ZMod e) ∈ ({0, r} : Finset (ZMod e)) + {0, r} → H * n ≤ y → y ∈ S n) :
    ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod e) = r → (1 / 14 : ℝ) * n ≤ z := by
  have hτ := htail (2 / 7) (by linarith)
  filter_upwards [hP.omits, hmiss, hτ] with n hn hm ht' z hz hzr
  by_contra! hlt
  obtain ⟨j, hj⟩ : ∃ j : Fin e, (j.val : ZMod e) * r = n := by
    rcases he with rfl | rfl
    · exact A15.multiples11 _ _ hr
    · exact A15.multiples13 _ _ hr
  have hj₂ : 2 ≤ j.val := by
    by_contra! h
    apply hm
    rw [← hj]
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h
    · exact Finset.mem_add.mpr ⟨0, by simp, 0, by simp, by simp [h]⟩
    · exact Finset.mem_add.mpr ⟨0, by simp, r, by simp, by simp [h]⟩
  let k := j.val - 2
  have hk : k + 2 = j.val := Nat.sub_add_cancel hj₂
  have hk₁ : (k : ℝ) ≤ 10 := by exact_mod_cast (show k ≤ 10 by omega)
  have hres : ((k * z : ℕ) : ZMod e) + (r + r) = n := by
    rw [← hj, ← hk]
    push_cast
    rw [hzr]
    ring
  have hcost : ((k * z : ℕ) : ℝ) ≤ (5 / 7 : ℝ) * n := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hk₁ (Nat.cast_nonneg (α := ℝ) z), hlt]
  have hkn : k * z ≤ n := by
    exact_mod_cast (show ((k * z : ℕ) : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrem := ht' (n - k * z) (by
    rw [Nat.cast_sub hkn, ← hres, add_sub_cancel_left]
    exact Finset.mem_add.mpr ⟨r, by simp, r, by simp, rfl⟩) (by rw [Nat.cast_sub hkn]; linarith)
  have hkz : k * z ∈ S n := by simpa only [Nat.nsmul_eq_mul] using (S n).nsmul_mem hz k
  exact hn (by simpa only [Nat.sub_add_cancel hkn] using (S n).add_mem hrem hkz)

private theorem third_prime_prefix {e : ℕ} [NeZero e] {r : ZMod e} {t : ℝ}
    (hP : StandingProfile U S P a) (hr : r ≠ 0) (ha : a ≤ t) (ht : 1 / 14 ≤ t)
    (hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ℝ) ≤ t * n → (z : ZMod e) ∈ ({0, r} : Finset (ZMod e)))
    (hfloor : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod e) = r → (1 / 14 : ℝ) * n ≤ z) :
    P t * e ≤ t - a + (t - 1 / 14) := by
  classical
  have ht₀ : 0 ≤ t := by linarith
  have h := A1.prefix_le_of_labels hP (fun n => ⌊t * n⌋₊)
    (tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le ht₀)))
    ({0, r} : Finset (ZMod e)) (by
      filter_upwards [hlab] with n hn z hz _ hzT
      exact hn z hz ((Nat.cast_le.mpr hzT).trans (Nat.floor_le (by positivity))))
    (fun u n => if u = r then (1 / 14 : ℝ) * n else (leastPositive (S n) : ℝ))
    (fun u => if u = r then 1 / 14 else a)
    (fun u => by
      by_cases hu : u = r
      · simp only [hu, ↓reduceIte]
        exact tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
      · simpa only [hu, ↓reduceIte] using hP.scale)
    (fun u => by
      by_cases hu : u = r
      · subst u
        filter_upwards [hfloor] with n hn z hz _ hzr
        simpa using hn z hz hzr
      · exact Eventually.of_forall fun n z hz hz₁ _ => by
          rw [ite_eq_right hu]
          exact_mod_cast (Nat.sInf_le ⟨hz₁, hz⟩ : leastPositive (S n) ≤ z))
  rw [one_div] at ht
  simpa [Finset.sum_insert, hr, Ne.symm hr, max_eq_right (sub_nonneg.mpr ha),
    max_eq_right (sub_nonneg.mpr ht)] using h

/-- The three pairs needed for the first three windows and their doubled prefix. -/
theorem two_band_mid_third_pairs (hp : WindowPairCapUpTo P a anchor)
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5) :
    let t := anchor - 3 * a
    let v := windowMass P a (anchor - a)
    0 < a ∧ a < t ∧ 7 * t < 1 ∧ v ≤ a / 4 ∧ v + windowMass P a (2 * t) ≤ a / 2 ∧
      windowMass P a anchor + windowMass P a (anchor - 2 * a) ≤ a / 2 ∧
      P anchor ≤ a / 2 + v + P t := by
  dsimp only
  have hC : anchor = 921 / 3080 := rfl
  have h02 := hp anchor (anchor - 2 * a) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  have h11 := hp (anchor - a) (anchor - a) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have h1t := hp (anchor - a) (2 * (anchor - 3 * a)) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, h1t, h02, ?_⟩
  unfold windowMass at h02 ⊢
  rw [show anchor - 2 * a - a = anchor - 3 * a by ring] at h02
  rw [show anchor - a - a = anchor - 2 * a by ring]
  linarith only [h02]

/-- At competitive mass every fixed doubled quotient is excluded. -/
theorem two_band_mid_third_growth (hp : WindowPairCapUpTo P a anchor)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5) (hm : benchmark ≤ P anchor) :
    2 * windowMass P a (anchor - 3 * a) ≤ windowMass P a (2 * (anchor - 3 * a)) := by
  let t := anchor - 3 * a
  obtain ⟨ha, ht, h7, hv, hg, -, hscore⟩ := two_band_mid_third_pairs hp hal har
  change a < t at ht
  change 7 * t < 1 at h7
  have hD := hclass.mono fun _ hn => hn.1
  rcases Row3.doubled_dichotomy (q := t) hP ha hD (ha.trans ht).le (by linarith) with
    h | ⟨e, B, he, heD, hB₀, hw, hprefix, hmiss, htail, hlab, hrep⟩
  · exact h
  exfalso
  have : NeZero e := ⟨he.ne'⟩
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, hB₀⟩
  have hr : (2 * (B.card : ℝ) - 1) * a ≤ windowMass P a (2 * t) * e := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ 2 * B.card), Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat, mul_comm (e : ℝ)] using hw
  by_cases hexc : (e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13) ∧ B.card = 2
  · obtain ⟨hexc, hj₂⟩ := hexc
    rcases or_assoc.mpr hexc with he' | he'
    · have h₆ := Row3.nsmul_tail ha.le (by linarith) htail hrep 4 1 (by norm_num; linarith)
      have h₁ := Row21.bridge_composite_rank he' hD hB₀ hmiss (by
        filter_upwards [hP.omits, h₆] with n hn h hnB
        exact hn (h n hnB (by simp)))
      omega
    rw [hj₂] at hr
    obtain ⟨r, hr₀, rfl⟩ : ∃ r, r ≠ 0 ∧ B = {0, r} := by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hj₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB₀
      rcases hB₀ with rfl | rfl
      · exact ⟨v, huv.symm, rfl⟩
      · exact ⟨u, huv, Finset.pair_comm _ _⟩
    have hf := third_prime_floor hP he' hr₀ ha h7 hmiss htail
    have hcut : 1 / 14 ≤ t := by norm_num [t, anchor] at har ⊢; linarith
    have hwidth := third_prime_prefix hP hr₀ ht.le hcut hlab hf
    rcases he' with rfl | rfl <;>
      norm_num [t, anchor, benchmark] at hm har hwidth hscore hv hg hr <;>
      linarith only [hm, har, hwidth, hscore, hv, hg, hr]
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hspan : t - a = anchor - 4 * a := by dsimp [t]; ring
  have hwidth : P t ≤ (anchor - 4 * a) * (B.card : ℝ) / e := by
    rw [le_div_iff₀ heR, mul_comm (anchor - 4 * a), ← hspan]
    exact hprefix t ht.le le_rfl
  have hj' : B.card ≤ e := by simpa using Finset.card_le_univ B
  exact hm.not_gt (two_band_mid_third_rank he heD hj' hexc hal har hv hg hr
    (hscore.trans (add_le_add le_rfl hwidth)))

/-- The lower bound on the donor below the first four windows. -/
theorem two_band_mid_third_floor (hp : WindowPairCapUpTo P a anchor)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5) (hm : benchmark ≤ P anchor) :
    benchmark - 7 * a / 8 ≤ P (anchor - 4 * a) := by
  obtain ⟨-, -, -, hv, hg, -, hscore⟩ := two_band_mid_third_pairs hp hal har
  have hgrowth := two_band_mid_third_growth hp hP hclass hal har hm
  rw [windowMass, show anchor - 3 * a - a = anchor - 4 * a by ring] at hgrowth
  linarith only [hm, hv, hg, hscore, hgrowth]

end Erdos361.Reciprocal
