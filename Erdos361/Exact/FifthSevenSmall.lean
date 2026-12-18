module

public import Erdos361.UpperBound.General.Labels
import all Erdos361.Exact.SevenJoinSmall
import all Erdos361.Exact.SevenJoinSmallZero
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Packing
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row15.Rate
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Small minimum scales on the first order-seven ramp

At zero scale the bound at one sixth forces the last row to contain
more than three elevenths of the residues. At positive scale the
preceding window lies on the same ramp. Either way the fourfold
projection has two labels, and the zero class has full mass.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At zero scale the partial window after one sixth has negligible width. -/
private theorem fifth_seven_zero
    (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs : 1 / 6 < s) (hm : (2 * s - 1 / 6) / 7 ≤ P s) (ha : a = 0) :
    ∀ᶠ n : ℕ in U, 3 * (leastPositive (S n) : ℝ) / 11 <
      (rowResidues (S n) (leastPositive (S n)) ⌊s * n⌋₊).card := by
  subst a
  have hbound := A9.profile_le_fifth hP (hd.mono fun _ h => h.1)
    (le_refl (1 / 6 : ℝ)) (by norm_num)
  let T (n : ℕ) := ⌊s * n⌋₊
  let G (n : ℕ) := ⌊(1 / 6 : ℝ) * n⌋₊
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hG : Tendsto (fun n => (G n : ℝ) / n) U (𝓝 (1 / 6)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num)))
  have hup := ((hP.tendsto (1 / 6)).add hP.scale).add ((hT.sub hG).const_mul (3 / 11 : ℝ))
  have hgap := (hP.tendsto s).sub hup
  have hpos : 0 < P s - (P (1 / 6) + 0 + 3 / 11 * (s - 1 / 6)) := by
    linarith only [hm, hbound, hs]
  filter_upwards [hd, hgap.eventually (lt_mem_nhds hpos)] with n hn h
  by_contra! hcap
  have hGT : G n ≤ T n :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hs.le
      (Nat.cast_nonneg n))
  have hfinite := seven_join_window_cap (Row2.leastPositive_mem hn.2) hn.2 hGT hcap
  apply (sub_pos.mp h).not_ge
  unfold prefixDensity
  rw [← sub_div, ← mul_div_assoc, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right hfinite (Nat.cast_nonneg n)

/-- With two labels the nonzero label is sparse. At most six copies of
it reach the target, so each unit lost from the zero label recovers at
most a third of a unit on the other label. -/
private theorem fifth_seven_pair {A : Finset (ZMod 7)} (hP : StandingProfile U S P a)
    (hl : 1 / 6 < s) (has : a ≤ s) (hm : (2 * s - 1 / 6) / 7 ≤ P s)
    (hcard : A.card = 2) (hd : ∀ᶠ n in U, 7 ∣ leastPositive (S n))
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) 7 ⌊s * n⌋₊ = A) :
    ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 = s := by
  intro μ lam hL
  have h0 : (0 : ZMod 7) ∈ A := hA.exists.choose_spec ▸ zero_mem_rowResidues _ _ _
  obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hcard
  have hz : (0 : ZMod 7) = u ∨ (0 : ZMod 7) = v := by simpa [heq] using h0
  obtain ⟨r, hr, hpair⟩ : ∃ r : ZMod 7, r ≠ 0 ∧ A = {0, r} := by
    rcases hz with rfl | rfl
    · exact ⟨v, Ne.symm huv, heq⟩
    · exact ⟨u, huv, heq.trans (by rw [Finset.pair_comm])⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U 7
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hrows := packingRows_of_profile hP (by decide : 0 < 7) (by linarith) has hd hL hA hb
  have hsum := sum_labelMass hP.toIsProfile hL
  rw [sum_eq_of_twoLabels hrows hpair.le hr] at hsum
  push_cast at hsum
  have hzero := hrows.le 0
  have hsparse := two_mul_le_of_twoLabels (by decide : 3 ≤ 7) hrows hpair.le hr
  have hdense : s < 2 * μ 0 := by linarith
  let m := (b * r⁻¹).val
  have hmb : (m : ZMod 7) * r = b := by
    unfold m
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  have hrow := hrows.zero hdense (List.replicate m r) (fun c hc => by
    rw [List.eq_of_mem_replicate hc]
    simp [hpair]) (by rw [List.sum_replicate, nsmul_eq_mul, hmb])
  simp only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] at hrow
  have hm6 : (m : ℝ) ≤ 6 := by
    exact_mod_cast (show m ≤ 6 from Nat.le_of_lt_succ (ZMod.val_lt _))
  have h6 : 2 * μ 0 + 6 * μ r + 1 ≤ 8 * s := by
    linarith [mul_le_mul_of_nonneg_right hm6 (sub_nonneg.mpr (hrows.le r))]
  linarith

/-- A competitive prefix through the first ramp fills the zero class
when its preceding window reaches one sixth. -/
theorem fifth_seven_small (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 1 / 6 < s) (hhi : s < 1 / 5)
    (hm : (2 * s - 1 / 6) / 7 ≤ P s) (ha : a ≤ s - 1 / 6) :
    P s = (2 * s - 1 / 6) / 7 ∧
      ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 = s := by
  have ha₀ : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hupper := A9.profile_le_fifth hP (hd.mono fun _ h => h.1) hlo.le hhi.le
  refine ⟨le_antisymm hupper hm, ?_⟩
  let T (n : ℕ) := ⌊s * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hrow : ∀ᶠ n : ℕ in U, 3 * (x n : ℝ) / 11 < (rowResidues (S n) (x n) (T n)).card := by
    rcases ha₀.eq_or_lt with h | h
    · exact fifth_seven_zero hP hd hlo hm h.symm
    · exact seven_join_small_positive hP hd (by linarith) hm h ha
  have hrate : Row15.rho 4 = 3 / 11 := by
    have h : (Certificates.Row15Rates.rho 4).val = 3 / 11 := by decide +kernel
    rw [Row15.rho, h]
    norm_num
  have hproj : ∀ᶠ n : ℕ in U, ∃ C : Finset (ZMod 7), C.card = 2 ∧
      T2.PowerQuotient (S n) n (x n) (T n) 4 7 C := by
    filter_upwards [hd, hP.omits, hrow, hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hno hdense hn₀
    have hbudget : 4 * T n + 1 ≤ n + x n := by
      have ht : (T n : ℝ) ≤ s * n :=
        Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
      have hlt : 4 * T n < n := by
        exact_mod_cast (show (4 : ℝ) * T n < n by
          linarith [mul_le_mul_of_nonneg_right hhi.le (Nat.cast_nonneg (α := ℝ) n),
            Nat.cast_pos (α := ℝ) |>.mpr hn₀])
      omega
    rcases Row15.projectedPower_rate_or_exception hn.1 (Row2.leastPositive_mem hn.2) hn.2 hno
        (by decide) (by decide) hbudget with h | ⟨C, _, hQ, hcard, _⟩
    · rw [hrate] at h
      unfold x at hdense
      linarith only [hdense, h]
    · exact ⟨C, hcard, hQ⟩
  obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hproj
  apply fifth_seven_pair hP hlo (by linarith) hm hC.exists.choose_spec.1
    (hC.mono fun _ h => h.2.order_dvd)
  filter_upwards [hC] with n hn
  rw [← image_cast_rowResidues hn.2.order_dvd]
  exact hn.2.projection

end Erdos361.Reciprocal
