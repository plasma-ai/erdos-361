module

public import Erdos361.UpperBound.Rows.Row10.ShortConductor
import all Erdos361.UpperBound.Rows.Row10.ShortConductor
import Erdos361.Exact.OrderFiveShortGates
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The short conductor at equality in the order-five bound

All positive members of the short donor lie in its zero class.
A positive minimum makes the packing inequality strict, even when
the donor meets its mass threshold exactly.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row10

/-- The short donor supplies a conductor of order four through eleven
that divides neither six nor the eventual targets. -/
theorem order_five_short_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (h6 : ∀ᶠ n in U, 6 ∣ n) (hl : 3 / 8 < c) (hu : c < 9 / 22) (ha : 0 < a)
    (hm : shortMass c ≤ P (shortCutoff c)) :
    ∃ d : ℕ, 4 ≤ d ∧ d < 12 ∧ ¬ d ∣ 6 ∧ (∀ᶠ n in U, ¬ d ∣ n) ∧
      (9 ≤ d → 3 / 8 < c) ∧ (10 ≤ d → 2 / 5 < c) ∧
      shortCeiling c d ≤ c ∧ 2 * c + shortCeiling c d ≤ 1 ∧
      HasConductor U S d (shortCeiling c d) := by
  classical
  let A := shortCutoff c
  let m := P A
  let E (n : ℕ) := ⌊A * n⌋₊
  let X (n : ℕ) := shortDonor (S n) (E n)
  let B (n : ℕ) := (X n).sup id
  have hcl : 53 / 144 ≤ c := by linarith
  have hA : 0 ≤ A := le_min (by norm_num) (by linarith)
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 A) := Shared.tendsto_div_of_abs_sub_le
    hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hA))
  have hX0 (n : ℕ) : 0 ∈ X n := Finset.mem_insert_self ..
  have hXB (n : ℕ) : B n ∈ X n := by
    simpa [B] using (Finset.sup_mem_of_nonempty (f := id) (show (X n).Nonempty from ⟨0, hX0 n⟩))
  have hXle (n : ℕ) : X n ⊆ Finset.Icc 0 (B n) := fun _ hz =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_sup (f := id) hz⟩
  have hXmem (n z : ℕ) (hz : z ∈ X n) : z ∈ S n := (shortDonor_mem hz).2
  have hBbound (n : ℕ) : B n ≤ E n := (shortDonor_mem (hXB n)).1
  have hm0 : 0 < m := (shortMass_pos_and_cutoff_le hcl hu.le).1.trans_le hm
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hmX : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 m) := by
    simpa only [X, shortDonor_card, Nat.cast_add, Nat.cast_one, add_div, add_zero, prefixDensity]
      using (hP.tendsto A).add hone
  have hBE (n : ℕ) : (B n : ℝ) / n ≤ (E n : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hBbound n) (by positivity)
  obtain ⟨b, -, -, hB⟩ := Shared.boundedTendsto U (fun n => (B n : ℝ) / n) 0 (A + 1) (by
    filter_upwards [hE.eventually (gt_mem_nhds (lt_add_one A))] with n hn
    exact ⟨by positivity, (hBE n).trans hn.le⟩)
  have hb : b ≤ A := le_of_tendsto_of_tendsto hB hE (Eventually.of_forall hBE)
  have hB' : Tendsto (fun n => ((B n - 0 : ℕ) : ℝ) / n) U (𝓝 b) := by simpa using hB
  have hzero : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) U (𝓝 0) := by simp
  obtain ⟨d, k, _, hd, hk, -, -, htype, hlo, hhi, -, hends⟩ := Shared.levLimitingBlock U X
    (fun _ => 0) B m 0 b hP.le_atTop (Eventually.of_forall fun n => ⟨hX0 n, hXB n, hXle n⟩)
    hmX hm0 hzero hB'
  let C := (k : ℝ) * (2 * b - (k + 1) * d * m)
  let Q (n : ℕ) := d * levEndpoint (B n / d) (X n).card
  have hQ : Tendsto (fun n => (Q n : ℝ) / n) U (𝓝 C) := by
    convert (hends 0).1 using 1
    · ext n
      simp [Q]
    · dsimp [C]
      congr 1
      ring
  have htail : ∀ᶠ n in U, ∀ z : ℕ, d ∣ z → Q n ≤ z → z ∈ S n := by
    have hlarge := Shared.eventually_block_large (lo := fun _ => 0) (hi := B)
      hP.le_atTop hmX hm0 hB'
    filter_upwards [hlarge, htype] with n hn htype
    exact fun z hz hzQ => mem_of_lev_bound (hX0 n) (hXB n) (hXle n) hn.2.1 (hXmem n) htype.1 hz hzQ
  have hC : C < 1 := (order_five_short_lt_one hl hu hd hk hm hb hlo hhi).1
  have hnDvd : ∀ᶠ n in U, ¬ d ∣ n := by
    filter_upwards [hQ.eventually (gt_mem_nhds hC), htail, hP.omits,
      hP.le_atTop (eventually_gt_atTop 0)] with n hn htail hmiss hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [div_lt_iff₀ hnR, one_mul] at hn
    exact fun hnDvd => hmiss (htail n hnDvd (by exact_mod_cast hn.le))
  have hd6 : ¬ d ∣ 6 := by
    obtain ⟨n, hnDvd, hn6⟩ := (hnDvd.and h6).exists
    exact fun hd6 => hnDvd (hd6.trans hn6)
  -- The zero class contains the whole short prefix, and its mass loses at least a.
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hA d
  have hmass : (d : ℝ) * m ≤ μ 0 := by
    refine le_of_tendsto_of_tendsto ((hP.tendsto A).const_mul (d : ℝ)) (hL.mass 0) ?_
    filter_upwards [htype] with n hn
    rw [prefixDensity, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzE, hzS⟩ := Finset.mem_filter.mp hz
    refine mem_labelMembers.mpr ⟨(Finset.mem_Icc.mp hzE).1, (Finset.mem_Icc.mp hzE).2,
      hzS, (ZMod.natCast_eq_zero_iff z d).mpr ?_⟩
    have hX : z ∈ X n := Finset.mem_insert_of_mem hz
    rw [← hn.1, differenceStep]
    exact Finset.gcd_dvd (f := fun x => x - 0) hX
  have hwidth := labelMass_le_width hd hP hA hL 0
  have hgate : (d : ℝ) * (1 : ℕ) * shortMass c < A := by
    have hlt : max 0 (A - a) < A := by
      have hpos : 0 < A := lt_min (by norm_num) (by linarith)
      exact max_lt hpos (by linarith)
    rw [Nat.cast_one, mul_one]
    exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)).trans_lt
      ((hmass.trans hwidth).trans_lt hlt)
  obtain ⟨hdk, hstrip1, hstrip2⟩ := short_parameter_gate (k := 1) hcl hu.le hgate
  rw [Nat.mul_one] at hdk hstrip1 hstrip2
  have hd4 : 4 ≤ d := by
    by_contra! hd'
    exact hd6 (by interval_cases d <;> decide)
  obtain ⟨hcap, hcapc, hcap2c⟩ := order_five_short_le_ceiling hl hu hd hk hd6 hm hb hlo hhi
  refine ⟨d, hd4, hdk, hd6, hnDvd, hstrip1, hstrip2, hcapc, hcap2c, fun θ hθ => ?_⟩
  filter_upwards [hQ.eventually (gt_mem_nhds (hcap.trans_lt hθ)), htail,
    hP.le_atTop (eventually_gt_atTop 0)] with n hn htail hnpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  rw [div_lt_iff₀ hnR] at hn
  exact fun z hz hzθ => htail z hz (by exact_mod_cast hn.le.trans hzθ)

end Erdos361.Reciprocal
