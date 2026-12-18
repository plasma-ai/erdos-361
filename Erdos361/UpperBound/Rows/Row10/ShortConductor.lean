module

public import Erdos361.UpperBound.Rows.Row10.ShortGates
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A conductor from the short prefix on the order-five comparison -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row10

/-- A family has an order-`d` conductor at ceiling `C` if all multiples of `d` above
any larger scaled cutoff eventually belong to the family. -/
def HasConductor (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (d : ℕ) (C : ℝ) : Prop :=
  ∀ θ : ℝ, C < θ → ∀ᶠ n in (U : Filter ℕ),
    ∀ z : ℕ, d ∣ z → θ * ((n : ℕ) : ℝ) ≤ (z : ℝ) → z ∈ S n

/-- The short prefix with zero adjoined for Lev normalization. -/
private noncomputable def shortDonor (S : AddSubmonoid ℕ) (E : ℕ) : Finset ℕ := by
  classical
  exact insert 0 ((Finset.Icc 1 E).filter (· ∈ S))

/-- Adding zero increases the positive prefix count by one. -/
private theorem shortDonor_card (S : AddSubmonoid ℕ) (E : ℕ) :
    (shortDonor S E).card = semigroupPrefixCard S E + 1 := by
  classical
  rw [shortDonor, Finset.card_insert_of_notMem (by simp)]
  rfl

/-- Donor members belong to the submonoid and lie through the donor cutoff. -/
private theorem shortDonor_mem {S : AddSubmonoid ℕ} {E z : ℕ} (hz : z ∈ shortDonor S E) :
    z ≤ E ∧ z ∈ S := by
  classical
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact ⟨Nat.zero_le _, S.zero_mem⟩
  obtain ⟨hE, hS⟩ := Finset.mem_filter.mp hz
  exact ⟨(Finset.mem_Icc.mp hE).2, hS⟩

/-- An unshifted block normalized for Lev's theorem generates a complete tail of its
step lattice. The number of copies may be chosen separately for each member of the tail. -/
private theorem mem_of_lev_bound {S : AddSubmonoid ℕ} {X : Finset ℕ} {B d z : ℕ}
    (h0 : 0 ∈ X) (hB : B ∈ X) (hX : X ⊆ Finset.Icc 0 B) (hN : 3 ≤ X.card)
    (hXS : ∀ z ∈ X, z ∈ S) (hd : differenceStep X 0 = d) (hz : d ∣ z)
    (hγ : d * levEndpoint (B / d) X.card ≤ z) : z ∈ S := by
  obtain ⟨-, -, -, -, -, -, hfill, -⟩ := Shared.levBlock h0 hB hX hN hd
    (show (B - 0) / d = B / d by simp)
  let κ := levParameter (B / d) X.card
  let γ := d * levEndpoint (B / d) X.card
  let h := max (2 * κ) (z + γ)
  have hB1 : 1 ≤ B := by
    have hcard := Finset.card_le_card hX
    simp only [Nat.card_Icc, Nat.sub_zero] at hcard
    omega
  have hhi : z + γ ≤ h * B := (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ hB1)
  have hmem : z ∈ h • X := hfill h (le_max_left _ _) z
    (by rw [(ZMod.natCast_eq_zero_iff _ _).mpr hz, Nat.cast_zero, mul_zero])
    (by simpa only [mul_zero, zero_add] using hγ) hhi
  obtain ⟨zs, _, hzs, rfl⟩ := Reciprocal.mem_repeatedSumset.mp hmem
  exact S.list_sum_mem fun _ hx => hXS _ (hzs _ hx)

/-- A short prefix above its threshold gives a conductor at one of the admissible orders.
Neither six nor the eventual targets are divisible by that order. -/
theorem shortPrefix_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (h6 : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n) (hcl : 53 / 144 ≤ c) (hch : c ≤ 9 / 22)
    (hm : shortMass c < P (shortCutoff c)) :
    ∃ d : ℕ, 4 ≤ d ∧ d < 12 ∧ ¬ d ∣ 6 ∧ (∀ᶠ n in (U : Filter ℕ), ¬ d ∣ n) ∧
      (9 ≤ d → 3 / 8 < c) ∧ (10 ≤ d → 2 / 5 < c) ∧
      shortCeiling c d ≤ c ∧ 2 * c + shortCeiling c d ≤ 1 ∧ HasConductor U S d (shortCeiling c d) := by
  classical
  let A := shortCutoff c
  let m := P A
  let E (n : ℕ) := ⌊A * n⌋₊
  let X (n : ℕ) := shortDonor (S n) (E n)
  let B (n : ℕ) := (X n).sup id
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
  have hm0 : 0 < m := (shortMass_pos_and_cutoff_le hcl hch).1.trans hm
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hmX : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 m) := by
    simpa only [X, shortDonor_card, Nat.cast_add, Nat.cast_one, add_div, add_zero, prefixDensity]
      using (hP.tendsto A).add hone
  obtain ⟨b, -, -, hB⟩ := Shared.boundedTendsto U (fun n => (B n : ℝ) / n) 0 (A + 1) (by
    filter_upwards [hE.eventually (gt_mem_nhds (lt_add_one A))] with n hn
    exact ⟨by positivity, (div_le_div_of_nonneg_right (by exact_mod_cast hBbound n) (by positivity)).trans hn.le⟩)
  have hb : b ≤ A := le_of_tendsto_of_tendsto hB hE
    (Eventually.of_forall fun n => div_le_div_of_nonneg_right (by exact_mod_cast hBbound n) (by positivity))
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
  have htail : ∀ᶠ n in (U : Filter ℕ), ∀ z : ℕ, d ∣ z → Q n ≤ z → z ∈ S n := by
    have hlarge := Shared.eventually_block_large hP.le_atTop hmX hm0 (lo := fun _ => 0) (hi := B) hB'
    filter_upwards [hlarge, htype] with n hn htype
    exact fun z hz hzQ => mem_of_lev_bound (hX0 n) (hXB n) (hXle n) hn.2.1 (hXmem n) htype.1 hz hzQ
  have hC : C < 1 := short_conductor_lt_one hcl hch hd hk hm hb hlo hhi
  have hnDvd : ∀ᶠ n in (U : Filter ℕ), ¬ d ∣ n := by
    filter_upwards [hQ.eventually (gt_mem_nhds hC), htail, hP.omits,
      hP.le_atTop (eventually_gt_atTop 0)] with n hn htail hmiss hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [div_lt_iff₀ hnR, one_mul] at hn
    exact fun hnDvd => hmiss (htail n hnDvd (by exact_mod_cast hn.le))
  have hd6 : ¬ d ∣ 6 := by
    obtain ⟨n, hnDvd, hn6⟩ := (hnDvd.and h6).exists
    exact fun hd6 => hnDvd (hd6.trans hn6)
  have hdkpos : 0 < (d : ℝ) * k := by positivity
  have hgate := (mul_lt_mul_of_pos_left hm hdkpos).trans_le (hlo.trans hb)
  obtain ⟨hdk, hstrip1, hstrip2⟩ := short_parameter_gate hcl hch hgate
  have hddk := Nat.le_mul_of_pos_right d hk
  have hd4 : 4 ≤ d := by
    by_contra! hd'
    exact hd6 (by interval_cases d <;> decide)
  obtain ⟨hcap, hcapc, hcap2c⟩ := short_conductor_le_ceiling hcl hch hd hk hd6 hm hb hlo hhi
  refine ⟨d, hd4, hddk.trans_lt hdk, hd6, hnDvd, fun h => hstrip1 (h.trans hddk),
    fun h => hstrip2 (h.trans hddk), hcapc, hcap2c, fun θ hθ => ?_⟩
  filter_upwards [hQ.eventually (gt_mem_nhds (hcap.trans_lt hθ)), htail,
    hP.le_atTop (eventually_gt_atTop 0)] with n hn htail hnpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  rw [div_lt_iff₀ hnR] at hn
  exact fun z hz hzθ => htail z hz (by exact_mod_cast hn.le.trans hzθ)

end Erdos361.Row10
