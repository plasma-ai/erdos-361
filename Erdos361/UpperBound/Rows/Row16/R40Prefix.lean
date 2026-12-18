module

public import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conductors for a dense retained prefix in the Row 16 R40 trim -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row16

/-- The continuous upper envelope of the inclusive Lev conductor endpoints. -/
noncomputable def prefixConductorEnvelope (p z : ℝ) : ℝ := p ^ 2 / z - p + z / 4

private theorem conductor_le_envelope {p z : ℝ} {d k : ℕ} (hz : 0 < z) (hd : 0 < d)
    (hk : 0 < k) (hpack : (d : ℝ) * k * z ≤ p) :
    (k : ℝ) * (2 * p - ((k : ℝ) + 1) * d * z) ≤ prefixConductorEnvelope p z := by
  let t := (d : ℝ) * z
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht₀ : z ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hdR hz.le
  have ht : 0 < t := hz.trans_le ht₀
  have ht₁ : t ≤ p := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hh := mul_le_mul_of_nonneg_right hkR ht.le
    dsimp [t] at hh ⊢
    nlinarith only [hh, hpack]
  have hquad :
      (prefixConductorEnvelope p t -
        (k : ℝ) * (2 * p - ((k : ℝ) + 1) * d * z)) * t =
        (p - ((k : ℝ) + 1 / 2) * t) ^ 2 := by
    unfold prefixConductorEnvelope
    rw [show ((k : ℝ) + 1) * d * z = ((k : ℝ) + 1) * t by dsimp [t]; ring]
    field_simp [ht.ne']
    ring
  have hp : 0 ≤ p := (ht.trans_le ht₁).le
  have hprod : z * t ≤ p ^ 2 := by
    simpa only [pow_two] using mul_le_mul (ht₀.trans ht₁) ht₁ ht.le hp
  have hmono :
      (prefixConductorEnvelope p z - prefixConductorEnvelope p t) * (z * t) =
        (t - z) * (p ^ 2 - z * t / 4) := by
    unfold prefixConductorEnvelope
    field_simp [hz.ne', ht.ne']
    ring
  have hone : 0 ≤ (t - z) * (p ^ 2 - z * t / 4) :=
    mul_nonneg (sub_nonneg.mpr ht₀) (by nlinarith only [hprod, sq_nonneg p])
  have hs : (k : ℝ) * (2 * p - ((k : ℝ) + 1) * d * z) ≤ prefixConductorEnvelope p t :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left (hquad ▸ sq_nonneg _) ht)
  exact hs.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_left (hmono ▸ hone) (mul_pos hz ht)))

/-- If a retained prefix is denser than its proposed cost, the zero-adjoined
prefix supplies an eligible conductor and a corresponding positive Lev parameter. -/
theorem r40_densePrefix_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a p z : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hp : 0 ≤ p) (hz : 0 < z) (hgate : prefixConductorEnvelope p z < 1) (hex : z < P p) :
    ∃ d k : ℕ, 7 ≤ d ∧ 0 < k ∧ ¬ d ∣ 60 ∧ (d : ℝ) * k * z < p ∧
      LabelTail U S d 0 ((k : ℝ) * (2 * p - ((k : ℝ) + 1) * d * z)) := by
  classical
  have hmass := hz.trans hex
  let X (n : ℕ) := insert 0 ((Finset.Icc 1 ⌊p * n⌋₊).filter (· ∈ S n))
  have hX₀ (n : ℕ) : 0 ∈ X n := Finset.mem_insert_self _ _
  let L (n : ℕ) := (X n).max' ⟨0, hX₀ n⟩
  have hL (n : ℕ) : L n ∈ X n := Finset.max'_mem _ _
  have hX (n x : ℕ) (hx : x ∈ X n) : x ∈ S n ∧ x ≤ ⌊p * n⌋₊ := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨(S n).zero_mem, Nat.zero_le _⟩
    · obtain ⟨hx₁, hxS⟩ := Finset.mem_filter.mp hx
      exact ⟨hxS, (Finset.mem_Icc.mp hx₁).2⟩
  have hXE (n : ℕ) : X n ⊆ Finset.Icc 0 (L n) :=
    fun x hx => Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_max' _ _ hx⟩
  have hnpos := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨w, _, hwp, hw⟩ := Shared.boundedTendsto U (fun n => (L n : ℝ) / n) 0 p (by
    filter_upwards [hnpos] with n hn
    have hLn : (L n : ℝ) ≤ p * n :=
      (Nat.cast_le.mpr (hX n _ (hL n)).2).trans (Nat.floor_le (by positivity))
    exact ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hLn⟩)
  have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hcount : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P p)) := by
    convert (hP.tendsto p).add hone using 1
    · ext n
      have hzero : 0 ∉ (Finset.Icc 1 ⌊p * n⌋₊).filter (· ∈ S n) := by simp
      rw [show X n = insert 0 ((Finset.Icc 1 ⌊p * n⌋₊).filter (· ∈ S n)) from rfl,
        Finset.card_insert_of_notMem hzero, Nat.cast_add, add_div]
      simp only [Nat.cast_one, prefixDensity, semigroupPrefixCard]
    · simp
  have hw' : Tendsto (fun n => ((L n - 0 : ℕ) : ℝ) / n) U (𝓝 w) := by simpa using hw
  obtain ⟨d, k, _, hd, hk, _, _, hparams, hpack, _, _, hends⟩ :=
    Shared.levLimitingBlock U X (fun _ => 0) L (P p) 0 w hP.le_atTop
      (Eventually.of_forall fun n => ⟨hX₀ n, hL n, hXE n⟩) hcount hmass (by simp) hw'
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdz : (d : ℝ) * k * z < p := (mul_lt_mul_of_pos_left hex (mul_pos hdR hkR)).trans_le
    (hpack.trans hwp)
  let c := (k : ℝ) * (2 * w - ((k : ℝ) + 1) * d * P p)
  let D := (k : ℝ) * (2 * p - ((k : ℝ) + 1) * d * z)
  have hc : c ≤ D := by
    have hscale := mul_le_mul_of_nonneg_left hex.le (show (0 : ℝ) ≤ ((k : ℝ) + 1) * d by positivity)
    dsimp [c, D]
    exact mul_le_mul_of_nonneg_left (by linarith only [hscale, hwp]) hkR.le
  have hD : D < 1 := (conductor_le_envelope hz hd hk hdz.le).trans_lt hgate
  let Q (n : ℕ) := d * levEndpoint (L n / d) (X n).card
  have hQ : Tendsto (fun n => (Q n : ℝ) / n) U (𝓝 c) := by
    convert (hends 0).1 using 1
    · ext n
      simp [Q]
    · dsimp [c]
      congr 1
      ring
  have hdata : ∀ᶠ n in U, (∀ x ∈ X n, x ∈ S n) ∧ 0 ∈ X n ∧ L n ∈ X n ∧
      X n ⊆ Finset.Icc 0 (L n) ∧ differenceStep (X n) 0 = d ∧ 3 ≤ (X n).card := by
    have hlarge := Shared.eventually_block_large hP.le_atTop hcount hmass
      (lo := fun _ => 0) (hi := L) hw'
    filter_upwards [hlarge, hparams] with n hn ht_n
    exact ⟨fun x hx => (hX n x hx).1, hX₀ n, hL n, hXE n, ht_n.1, hn.2.1⟩
  have htail := labelTail_of_levEndpoint hd hP.le_atTop X L hc hdata hQ
  have hno : ¬ d ∣ 60 := by
    intro hd60
    have hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = 0 :=
      h60.mono fun n hn => (ZMod.natCast_eq_zero_iff n d).mpr (hd60.trans hn)
    exact hD.not_ge (one_le_of_labelTail_target hP hb htail)
  exact ⟨d, k, A10.seven_le_of_not_dvd_sixty hd hno, hk, hno, hdz, htail⟩

end Erdos361.Row16
