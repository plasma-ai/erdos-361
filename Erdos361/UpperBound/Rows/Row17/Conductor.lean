module

public import Erdos361.UpperBound.Rows.Row17.Reverse
public import Erdos361.Certificates.Row17Dense.Statements
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The zero-class conductor forced by a dense Row 17 prefix -/

@[expose] public section

open Filter Topology
namespace Erdos361.Row17

open Certificates.Row17Dense (ceiling)

private noncomputable def denom (x : ℝ) : ℝ := 1 + x - x ^ 2 / 4

private theorem denom_gt_one {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 2 / 5) : 1 < denom x := by
  unfold denom
  nlinarith only [mul_pos hx (show 0 < 1 - x / 4 by linarith)]

private theorem prefixCap_pos {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 2 / 5) : 0 < prefixCap x :=
  div_pos (sq_pos_of_pos hx) ((by norm_num : (0 : ℝ) < 1).trans (denom_gt_one hx hx₁))

private noncomputable def endpointCap (A t : ℝ) : ℝ := A ^ 2 / t - A + t / 4

/-- Completing the square bounds Lev's endpoint by a function of the density
in physical units and the largest possible cutoff. -/
private theorem lev_endpoint_le {A w t j : ℝ} (hw : w ≤ A) (ht : 0 < t) (hj : 0 ≤ j) :
    j * (2 * w - (j + 1) * t) ≤ endpointCap A t := by
  have hid : (endpointCap A t - j * (2 * A - (j + 1) * t)) * t =
      (A - (j + 1 / 2) * t) ^ 2 := by
    unfold endpointCap
    field_simp [ht.ne']
    ring
  have hmax : j * (2 * A - (j + 1) * t) ≤ endpointCap A t :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left (hid ▸ sq_nonneg _) ht)
  exact (mul_le_mul_of_nonneg_left (by linarith only [hw]) hj).trans hmax

private theorem endpointCap_anti {A u t : ℝ} (hu : 0 < u) (hut : u ≤ t) (ht : t ≤ A) :
    endpointCap A t ≤ endpointCap A u := by
  have ht₀ := hu.trans_le hut
  have hAt : 0 ≤ A := (ht₀.trans_le ht).le
  have hprod : u * t ≤ A ^ 2 := by
    calc
      u * t ≤ A * A := mul_le_mul (hut.trans ht) ht ht₀.le hAt
      _ = A ^ 2 := (sq A).symm
  have hpos : 0 ≤ (t - u) * (A ^ 2 - u * t / 4) :=
    mul_nonneg (sub_nonneg.mpr hut) (by nlinarith only [hprod, sq_nonneg A])
  have hid : (endpointCap A u - endpointCap A t) * (u * t) =
      (t - u) * (A ^ 2 - u * t / 4) := by
    unfold endpointCap
    field_simp [hu.ne', ht₀.ne']
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (hid ▸ hpos) (mul_pos hu ht₀))

private theorem endpointCap_at_prefix {d A : ℝ} (hd : 0 < d) (hA : 0 < A) (hA₁ : A ≤ 2 / 5) :
    endpointCap A (d * prefixCap A) = denom A / d - A + d * prefixCap A / 4 := by
  have hdA : 0 < denom A := (by norm_num : (0 : ℝ) < 1).trans (denom_gt_one hA hA₁)
  simp only [endpointCap]
  congr 2
  change A ^ 2 / (d * (A ^ 2 / denom A)) = denom A / d
  field_simp [hd.ne', hA.ne', hdA.ne']

/-- On the admissible density range the conductor ceiling decreases with the cutoff.
The difference of the prefix caps factors without differentiating. -/
private theorem endpointCap_le_ceiling {d : ℕ} {A : ℝ} (hd : 2 ≤ d)
    (hA₀ : 1 / 20 ≤ A) (hA₁ : A ≤ 2 / 5) (hspace : (d : ℝ) * prefixCap A ≤ A) :
    endpointCap A ((d : ℝ) * prefixCap A) ≤ ceiling d := by
  let x : ℝ := 1 / 20
  have hx : 0 < x := by norm_num [x]
  have hA : 0 < A := hx.trans_le hA₀
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith only [hd₂]
  have hD : 0 < denom A := (by norm_num : (0 : ℝ) < 1).trans (denom_gt_one hA hA₁)
  have hDx : 0 < denom x := by norm_num [denom, x]
  have hdiff : prefixCap A - prefixCap x =
      (A - x) * ((A + x + A*x) / (denom A * denom x)) := by
    change A ^ 2 / denom A - x ^ 2 / denom x = _
    field_simp [hD.ne', hDx.ne']
    unfold denom
    ring
  have hratio : (d : ℝ) * A / denom A ≤ 1 := by
    change (d : ℝ) * (A ^ 2 / denom A) ≤ A at hspace
    rw [← mul_div_assoc, div_le_iff₀ hD] at hspace
    rw [div_le_iff₀ hD, one_mul]
    exact le_of_mul_le_mul_left (by nlinarith only [hspace]) hA
  have hratio₂ : (A + x + A*x) / (A * denom x) ≤ 2 := by
    rw [div_le_iff₀ (mul_pos hA hDx)]
    norm_num [x, denom]
    linarith only [hA₀]
  have hprod : (d : ℝ) * ((A + x + A*x) / (denom A * denom x)) ≤ 2 := by
    have heq : (d : ℝ) * ((A + x + A*x) / (denom A * denom x)) =
        ((d : ℝ) * A / denom A) * ((A + x + A*x) / (A * denom x)) := by
      field_simp [hA.ne', hD.ne', hDx.ne']
    rw [heq]
    simpa using mul_le_mul hratio hratio₂ (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
  have hinc : (d : ℝ) * (prefixCap A - prefixCap x) ≤ 2 * (A - x) := by
    rw [hdiff, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hA₀)).trans_eq (mul_comm _ _)
  have hdenom : (denom A - denom x) / (d : ℝ) ≤ (A-x) / 2 := by
    rw [div_le_iff₀ hdpos]
    have hsq := mul_nonneg (sub_nonneg.mpr (show x ≤ A from hA₀)) (show 0 ≤ A+x by positivity)
    have hmul := mul_le_mul_of_nonneg_right hd₂ (show 0 ≤ (A-x)/2 by linarith only [hA₀])
    dsimp [denom, x] at hsq hmul ⊢
    nlinarith only [hsq, hmul]
  have hxcap : endpointCap x ((d : ℝ) * prefixCap x) = ceiling d := by
    rw [endpointCap_at_prefix hdpos hx (by norm_num [x])]
    unfold ceiling
    norm_num [denom, prefixCap, x]
    ring
  rw [← hxcap, endpointCap_at_prefix hdpos hx (by norm_num [x]),
    endpointCap_at_prefix hdpos hA hA₁]
  rw [mul_sub] at hinc
  have heq : (2 * (A - x)) / 4 = (A - x) / 2 := by ring
  have hquarter := (div_le_div_of_nonneg_right hinc (by norm_num : (0 : ℝ) ≤ 4)).trans_eq heq
  calc
    _ = denom x / d - x + (d : ℝ) * prefixCap x / 4 +
        (denom A - denom x) / d + ((d : ℝ) * prefixCap A - (d : ℝ) * prefixCap x) / 4 -
        (A - x) := by ring
    _ ≤ _ := by linarith only [hdenom, hquarter]

/-- A retained prefix above the dense cap gives a zero-class conductor at one of
the orders checked by the Row 17 dense-prefix certificate. -/
theorem densePrefix_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a A : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hA₀ : 1 / 20 ≤ A) (hA₁ : A ≤ 2 / 5) (hex : prefixCap A < P A) :
    ∃ d : ℕ, 7 ≤ d ∧ d ≤ 20 ∧ ¬ d ∣ 60 ∧ LabelTail U S d 0 (ceiling d) := by
  classical
  have hA : 0 < A := by linarith only [hA₀]
  have hp := prefixCap_pos hA hA₁
  have hPA := hp.trans hex
  let X (n : ℕ) := insert 0 ((Finset.Icc 1 ⌊A * n⌋₊).filter (· ∈ S n))
  have hX₀ (n : ℕ) : 0 ∈ X n := Finset.mem_insert_self _ _
  let L (n : ℕ) := (X n).max' ⟨0, hX₀ n⟩
  have hL (n : ℕ) : L n ∈ X n := Finset.max'_mem _ _
  have hX (n z : ℕ) (hz : z ∈ X n) : z ∈ S n ∧ z ≤ ⌊A * n⌋₊ := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨(S n).zero_mem, Nat.zero_le _⟩
    · obtain ⟨hz₁, hzS⟩ := Finset.mem_filter.mp hz
      exact ⟨hzS, (Finset.mem_Icc.mp hz₁).2⟩
  have hXE (n : ℕ) : X n ⊆ Finset.Icc 0 (L n) :=
    fun z hz => Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_max' _ _ hz⟩
  have hnpos := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨w, _, hwA, hw⟩ := Shared.boundedTendsto U (fun n => (L n : ℝ) / n) 0 A (by
    filter_upwards [hnpos] with n hn
    have hLn : (L n : ℝ) ≤ A * n :=
      (Nat.cast_le.mpr (hX n _ (hL n)).2).trans (Nat.floor_le (by positivity))
    exact ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hLn⟩)
  have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hcount : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P A)) := by
    convert (hP.tendsto A).add hone using 1
    · ext n
      have hzero : 0 ∉ (Finset.Icc 1 ⌊A * n⌋₊).filter (· ∈ S n) := by simp
      rw [show X n = insert 0 ((Finset.Icc 1 ⌊A * n⌋₊).filter (· ∈ S n)) from rfl,
        Finset.card_insert_of_notMem hzero, Nat.cast_add, add_div]
      simp only [Nat.cast_one, prefixDensity, semigroupPrefixCard]
    · simp
  have hw' : Tendsto (fun n => ((L n - 0 : ℕ) : ℝ) / n) U (𝓝 w) := by simpa using hw
  obtain ⟨d, j, _, hd, hj, _, _, hparams, hpack, _, _, hends⟩ :=
    Shared.levLimitingBlock U X (fun _ => 0) L (P A) 0 w hP.le_atTop
      (Eventually.of_forall fun n => ⟨hX₀ n, hL n, hXE n⟩) hcount hPA (by simp) hw'
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  let t := (d : ℝ) * P A
  have ht : 0 < t := mul_pos hdpos hPA
  have htA : t ≤ A := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hle := mul_le_mul_of_nonneg_right hj' ht.le
    change (d : ℝ) * P A ≤ A
    nlinarith only [hle, hpack, hwA]
  have htP : (d : ℝ) * prefixCap A < t := mul_lt_mul_of_pos_left hex hdpos
  let C := (j : ℝ) * (2 * w - ((j : ℝ) + 1) * t)
  have hC : C ≤ endpointCap A t := lev_endpoint_le hwA ht (Nat.cast_nonneg j)
  have hC₁ : C < 1 := by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hprec : prefixCap A ≤ t := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hd₁ hp.le).trans htP.le
    have hcap := endpointCap_anti hp hprec htA
    have heq := endpointCap_at_prefix (d := 1) (by norm_num) hA hA₁
    norm_num only [one_mul, div_one] at heq
    rw [heq] at hcap
    have hsq : prefixCap A < A ^ 2 :=
      div_lt_self (sq_pos_of_pos hA) (denom_gt_one hA hA₁)
    unfold denom at hcap
    linarith only [hC, hcap, hsq]
  have hd20 : d ≤ 20 := by
    have hspace : (d : ℝ) * prefixCap A < A := htP.trans_le htA
    have hD : 0 < denom A := (by norm_num : (0 : ℝ) < 1).trans (denom_gt_one hA hA₁)
    change (d : ℝ) * (A ^ 2 / denom A) < A at hspace
    rw [← mul_div_assoc, div_lt_iff₀ hD] at hspace
    by_contra! h
    have hbig : (21 : ℝ) ≤ d := by exact_mod_cast h
    have hle := mul_le_mul_of_nonneg_right hbig (sq_nonneg A)
    have hD' : denom A < 21 * A := by
      unfold denom
      nlinarith only [hA₀, sq_pos_of_pos hA]
    nlinarith only [hspace, hle, mul_lt_mul_of_pos_left hD' hA]
  let Q (n : ℕ) := d * levEndpoint (L n / d) (X n).card
  have hQ : Tendsto (fun n => (Q n : ℝ) / n) U (𝓝 C) := by
    convert (hends 0).1 using 1
    · ext n
      simp [Q]
    · dsimp [C, t]
      congr 1
      ring
  have hdata : ∀ᶠ n in U, (∀ z ∈ X n, z ∈ S n) ∧ 0 ∈ X n ∧ L n ∈ X n ∧
      X n ⊆ Finset.Icc 0 (L n) ∧ differenceStep (X n) 0 = d ∧ 3 ≤ (X n).card := by
    have hlarge := Shared.eventually_block_large hP.le_atTop hcount hPA
      (lo := fun _ => 0) (hi := L) hw'
    filter_upwards [hlarge, hparams] with n hn ht_n
    exact ⟨fun z hz => (hX n z hz).1, hX₀ n, hL n, hXE n, ht_n.1, hn.2.1⟩
  have hno : ¬ d ∣ 60 := by
    intro hd60
    have hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = 0 :=
      h60.mono fun n hn => (ZMod.natCast_eq_zero_iff n d).mpr (hd60.trans hn)
    exact hC₁.not_ge (one_le_of_labelTail_target hP hb
      (labelTail_of_levEndpoint hd hP.le_atTop X L le_rfl hdata hQ))
  have hd₇ := A10.seven_le_of_not_dvd_sixty hd hno
  have hb : C ≤ ceiling d := hC.trans
    ((endpointCap_anti (mul_pos hdpos hp) htP.le htA).trans
      (endpointCap_le_ceiling (by omega : 2 ≤ d) hA₀ hA₁ (htP.le.trans htA)))
  exact ⟨d, hd₇, hd20, hno, labelTail_of_levEndpoint hd hP.le_atTop X L hb hdata hQ⟩

end Erdos361.Row17
