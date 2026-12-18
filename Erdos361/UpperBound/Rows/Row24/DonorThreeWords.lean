module

public import Erdos361.UpperBound.Rows.Row24.DonorThreeRank
public import Erdos361.UpperBound.Rows.Row24.PackingRows
import Erdos361.Reciprocal.LevLifts
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-! # Words containing copies of the Row 24 short donor

The strict cutoff bounds put each prescribed power of the actual donor into its quotient
support. The donor's upper span bound forces its label set to occupy at least one quarter of
that quotient.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row24

open Certificates.Row24Signed (ThreeWord)
open OpenMathAgents (sumFinset)
open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem mul_card_le_donor_labels {e lo hi : ℕ} (he : 0 < e) (X : Finset ℕ)
    (hX : X ⊆ Finset.Icc lo hi) :
    e * X.card ≤ (X.image (fun z : ℕ => (z : ZMod e))).card * (hi - lo + e) := by
  classical
  let cast : ℕ → ZMod e := Nat.cast
  change _ ≤ (X.image cast).card * (hi - lo + e)
  rw [Finset.card_eq_sum_card_image cast X, Finset.mul_sum]
  refine le_trans (b := ∑ ℓ ∈ X.image cast, (hi - lo + e))
    (Finset.sum_le_sum fun ℓ _ => ?_) (le_of_eq (by
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl))
  exact card_mul_le_of_same_label he _ ℓ fun z hz => by
    obtain ⟨hmem, hclass⟩ := Finset.mem_filter.mp hz
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hX hmem)
    exact ⟨hlo, hhi, hclass⟩

private theorem sumFinset_label_powers {e k : ℕ} [NeZero e] (C : Finset (ZMod e)) (r : Fin k → ℕ) :
    sumFinset (fun i => r i • C) = (∑ i, r i) • C := by
  induction k with
  | zero => simp [OpenMathAgents.sumFinset, Finset.singleton_zero]
  | succ k ih =>
    rw [OpenMathAgents.sumFinset, ih, Fin.sum_univ_castSucc, add_nsmul]

/-- A word with surplus and specified donor-copy counts yields an actual quotient with
the donor density, rank bound and an omitted target label. -/
theorem packingWord_donor_labels (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha : 0 < a) {v b : ℝ} (hp : 0 < P v)
    {y : ℕ → ℕ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊v * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊v * n⌋₊) (leastPositive (S n)) = 1)
    {k : ℕ} (hk' : 2 ≤ k)
    (r : Fin k → ℕ) (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) (hReach : ∀ i, r i * b < t i)
    (hB : ∑ i, t i ≤ 1 + a) (hexcess : a < ∑ i, windowMass P a (t i)) :
    ∃ (e : ℕ) (β : ZMod e) (_ : NeZero e) (C : Finset (ZMod e)), 8 ≤ e ∧ β ≠ 0 ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = β) ∧
      (∀ᶠ n in U, ∀ z ∈ prefixMembers (S n) ⌊v * n⌋₊, (z : ZMod e) ∈ C) ∧
      0 ∈ C ∧ (∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ x ∈ C, x ∉ K) ∧
      (e : ℝ) * P v ≤ C.card * (b - a) ∧
      (∑ i, (r i • C).card) + 2 ≤ e + k ∧ β ∉ (∑ i, r i) • C := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  have hx := leastPositive_actualPeriod hP ha
  have hn₀ := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨T, -, hT, hBud, hNest, -⟩ := inwardTrim U S P x a (fun n => n) 1 k t
    hP.toIsProfile hx (tendsto_natCast_div_self hP.le_atTop) (by linarith) ht hB
  obtain ⟨e, β, A, he, hb, hA, -, hmiss, -, hrank, -, -⟩ :=
    surplusWord hP h420 hx hk' hT hBud (fun i j h => Eventually.of_forall (hNest i j h)) hexcess
  have he₀ : 0 < e := by omega
  let _ : NeZero e := ⟨he₀.ne'⟩
  let X (n : ℕ) := prefixMembers (S n) ⌊v * n⌋₊
  have hD : ∀ᶠ n in U, x n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n) ∧ differenceStep (X n) (x n) = 1 := by
    filter_upwards [hdata, (hP.tendsto v).eventually (lt_mem_nhds hp)] with n hn hmass
    have hne : (X n).Nonempty := by
      by_contra hne
      have hc := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      change 0 < ((X n).card : ℝ) / n at hmass
      rw [hc, Nat.cast_zero, zero_div] at hmass
      exact (lt_irrefl 0) hmass
    exact ⟨(prefixMembers_extremes hne).1, hn.1, hn.2⟩
  obtain ⟨C, hC⟩ := exists_eventually_eq_of_finite U (fun n => (X n).image (fun z : ℕ => (z : ZMod e)))
  have hwidth : Tendsto (fun n => ((y n - x n : ℕ) : ℝ) / n) U (𝓝 (b - a)) := by
    refine (hy.sub hP.scale).congr' ?_
    filter_upwards [hD] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.1 hn.1)).2, sub_div]
  have hden : (e : ℝ) * P v ≤ C.card * (b - a + 0) := by
    have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P v)) := hP.tendsto _
    have herr := (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
    refine le_of_tendsto_of_tendsto (hmass.const_mul (e : ℝ))
      ((hwidth.add herr).const_mul (C.card : ℝ)) ?_
    filter_upwards [hD, hC, hn₀] with n hn hc hn0
    have hc' := mul_card_le_donor_labels he₀ (X n) hn.2.1
    rw [hc] at hc'
    have hc'' : (e : ℝ) * ((X n).card : ℝ) ≤ C.card * (((y n - x n : ℕ) : ℝ) + e) := by
      exact_mod_cast hc'
    rw [← add_div, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc'' (Nat.cast_nonneg _)
  have htop (i : Fin k) : ∀ᶠ n in U, r i * y n ≤ T i n := by
    have hlim : Tendsto (fun n => ((r i * y n : ℕ) : ℝ) / n) U (𝓝 (r i * b)) := by
      simpa only [Nat.cast_mul, mul_div_assoc] using hy.const_mul (r i : ℝ)
    filter_upwards [hlim.eventually_lt (hT i) (hReach i), hn₀] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_div_iff_of_pos_right hn'] at h
    exact_mod_cast h.le
  obtain ⟨n, ⟨hex, -, hAn⟩, hc, hDn, htopn⟩ :=
    (hA.and (hC.and (hD.and (eventually_all.mpr htop)))).exists
  have hmin : x n ∈ X n := hDn.1
  have hC₀ : (0 : ZMod e) ∈ C := by
    rw [← hc]
    exact Finset.mem_image.mpr ⟨x n, hmin, (ZMod.natCast_eq_zero_iff _ _).mpr hex⟩
  have hgen (K : AddSubgroup (ZMod e)) (hK : K ≠ ⊤) : ∃ z ∈ C, z ∉ K := by
    by_contra! h
    rw [← hc] at h
    exact Row6.donor_labels_not_in_proper_subgroup (X n) hmin hDn.2.2 hK h
  have hsub (i : Fin k) : r i • C ⊆ A i := by
    rw [← hc, ← Reciprocal.image_repeatedSumset, ← hAn i]
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have huS := Anchors.mem_of_mem_nsmul (fun v hv => (mem_prefixMembers.mp hv).2) hu
    have huT : u ≤ T i n := by
      have h := (Finset.mem_Icc.mp (Anchors.nsmul_subset_Icc hDn.2.1 (r i) hu)).2
      have hxT := (Finset.mem_Icc.mp (hDn.2.1 hmin)).2
      rw [← Nat.mul_add, Nat.add_sub_of_le hxT] at h
      exact h.trans (htopn i)
    exact Finset.mem_image.mpr ⟨(u : ZMod (x n)), natCast_mem_rowResidues huS huT, ZMod.cast_natCast hex u⟩
  have hcounts : (∑ i, (r i • C).card) ≤ ∑ i, (A i).card :=
    Finset.sum_le_sum fun i _ => Finset.card_le_card (hsub i)
  have htarget : ∀ᶠ n : ℕ in U, (n : ZMod e) = β := hA.mono fun _ hn => hn.2.1
  have hlabels : ∀ᶠ n in U, ∀ z ∈ X n, (z : ZMod e) ∈ C := hC.mono fun n hc z hz => by
    rw [← hc]
    exact Finset.mem_image_of_mem _ hz
  refine ⟨e, β, inferInstance, C, he, hb, htarget, hlabels, hC₀, hgen,
    by simpa only [add_zero] using hden, by omega, ?_⟩
  rw [← sumFinset_label_powers]
  intro h
  obtain ⟨f, hf, hf'⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp h
  exact hmiss ((OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨f, fun i => hsub i (hf i), hf'⟩)

/-- Each of the seven parameter-three copy shapes bounds the word by one period. -/
theorem threeWord_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) {v b : ℝ} (hp : 0 < P v) (hw : b - a ≤ 4 * P v)
    {y : ℕ → ℕ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊v * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊v * n⌋₊) (leastPositive (S n)) = 1)
    {k : ℕ} (shape : ThreeWord) (r : Fin k → ℕ) (hr : List.ofFn r = shape.copies)
    (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) (hReach : ∀ i, r i * b < t i)
    (hB : ∑ i, t i ≤ 1 + a) : ∑ i, windowMass P a (t i) ≤ a := by
  by_contra! hex
  have hk : k = shape.copies.length := by simpa using congrArg List.length hr
  have hk₂ : 2 ≤ k := by rw [hk]; cases shape <;> decide
  obtain ⟨e, β, he₀, C, he, hb, htarget, -, h0, hgen, hden, hrank, hmiss⟩ :=
    packingWord_donor_labels hP h420 ha hp hy hdata hk₂ r t ht hReach hB hex
  let _ : NeZero e := he₀
  obtain ⟨n, hnb, hn⟩ := (htarget.and h420).exists
  have hcard : e ≤ 4 * C.card := by
    have hcard' : (e : ℝ) ≤ 4 * C.card := by
      apply le_of_mul_le_mul_right ?_ hp
      have h := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) C.card)
      linarith only [hden, h]
    exact_mod_cast hcard'
  apply threeWord_rank shape C h0 hgen he hn (by rwa [hnb]) hcard
  · rw [← hr, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
    exact hrank
  · rw [hnb, ← hr, List.sum_ofFn]
    exact hmiss

end Erdos361.Row24
