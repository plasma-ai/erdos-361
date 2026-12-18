module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.Reciprocal.LevLifts
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Rows.Row6.O2K3Rank
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Words containing copies of a parameter-three donor

When the cutoff of a slot lies strictly above `r b`, it contains all `r`-fold sums of the
actual donor. A word with positive surplus would therefore realize the prohibited quotient
ranks for copy counts `(1,1,1,2)`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

open OpenMathAgents (sumFinset)
open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem mul_card_le_donor_labels {e lo hi : ℕ} (he : 0 < e) (X : Finset ℕ)
    (hX : X ⊆ Finset.Icc lo hi) :
    e * X.card ≤ (X.image (fun z : ℕ => (z : ZMod e))).card * (hi - lo + e) := by
  classical
  let cast : ℕ → ZMod e := Nat.cast
  rw [Finset.card_eq_sum_card_image cast X, Finset.mul_sum]
  change _ ≤ (X.image cast).card * (hi - lo + e)
  calc
    (∑ ℓ ∈ X.image cast, e * (X.filter fun z => cast z = ℓ).card) ≤
        ∑ _ℓ ∈ X.image cast, (hi - lo + e) := by
      refine Finset.sum_le_sum fun ℓ _ => ?_
      exact card_mul_le_of_same_label he _ ℓ fun z hz => by
        obtain ⟨hmem, hclass⟩ := Finset.mem_filter.mp hz
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hX hmem)
        exact ⟨hlo, hhi, hclass⟩
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

private theorem sumFinset_label_powers {e k : ℕ} [NeZero e] (C : Finset (ZMod e)) (r : Fin k → ℕ) :
    sumFinset (fun i => r i • C) = (∑ i, r i) • C := by
  induction k with
  | zero => simp [OpenMathAgents.sumFinset, Finset.singleton_zero]
  | succ k ih =>
    rw [OpenMathAgents.sumFinset, ih, Fin.sum_univ_castSucc, add_nsmul]

/-- A word with surplus and specified donor-copy counts yields an actual quotient with
the donor density, rank bound and an omitted target label. -/
theorem o2_word_donor_labels (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 0 < a) (D : O2Donor U S P a) (hd : D.d = 1)
    {k : ℕ} (hk' : 2 ≤ k)
    (r : Fin k → ℕ) (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) (hReach : ∀ i, r i * D.b < t i)
    (hB : ∑ i, t i ≤ 1 + a) (hexcess : a < ∑ i, windowMass P a (t i)) :
    ∃ (e n : ℕ) (_ : NeZero e) (C : Finset (ZMod e)), 8 ≤ e ∧ 4620 ∣ n ∧ (n : ZMod e) ≠ 0 ∧
      0 ∈ C ∧ (∀ K : AddSubgroup (ZMod e), K ≠ ⊤ → ∃ x ∈ C, x ∉ K) ∧
      (e : ℝ) * P (37 / 84 - 3 * a) ≤ C.card * (D.b - a) ∧
      (∑ i, (r i • C).card) + 2 ≤ e + k ∧ (n : ZMod e) ∉ (∑ i, r i) • C := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  have hx := leastPositive_actualPeriod hP ha
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hn₀ := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨T, -, hT, hBud, hNest, -⟩ := inwardTrim U S P x a (fun n => n) 1 k t
    hP.toIsProfile hx (tendsto_natCast_div_self hP.le_atTop) (by linarith) ht hB
  obtain ⟨e, β, A, he, hb, hA, -, hmiss, -, hrank, -, -⟩ :=
    surplusWord hP h420 hx hk' hT hBud (fun i j h => Eventually.of_forall (hNest i j h)) hexcess
  have he₀ : 0 < e := by omega
  let _ : NeZero e := ⟨he₀.ne'⟩
  let X (n : ℕ) := prefixMembers (S n) ⌊(37 / 84 - 3 * a) * n⌋₊
  obtain ⟨C, hC⟩ := exists_eventually_eq_of_finite U (fun n => (X n).image (fun z : ℕ => (z : ZMod e)))
  have hwidth : Tendsto (fun n => ((D.top n - x n : ℕ) : ℝ) / n) U (𝓝 (D.b - a)) := by
    refine (D.top_limit.sub hP.scale).congr' ?_
    filter_upwards [D.members] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2 hn.2.1)).1, sub_div]
  have hden : (e : ℝ) * P (37 / 84 - 3 * a) ≤ C.card * (D.b - a + 0) := by
    have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P (37 / 84 - 3 * a))) := hP.tendsto _
    have herr := (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
    refine le_of_tendsto_of_tendsto (hmass.const_mul (e : ℝ))
      ((hwidth.add herr).const_mul (C.card : ℝ)) ?_
    filter_upwards [D.members, hC, hn₀] with n hn hc hn0
    have hc' := mul_card_le_donor_labels he₀ (X n) hn.2.2
    rw [hc] at hc'
    have hc'' : (e : ℝ) * ((X n).card : ℝ) ≤ C.card * (((D.top n - x n : ℕ) : ℝ) + e) := by
      exact_mod_cast hc'
    rw [← add_div, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc'' (Nat.cast_nonneg _)
  have htop (i : Fin k) : ∀ᶠ n in U, r i * D.top n ≤ T i n := by
    have hlim : Tendsto (fun n => ((r i * D.top n : ℕ) : ℝ) / n) U (𝓝 (r i * D.b)) := by
      simpa only [Nat.cast_mul, mul_div_assoc] using D.top_limit.const_mul (r i : ℝ)
    filter_upwards [hlim.eventually_lt (hT i) (hReach i), hn₀] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_div_iff_of_pos_right hn'] at h
    exact_mod_cast h.le
  obtain ⟨n, ⟨hex, hnb, hAn⟩, hc, hD, hstep, htopn, hnD⟩ :=
    (hA.and (hC.and (D.members.and (D.step_const.and ((eventually_all.mpr htop).and hclass))))).exists
  have hmin : x n ∈ X n := hD.1
  have hC₀ : (0 : ZMod e) ∈ C := by
    rw [← hc]
    exact Finset.mem_image.mpr ⟨x n, hmin, (ZMod.natCast_eq_zero_iff _ _).mpr hex⟩
  have hgen (K : AddSubgroup (ZMod e)) (hK : K ≠ ⊤) : ∃ z ∈ C, z ∉ K := by
    by_contra! h
    rw [← hc] at h
    exact donor_labels_not_in_proper_subgroup (X n) hmin (hstep.trans hd) hK h
  have hsub (i : Fin k) : r i • C ⊆ A i := by
    rw [← hc, ← Reciprocal.image_repeatedSumset, ← hAn i]
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    have huS := Anchors.mem_of_mem_nsmul (fun v hv => (mem_prefixMembers.mp hv).2) hu
    have huT : u ≤ T i n := by
      have h := (Finset.mem_Icc.mp (Anchors.nsmul_subset_Icc hD.2.2 (r i) hu)).2
      have hxT := (Finset.mem_Icc.mp (hD.2.2 hmin)).2
      rw [← Nat.mul_add, Nat.add_sub_of_le hxT] at h
      exact h.trans (htopn i)
    exact Finset.mem_image.mpr ⟨(u : ZMod (x n)), natCast_mem_rowResidues huS huT, ZMod.cast_natCast hex u⟩
  have hcounts : (∑ i, (r i • C).card) ≤ ∑ i, (A i).card :=
    Finset.sum_le_sum fun i _ => Finset.card_le_card (hsub i)
  have hn' : (n : ZMod e) ≠ 0 := by rwa [hnb]
  refine ⟨e, n, inferInstance, C, he, hnD, hn', hC₀, hgen, by simpa only [add_zero] using hden,
    by omega, ?_⟩
  rw [← sumFinset_label_powers, hnb]
  intro h
  obtain ⟨f, hf, hf'⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp h
  exact hmiss ((OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨f, fun i => hsub i (hf i), hf'⟩)

/-- The four-slot word with copy counts `(1,1,1,2)` is bounded by the least period. -/
theorem o2_k3_word_four (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 0 < a) (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 3)
    (hp : 0 < P (37 / 84 - 3 * a)) {u v : ℝ} (hu : D.b < u) (hv : 2 * D.b < v)
    (hB : 3 * u + v ≤ 1 + a) : 3 * windowMass P a u + windowMass P a v ≤ a := by
  by_contra! h
  have hb := ha.trans_le D.b_ge
  obtain ⟨e, n, he₀, C, he, hn, hn', h0, hgen, hden, hrank, hmiss⟩ :=
    o2_word_donor_labels hP hclass ha D hd (by norm_num : 2 ≤ 4) ![1, 1, 1, 2] ![u, u, u, v]
      (by intro i; fin_cases i <;> simp <;> linarith)
      (by intro i; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four]; linarith)
      (by simp [Fin.sum_univ_four]; linarith)
  let _ : NeZero e := he₀
  have hspan := D.span_hi
  norm_num [hd, hk] at hspan
  have hcard : e ≤ 4 * C.card := by
    have hcard' : (e : ℝ) ≤ 4 * C.card := by
      apply le_of_mul_le_mul_right ?_ hp
      have h := mul_le_mul_of_nonneg_left hspan (Nat.cast_nonneg (α := ℝ) C.card)
      linarith only [hden, h]
    exact_mod_cast hcard'
  simp [Fin.sum_univ_four] at hrank hmiss
  exact k3_rank_four C h0 hgen he hn hn' hcard (by omega) hmiss

end Erdos361.Row6
