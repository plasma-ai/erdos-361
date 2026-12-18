module

public import Erdos361.UpperBound.Outer.Bands.Mixed
public import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The mixed four-slot count in the high P8 range -/

@[expose] public section

open Filter Topology

namespace Erdos361.A10

open Shared

/-- Choose integer top and short cutoffs for three top slots and one short slot. -/
theorem exists_mixedFourCutoffs {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y u v : ℝ} {x : ℕ → ℕ} (hP : StandingProfile l S P a) (hx : IsActualPeriod l S x Y)
    (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 3 * v + u ≤ 1 + Y) :
    ∃ V U : ℕ → ℕ, (∀ n, U n ≤ V n) ∧ (∀ n, (U n : ℝ) ≤ u * n) ∧
      Tendsto (fun n => (V n : ℝ) / n) l (𝓝 v) ∧
      Tendsto (fun n => (U n : ℝ) / n) l (𝓝 u) ∧
      (∀ᶠ n in l, 3 * V n + U n < n + x n) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (V n)).card : ℝ) / n)
        l (𝓝 (windowMass P Y v)) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (U n)).card : ℝ) / n)
        l (𝓝 (windowMass P Y u)) := by
  let cuts : Fin 4 → ℝ := ![v, v, v, u]
  have hpos : ∀ᶠ n : ℕ in l, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_const_nhds.congr' (hpos.mono fun n hn =>
      (div_self (by exact_mod_cast hn.ne')).symm)
  obtain ⟨T, hbelow, hlim, hbud, hord, hmass⟩ := Shared.inwardTrim l S P x Y id 1 4 cuts
    hP.toIsProfile hx hone (by linarith [hx.pos])
    (by intro i; fin_cases i <;> simp [cuts, hu, hu.trans huv])
    (by simp [cuts, Fin.sum_univ_four]; linarith)
  have hT1 (n : ℕ) : T 1 n = T 0 n := le_antisymm
    (hord 1 0 (by simp [cuts]) n) (hord 0 1 (by simp [cuts]) n)
  have hT2 (n : ℕ) : T 2 n = T 0 n := le_antisymm
    (hord 2 0 (by simp [cuts]) n) (hord 0 2 (by simp [cuts]) n)
  refine ⟨T 0, T 3, hord 3 0 (by simpa [cuts] using huv), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [cuts] using hbelow 3
  · simpa [cuts] using hlim 0
  · simpa [cuts] using hlim 3
  · filter_upwards [hbud] with n hn
    simp only [Fin.sum_univ_four, hT1 n, hT2 n, id_eq] at hn
    omega
  · simpa [cuts] using hmass 0
  · simpa [cuts] using hmass 3

/-- The occupied quotient labels of one projected window. -/
noncomputable def mixedLabels (S : AddSubmonoid ℕ) (x T e : ℕ) : Finset (ZMod e) :=
  (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)

/-- Monotonicity of the label sets in the cutoff. -/
theorem mixedLabels_mono (S : AddSubmonoid ℕ) (x e : ℕ) {U V : ℕ} (hUV : U ≤ V) :
    mixedLabels S x U e ⊆ mixedLabels S x V e :=
  Finset.image_subset_image (rowResidues_mono S x hUV)

/-- A fixed mixed word gives the common four-slot ranks used in the two high P8 counts. -/
theorem exists_mixedFourRanks {S : AddSubmonoid ℕ} {n x U V : ℕ} (hno : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hbud : 3 * V + U < n + x) :
    ∃ e : ℕ, e ∣ x ∧ ¬ e ∣ n ∧ 0 < e ∧
      1 ≤ (mixedLabels S x U e).card ∧
      3 * (mixedLabels S x V e).card + (mixedLabels S x U e).card ≤ e + 2 ∧
      (rowResidues S x V).card * e ≤ (mixedLabels S x V e).card * x ∧
      (rowResidues S x U).card * e ≤ (mixedLabels S x U e).card * x := by
  obtain ⟨e, he, hne, he₀, hV, hU, hsum, hcardV, hcardU⟩ :=
    exists_mixedRowRanks hno hxS hx (Y := V) (Z := U) (r := 3) (u := 1)
      (by decide) (by decide) (by simpa only [one_mul] using hbud)
  refine ⟨e, he, hne, he₀, hU, ?_, hcardV, hcardU⟩
  unfold mixedLabels
  omega

/-- On the top window, each old label has one period of sites and each new label only the
strip above the shorter cutoff. The error is bounded by one site per occupied label. -/
theorem mixed_top_card {S : AddSubmonoid ℕ} {x U V e : ℕ} (hxS : x ∈ S)
    (hx : 0 < x) (he : 0 < e) (hex : e ∣ x) (hUV : U ≤ V) :
    let k₀ := (mixedLabels S x V e).card
    let k₁ := (mixedLabels S x U e).card
    ((rowResidues S x V).card : ℝ) * e ≤ x * k₁ + (V - U : ℝ) * (k₀ - k₁) + e * k₀ := by
  classical
  let R := rowResidues S x V
  let A := mixedLabels S x V e
  let B := mixedLabels S x U e
  let ψ := (ZMod.cast : ZMod x → ZMod e)
  let F := fun c => (windowFiber S x e V c).card
  have hsub : B ⊆ A := mixedLabels_mono S x e hUV
  have hmaps : (R : Set (ZMod x)).MapsTo ψ A := fun z hz => Finset.mem_image_of_mem _ hz
  have hsum : R.card = ∑ c ∈ A, F c :=
    (Finset.card_eq_sum_card_fiberwise hmaps).trans
      (Finset.sum_congr rfl fun c _ => (card_windowFiber_eq_card_rowResidues_filter hxS hx hex c).symm)
  have hOld (c : ZMod e) : (F c : ℝ) * e ≤ x + e := by
    have h := card_mul_le_of_same_label (lo := V + 1 - x) (hi := V) he
      (windowFiber S x e V c) c (by
        intro z hz
        obtain ⟨hzW, hzC, _⟩ := Finset.mem_filter.mp hz
        obtain ⟨hz₁, hz₂⟩ := mem_lastWindow.mp hzW
        exact ⟨by omega, hz₁, hzC⟩)
    rw [Nat.mul_comm] at h
    have h' : F c * e ≤ x + e := by dsimp [F]; omega
    exact_mod_cast h'
  have hNew {c : ZMod e} (hc : c ∈ A \ B) : (F c : ℝ) * e ≤ (V - U : ℝ) + e := by
    have h := card_mul_le_of_same_label (lo := U) (hi := V) he (windowFiber S x e V c) c (by
      intro z hz
      obtain ⟨hzW, hzC, hzS⟩ := Finset.mem_filter.mp hz
      have hz₁ := (mem_lastWindow.mp hzW).1
      refine ⟨?_, hz₁, hzC⟩
      by_contra! hn
      apply (Finset.mem_sdiff.mp hc).2
      exact Finset.mem_image.mpr ⟨(z : ZMod x), natCast_mem_rowResidues hzS hn.le,
        (ZMod.cast_natCast hex z).trans hzC⟩)
    rw [Nat.mul_comm] at h
    have h' : (F c : ℝ) * e ≤ ((V - U : ℕ) : ℝ) + e := by exact_mod_cast h
    rwa [Nat.cast_sub hUV] at h'
  have hB := Finset.sum_le_sum (s := B) fun c _ => hOld c
  have hAB := Finset.sum_le_sum (s := A \ B) fun _ hc => hNew hc
  simp only [Finset.sum_const, nsmul_eq_mul] at hB hAB
  have hreal : (R.card : ℝ) * e =
      (∑ c ∈ A \ B, (F c : ℝ) * e) + ∑ c ∈ B, (F c : ℝ) * e := by
    rw [hsum, Nat.cast_sum, Finset.sum_mul]
    exact (Finset.sum_sdiff hsub).symm
  have hcard : ((A \ B).card : ℝ) = (A.card : ℝ) - B.card := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  change (R.card : ℝ) * e ≤ x * B.card + (V - U : ℝ) * (A.card - B.card) + e * A.card
  rw [hreal]
  rw [hcard] at hAB
  linarith

/-- The mixed rank data at one target and the two window cutoffs. -/
def MixedFourRanks (S : AddSubmonoid ℕ) (n x U V e : ℕ) : Prop :=
  e ∣ x ∧ ¬ e ∣ n ∧ 0 < e ∧
    1 ≤ (mixedLabels S x U e).card ∧
    3 * (mixedLabels S x V e).card + (mixedLabels S x U e).card ≤ e + 2 ∧
    (rowResidues S x V).card * e ≤ (mixedLabels S x V e).card * x ∧
    (rowResidues S x U).card * e ≤ (mixedLabels S x U e).card * x

/-- Choose a mixed order at each target whose cutoffs satisfy the four-slot budget. -/
theorem exists_mixedFourProfile {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y : ℝ} {x U V : ℕ → ℕ} (hP : StandingProfile l S P a)
    (hx : IsActualPeriod l S x Y) (hUV : ∀ᶠ n in l, 3 * V n + U n < n + x n) :
    ∃ e : ℕ → ℕ, ∀ᶠ n in l, MixedFourRanks (S n) n (x n) (U n) (V n) (e n) := by
  have hx₀ := hx.tendsto.eventually (lt_mem_nhds hx.pos)
  have hE : ∀ᶠ n in l, ∃ e, MixedFourRanks (S n) n (x n) (U n) (V n) e := by
    filter_upwards [hP.omits, hx.mem, hx₀, hUV] with n hn hxS hx hnUV
    have hx' : 0 < x n := by
      by_contra! h
      have he : x n = 0 := Nat.eq_zero_of_le_zero h
      simp [he] at hx
    exact exists_mixedFourRanks hn hxS hx' hnUV
  exact ⟨fun n => Classical.epsilon (MixedFourRanks (S n) n (x n) (U n) (V n)),
    hE.mono fun _ hn => Classical.epsilon_spec hn⟩

/-- A mixed index either stabilizes or diverges on an ultrafilter. -/
theorem mixed_const_or_tendsto (U : Ultrafilter ℕ) (e : ℕ → ℕ) :
    (∃ d, ∀ᶠ n in U, e n = d) ∨ Tendsto e (U : Filter ℕ) atTop := by
  by_cases h : ∃ J : ℕ, ∀ᶠ n in U, e n ≤ J
  · obtain ⟨J, hJ⟩ := h
    obtain ⟨d, _, hd⟩ := Shared.boundedEventuallyConst U e J hJ
    exact Or.inl ⟨d, hd⟩
  · refine Or.inr (tendsto_atTop.mpr fun J => ?_)
    rcases U.em (fun n => e n ≤ J) with hle | hgt
    · exact (h ⟨J, hle⟩).elim
    · exact hgt.mono fun _ hk => (lt_of_not_ge hk).le

/-- With diverging mixed order, the projected mass of three top slots and one short
slot is at most one period. -/
theorem mixed_diverging_le {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {a X Y : ℝ} {x U V e : ℕ → ℕ}
    (hx : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a))
    (hV : Tendsto (fun n => ((rowResidues (S n) (x n) (V n)).card : ℝ) / n) l (𝓝 X))
    (hU : Tendsto (fun n => ((rowResidues (S n) (x n) (U n)).card : ℝ) / n) l (𝓝 Y))
    (he : Tendsto e l atTop) (hE : ∀ᶠ n in l, MixedFourRanks (S n) n (x n) (U n) (V n) (e n)) :
    3 * X + Y ≤ a := by
  have hleft := (tendsto_const_nhds.mul hV : Tendsto
    (fun n => 3 * (((rowResidues (S n) (x n) (V n)).card : ℝ) / n)) l (𝓝 (3 * X))).add hU
  have hr := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp he
  have hright : Tendsto (fun n => ((x n : ℝ) / n) * (1 + (2 : ℝ) / e n)) l (𝓝 a) := by
    simpa using hx.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hr)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [hE] with n hn
  obtain ⟨_, _, he₀, hk₁, hrank, hcardV, hcardU⟩ := hn
  have hk₀ : 1 ≤ (mixedLabels (S n) (x n) (V n) (e n)).card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues _ _ _)⟩
  have hrank' : 3 * ((mixedLabels (S n) (x n) (V n) (e n)).card - 1) +
      ((mixedLabels (S n) (x n) (U n) (e n)).card - 1) + 2 ≤ e n := by omega
  have hhV : (e n : ℝ) * (((rowResidues (S n) (x n) (V n)).card : ℝ) / n) ≤
      ((x n : ℝ) / n) * (mixedLabels (S n) (x n) (V n) (e n)).card := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, mul_comm (e n : ℝ), mul_comm (x n : ℝ)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcardV) (Nat.cast_nonneg n)
  have hhU : (e n : ℝ) * (((rowResidues (S n) (x n) (U n)).card : ℝ) / n) ≤
      ((x n : ℝ) / n) * (mixedLabels (S n) (x n) (U n) (e n)).card := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, mul_comm (e n : ℝ), mul_comm (x n : ℝ)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcardU) (Nat.cast_nonneg n)
  have h := mixedRowMass_le_indexTail (d := e n) (D := e n) (r := 3) (u := 1)
    he₀ le_rfl (by decide) (by decide) (by positivity) hk₀ hk₁ (by simpa using hrank') hhV hhU
  norm_num at h ⊢
  exact h

/-- A prefix in one class modulo three occupies at most one site per three. -/
theorem prefix_card_three {S : AddSubmonoid ℕ} {x U : ℕ} (r : ZMod 3)
    (hx : ∀ z, 0 < z → z ∈ S → x ≤ z)
    (hclass : ∀ z, 0 < z → z ≤ U → z ∈ S → (z : ZMod 3) = r) :
    3 * semigroupPrefixCard S U ≤ U - x + 3 := by
  classical
  exact card_mul_le_of_same_label (by decide : 0 < 3)
    ((Finset.Icc 1 U).filter (· ∈ S)) r (by
      intro z hz
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz₀, hzU⟩ := Finset.mem_Icc.mp hzI
      exact ⟨hx z (by omega) hzS, hzU, hclass z (by omega) hzU hzS⟩)

/-- In one class modulo three and in a quotient class of order coprime to three,
the prefix sites are spaced by the product of the two orders. -/
theorem prefix_card_three_mixed {S : AddSubmonoid ℕ} {x U e : ℕ} (he : 0 < e)
    (hex : e ∣ x) (hcop : Nat.Coprime 3 e) (r : ZMod 3)
    (hx : ∀ z, 0 < z → z ∈ S → x ≤ z)
    (hclass : ∀ z, 0 < z → z ≤ U → z ∈ S → (z : ZMod 3) = r) :
    3 * e * semigroupPrefixCard S U ≤ (mixedLabels S x U e).card * (U - x + 3 * e) := by
  classical
  let F := (Finset.Icc 1 U).filter (· ∈ S)
  let B := mixedLabels S x U e
  have hmaps : (F : Set ℕ).MapsTo (fun z : ℕ => (z : ZMod e)) B := by
    intro z hz
    obtain ⟨hI, hzS⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_image.mpr ⟨(z : ZMod x), natCast_mem_rowResidues hzS
      (Finset.mem_Icc.mp hI).2, ZMod.cast_natCast hex z⟩
  have hcount : F.card = ∑ c ∈ B, (labelMembers S U e c).card := by
    refine (Finset.card_eq_sum_card_fiberwise hmaps).trans (Finset.sum_congr rfl fun c _ => ?_)
    congr 1
    ext z
    simp only [F, labelMembers, Finset.mem_filter, and_assoc]
  have hfiber (c : ZMod e) : 3 * e * (labelMembers S U e c).card ≤ U - x + 3 * e := by
    rcases Finset.eq_empty_or_nonempty (labelMembers S U e c) with h | h
    · simp [h]
    obtain ⟨y, hy⟩ := h
    obtain ⟨hy₀, hyU, hyS, hyc⟩ := mem_labelMembers.mp hy
    refine card_mul_le_of_same_label (by omega : 0 < 3 * e)
      (labelMembers S U e c) (y : ZMod (3 * e)) (fun z hz => ?_)
    obtain ⟨hz₀, hzU, hzS, hzc⟩ := mem_labelMembers.mp hz
    refine ⟨hx z (by omega) hzS, hzU, (ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_⟩
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp ((hclass z (by omega) hzU hzS).trans
      (hclass y (by omega) hyU hyS).symm), (ZMod.natCast_eq_natCast_iff _ _ _).mp (hzc.trans hyc.symm)⟩
  change 3 * e * F.card ≤ B.card * (U - x + 3 * e)
  rw [hcount, Finset.mul_sum]
  simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using
    Finset.sum_le_sum (s := B) fun c _ => hfiber c

end Erdos361.A10
