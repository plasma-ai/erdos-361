module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledExceptional
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! # Physical widths in the order-eleven tripled-pair case -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row20

open Shared
open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-- Whole physical residue tails at the first two powers of an order-eleven core. -/
structure ShortElevenTails (S : AddSubmonoid ℕ) (n : ℕ) (D : Finset (ZMod 11)) : Prop where
  /-- The core labels are full from height `7 / 20`. -/
  one : ∀ z : ℕ, 7 * n ≤ 20 * z → (z : ZMod 11) ∈ D → z ∈ S
  /-- The doubled core labels are full from height `7 / 10`. -/
  two : ∀ z : ℕ, 7 * n ≤ 10 * z → (z : ZMod 11) ∈ D + D → z ∈ S

private theorem firstCoreWords (b : ZMod 11) :
    b - 3 * (3 * b) ∈ firstElevenCore b ∧ b - 3 * (5 * b) ∈ firstElevenCore b ∧
      b - 5 * (8 * b) ∈ firstElevenCore b ∧ 4 * (3 * b) = b ∧ 7 * (8 * b) = b := by
  have h : ∀ b : ZMod 11, b - 3 * (3 * b) ∈ firstElevenCore b ∧
      b - 3 * (5 * b) ∈ firstElevenCore b ∧ b - 5 * (8 * b) ∈ firstElevenCore b ∧
      4 * (3 * b) = b ∧ 7 * (8 * b) = b := by decide +kernel
  exact h b

private theorem core_covers_prefix {S : AddSubmonoid ℕ} {n : ℕ} {D : Finset (ZMod 11)}
    (hn : n ∉ S) (hT : ShortElevenTails S n D)
    (hD : ∀ r : ZMod 11, ((n : ZMod 11) - r ∉ D + D) ↔ r ∈ D)
    {x : ℕ} (hx : x ∈ labelMembers S ⌊anchor * n⌋₊ 11 (x : ZMod 11)) : (x : ZMod 11) ∈ D := by
  obtain ⟨⟨-, hxT⟩, hxS, -⟩ := mem_labelMembers.mp hx
  have hx₁ : 10 * x ≤ 3 * n := by
    have hnonneg : 0 ≤ anchor * (n : ℝ) := mul_nonneg (by norm_num [anchor]) (Nat.cast_nonneg n)
    have hcap : (x : ℝ) ≤ anchor * n :=
      (show (x : ℝ) ≤ ⌊anchor * n⌋₊ by exact_mod_cast hxT).trans (Nat.floor_le hnonneg)
    norm_num [anchor] at hcap
    exact_mod_cast (show (10 : ℝ) * x ≤ 3 * n by linarith)
  have hxn : x ≤ n := by omega
  apply (hD _).mp
  intro hbad
  have hres : ((n - x : ℕ) : ZMod 11) ∈ D + D := by rwa [Nat.cast_sub hxn]
  have hmem := hT.two (n - x) (by omega) hres
  exact hn (by simpa [Nat.add_sub_of_le hxn] using S.add_mem hxS hmem)

/-- A label whose `k`-fold multiple completes the target with a core residue has its
`k`-fold multiple above the core tail complement. -/
theorem core_complement_floor {S : AddSubmonoid ℕ} {n x k : ℕ} {D : Finset (ZMod 11)}
    (hn : n ∉ S) (hT : ShortElevenTails S n D) (hx : x ∈ S)
    (hres : (n : ZMod 11) - (k : ZMod 11) * (x : ZMod 11) ∈ D) : 13 * n ≤ 20 * (k * x) := by
  by_contra! hlow
  have hxn : k * x ≤ n := by omega
  have hz : ((n - k * x : ℕ) : ZMod 11) ∈ D := by rwa [Nat.cast_sub hxn, Nat.cast_mul]
  have hmem := hT.one (n - k * x) (by omega) hz
  have hkx : k * x ∈ S := by simpa [nsmul_eq_mul] using nsmul_mem hx k
  exact hn (by simpa [Nat.add_sub_of_le hxn] using S.add_mem hkx hmem)

/-- The normalized count in one residue class has a limit along an ultrafilter. -/
theorem exists_label_mass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {d : ℕ} (r : ZMod d) :
    ∃ μ : ℝ, Tendsto (fun n => ((labelMembers (S n) ⌊anchor * n⌋₊ d r).card : ℝ) / n) U (𝓝 μ) := by
  classical
  have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ),
      0 ≤ ((labelMembers (S n) ⌊anchor * n⌋₊ d r).card : ℝ) / n ∧
        ((labelMembers (S n) ⌊anchor * n⌋₊ d r).card : ℝ) / n ≤ anchor := by
    filter_upwards with n
    refine ⟨by positivity, ?_⟩
    let T := ⌊anchor * n⌋₊
    have hsub : labelMembers (S n) T d r ⊆ (Finset.Icc 1 T).filter (· ∈ S n) := by
      intro z hz
      have hm := mem_labelMembers.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm.1, hm.2.1⟩
    have hcount : (labelMembers (S n) T d r).card ≤ T :=
      (Finset.card_le_card hsub).trans (semigroupPrefixCard_le_self (S n) T)
    by_cases hn : n = 0
    · simp [hn, show 0 ≤ anchor by norm_num [anchor]]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      apply (div_le_iff₀ hn').mpr
      refine (show ((labelMembers (S n) ⌊anchor * n⌋₊ d r).card : ℝ) ≤ ⌊anchor * n⌋₊ by
        exact_mod_cast hcount).trans (Nat.floor_le (mul_nonneg (by norm_num [anchor]) (Nat.cast_nonneg n)))
  obtain ⟨μ, -, -, hμ⟩ := boundedTendsto U _ 0 anchor hbound
  exact ⟨μ, hμ⟩

/-- A class with step `e` and limiting lower cutoff `L` contributes at most
`anchor - L` in units of the step. -/
theorem count_le_width {U : Ultrafilter ℕ} {F : ℕ → Finset ℕ} {e : ℕ}
    {f : ℕ → ℕ} {L μ : ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hf : Tendsto (fun n => (f n : ℝ) / n) U (𝓝 L))
    (hμ : Tendsto (fun n => ((F n).card : ℝ) / n) U (𝓝 μ))
    (hL : ∀ᶠ n : ℕ in U, f n ≤ ⌊anchor * n⌋₊ ∧ ∀ z ∈ F n, f n ≤ z ∧ z ≤ ⌊anchor * n⌋₊)
    (hmod : ∀ᶠ n : ℕ in U, ∀ z ∈ F n, ∀ w ∈ F n, z ≡ w [MOD e]) :
    (e : ℝ) * μ ≤ anchor - L := by
  have hT : Tendsto (fun n : ℕ => (⌊anchor * n⌋₊ : ℝ) / n) U (𝓝 anchor) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le (by norm_num [anchor])))
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hU
  have h := le_of_tendsto_of_tendsto (hμ.const_mul (e : ℝ)) ((hT.sub hf).add hε) (by
    filter_upwards [hL, hmod] with n hn hmodn
    have hpack := mul_card_le_of_modEq (F := F n)
      (A := f n) (B := (⌊anchor * n⌋₊ : ℕ))
      (fun z hz => ⟨by exact_mod_cast (hn.2 z hz).1, by exact_mod_cast (hn.2 z hz).2⟩) hmodn
    have hnonneg : (0 : ℤ) ≤ ((⌊anchor * n⌋₊ : ℕ) : ℤ) - f n + e := by omega
    rw [max_eq_right hnonneg] at hpack
    have hc : (e : ℝ) * (F n).card ≤ (⌊anchor * n⌋₊ : ℝ) - f n + e := by exact_mod_cast hpack
    simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right hc (Nat.cast_nonneg n))
  linarith

/-- Progression packing for a single residue class through the anchor. -/
theorem packedLabelMass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {d : ℕ}
    {r : ZMod d} {f : ℕ → ℕ} {L μ : ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hf : Tendsto (fun n => (f n : ℝ) / n) U (𝓝 L))
    (hμ : Tendsto (fun n => ((labelMembers (S n) ⌊anchor * n⌋₊ d r).card : ℝ) / n) U (𝓝 μ))
    (hL : ∀ᶠ n : ℕ in U, f n ≤ ⌊anchor * n⌋₊ ∧ ∀ z ∈ labelMembers (S n) ⌊anchor * n⌋₊ d r, f n ≤ z) :
    (d : ℝ) * μ ≤ anchor - L := by
  apply count_le_width hU hf hμ
  · exact hL.mono fun _ hn => ⟨hn.1, fun z hz => ⟨hn.2 z hz, (mem_labelMembers.mp hz).1.2⟩⟩
  · exact Eventually.of_forall fun _ z hz w hw => (ZMod.natCast_eq_natCast_iff _ _ _).mp
      ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hw).2.2.symm)

/-- A covering by four labels bounds the anchor profile by their total mass. -/
theorem labelMass_sum {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {d : ℕ} (hP : StandingProfile U S P a) {r₁ r₂ r₃ : ZMod d} {μ₀ μ₁ μ₂ μ₃ : ℝ}
    (h0 : Tendsto (fun n => ((labelMembers (S n) ⌊anchor * n⌋₊ d 0).card : ℝ) / n) U (𝓝 μ₀))
    (h1 : Tendsto (fun n => ((labelMembers (S n) ⌊anchor * n⌋₊ d r₁).card : ℝ) / n) U (𝓝 μ₁))
    (h2 : Tendsto (fun n => ((labelMembers (S n) ⌊anchor * n⌋₊ d r₂).card : ℝ) / n) U (𝓝 μ₂))
    (h3 : Tendsto (fun n => ((labelMembers (S n) ⌊anchor * n⌋₊ d r₃).card : ℝ) / n) U (𝓝 μ₃))
    (hcover : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ ⌊anchor * n⌋₊ → z ∈ S n →
      (z : ZMod d) ∈ ({0, r₁, r₂, r₃} : Finset (ZMod d))) : P anchor ≤ μ₀ + μ₁ + μ₂ + μ₃ := by
  classical
  refine le_of_tendsto_of_tendsto (hP.tendsto anchor) (((h0.add h1).add h2).add h3) ?_
  filter_upwards [hcover] with n hn
  let T := ⌊anchor * n⌋₊
  let X₀ := labelMembers (S n) T d 0
  let X₁ := labelMembers (S n) T d r₁
  let X₂ := labelMembers (S n) T d r₂
  let X₃ := labelMembers (S n) T d r₃
  have hsub : (Finset.Icc 1 T).filter (· ∈ S n) ⊆ X₀ ∪ X₁ ∪ X₂ ∪ X₃ := by
    intro z hz
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzL, hzU⟩ := Finset.mem_Icc.mp hzI
    have hr := hn z hzL hzU hzS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr | hr
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (mem_labelMembers.mpr ⟨⟨hzL, hzU⟩, hzS, hr⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (mem_labelMembers.mpr ⟨⟨hzL, hzU⟩, hzS, hr⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_labelMembers.mpr ⟨⟨hzL, hzU⟩, hzS, hr⟩))
    · exact Finset.mem_union_right _ (mem_labelMembers.mpr ⟨⟨hzL, hzU⟩, hzS, hr⟩)
  have hcount : semigroupPrefixCard (S n) T ≤ X₀.card + X₁.card + X₂.card + X₃.card := by
    change ((Finset.Icc 1 T).filter (· ∈ S n)).card ≤ _
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hc : (semigroupPrefixCard (S n) T : ℝ) ≤ (X₀.card : ℝ) + X₁.card + X₂.card + X₃.card := by
    exact_mod_cast hcount
  simpa only [prefixDensity, add_div] using div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)

/-- The first order-eleven core is inconsistent with excess at the geometric join.
The two symmetric charges are at arities four and seven. -/
theorem firstEleven_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) {b : ZMod 11} (hb : b ≠ 0)
    (hn : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htail : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n (firstElevenCore b)) : P anchor ≤ benchmark := by
  let T (n : ℕ) := ⌊anchor * n⌋₊
  have hS : 0 ≤ anchor := by norm_num [anchor]
  have hcov : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ T n → z ∈ S n →
      (z : ZMod 11) ∈ firstElevenCore b := by
    filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz0 hzT hzS
    exact core_covers_prefix hom ht (by rw [hbn]; exact fun r => (orderElevenCore_complement b r hb).1)
      (mem_labelMembers.mpr ⟨⟨hz0, hzT⟩, hzS, rfl⟩)
  have hfloors := firstCoreWords b
  have hfloor (r : ZMod 11) (k : ℕ) (hr : b - (k : ZMod 11) * r ∈ firstElevenCore b) :
      ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) (T n) 11 r, 13 * n ≤ 20 * (k * z) := by
    filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz
    obtain ⟨-, hzS, hzr⟩ := mem_labelMembers.mp hz
    exact core_complement_floor hom ht hzS (by rwa [hbn, hzr])
  obtain ⟨μ₀, h₀⟩ := exists_label_mass (U := U) (S := S) (0 : ZMod 11)
  obtain ⟨μ₃, h₃⟩ := exists_label_mass (U := U) (S := S) (3 * b)
  obtain ⟨μ₅, h₅⟩ := exists_label_mass (U := U) (S := S) (5 * b)
  obtain ⟨μ₈, h₈⟩ := exists_label_mass (U := U) (S := S) (8 * b)
  have hzcap := packedLabelMass (f := fun _ => 0) (L := 0) hP.le_atTop
    (by simpa only [Nat.cast_zero, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0))) h₀
    (Eventually.of_forall fun _ => ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩)
  have hpack5 := packedLabelMass (r := 5 * b) hP.le_atTop
    (tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le
      (by norm_num : (0 : ℝ) ≤ 13 / 60)))) h₅ (by
    filter_upwards [hfloor (5 * b) 3 hfloors.2.1] with n hf
    refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num [anchor]) (Nat.cast_nonneg n)), ?_⟩
    intro z hz
    apply Nat.floor_le_of_le
    have h : (13 : ℝ) * n ≤ 20 * (3 * z) := by exact_mod_cast hf z hz
    linarith)
  have hcap3 := T6.labelWidth_le_radius (by decide : 0 < 11) (by decide : 2 ≤ 4) (3 * b)
    (X := fun n => labelMembers (S n) (T n) 11 (3 * b))
    (ρ := anchor - 1 / 4) (by norm_num [anchor]) (θ := fun _ => 0) hP.le_atTop hP.omits
    (hn.mono fun _ h => by rw [h]; exact hfloors.2.2.2.1) (by
      filter_upwards [hfloor (3 * b) 3 hfloors.1] with n hf z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hhi : (z : ℝ) ≤ anchor * n :=
        (show (z : ℝ) ≤ T n by exact_mod_cast hzT).trans (Nat.floor_le (mul_nonneg hS (Nat.cast_nonneg n)))
      have hlo : (13 : ℝ) * n ≤ 20 * (3 * z) := by exact_mod_cast hf z hz
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> norm_num [anchor] at * <;> linarith [Nat.cast_nonneg (α := ℝ) n])
    (by simp) h₃
  have hcap8 := T6.labelWidth_le_radius (by decide : 0 < 11) (by decide : 2 ≤ 7) (8 * b)
    (X := fun n => labelMembers (S n) (T n) 11 (8 * b))
    (ρ := anchor - 1 / 7) (by norm_num [anchor]) (θ := fun _ => 0) hP.le_atTop hP.omits
    (hn.mono fun _ h => by rw [h]; exact hfloors.2.2.2.2) (by
      filter_upwards [hfloor (8 * b) 5 hfloors.2.2.1] with n hf z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hhi : (z : ℝ) ≤ anchor * n :=
        (show (z : ℝ) ≤ T n by exact_mod_cast hzT).trans (Nat.floor_le (mul_nonneg hS (Nat.cast_nonneg n)))
      have hlo : (13 : ℝ) * n ≤ 20 * (5 * z) := by exact_mod_cast hf z hz
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> norm_num [anchor] at * <;> linarith [Nat.cast_nonneg (α := ℝ) n])
    (by simp) h₈
  have htotal := labelMass_sum hP h₀ h₃ h₅ h₈ hcov
  norm_num [anchor, benchmark] at hzcap hpack5 hcap3 hcap8 htotal ⊢
  linarith

/-- A donor supplies `k` free summands and `h - k` copies of its minimum.
A step-zero period can move that sumset until it first fits in the reflected
receiver. The extra step is charged against the span of the donor. -/
theorem shifted_reflection_charge {S : AddSubmonoid ℕ} {n L H p h k d : ℕ}
    {A R : Finset ℕ} {r v : ZMod d} (hom : n ∉ S) (hLH : L ≤ H)
    (hp : 0 < p) (hpS : p ∈ S) (hpR : (p : ZMod d) = 0) (hk : 1 ≤ k) (hkh : k ≤ h)
    (hres : (h : ZMod d) * r + v = n)
    (hA : ∀ x ∈ A, x ∈ S ∧ (x : ZMod d) = r)
    (hR : ∀ z ∈ R, z ∈ S ∧ L ≤ z ∧ z ≤ H ∧ (z : ZMod d) = v)
    (hmax : ∀ z ∈ A, h * z + L ≤ n)
    (hspan : ∀ x ∈ A, ∀ z ∈ A, k * z + p + L ≤ k * x + H) :
    (d : ℤ) * ((k : ℤ) * A.card + R.card) ≤ (H : ℤ) - L + d * k := by
  classical
  by_cases hne : A.Nonempty
  · let m := A.min' hne
    let M := A.max' hne
    let F := sumFinset (fun _ : Fin k => A)
    have hm : m ∈ A := A.min'_mem hne
    have hM : M ∈ A := A.max'_mem hne
    have hbase (x : ℕ) : k * x + (h - k) * x = h * x := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hkh]
    have hEx : ∃ j : ℕ, n ≤ h * m + j * p + H := by
      refine ⟨n, ?_⟩
      have hp' := Nat.mul_le_mul_left n (show 1 ≤ p by omega)
      simp only [Nat.mul_one] at hp'
      omega
    let j := Nat.find hEx
    have hj := Nat.find_spec hEx
    have hFit : k * M + (h - k) * m + j * p + L ≤ n := by
      by_cases hj0 : j = 0
      · have hbase' := hbase M
        have hmax' := hmax M hM
        have hstep : (h - k) * m ≤ (h - k) * M := Nat.mul_le_mul_left (h - k) (A.min'_le M hM)
        simpa only [hj0, Nat.zero_mul, add_zero] using (show k * M + (h - k) * m + L ≤ n by omega)
      · have hprev : j - 1 < Nat.find hEx := by dsimp [j] at *; omega
        have hlt := Nat.find_min hEx hprev
        change ¬n ≤ h * m + (j - 1) * p + H at hlt
        have hperiod : j * p = (j - 1) * p + p := by
          conv_lhs => rw [show j = j - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
        have hspan' := hspan m hm M hM
        have hbase' := hbase m
        omega
    let g := (h - k) * m + j * p
    have hgS : g ∈ S := by
      have h₁ : (h - k) * m ∈ S := by simpa [nsmul_eq_mul] using nsmul_mem (hA m hm).1 (h - k)
      have h₂ : j * p ∈ S := by simpa [nsmul_eq_mul] using nsmul_mem hpS j
      exact S.add_mem h₁ h₂
    have hF (x : ℕ) (hx : x ∈ F) :
        x + g ∈ S ∧ n ≤ x + g + H ∧ x + g + L ≤ n ∧ ((x + g : ℕ) : ZMod d) + v = n := by
      obtain ⟨f, hf, rfl⟩ := (mem_sumFinset_iff (fun _ : Fin k => A) x).mp hx
      have hlo : k * m ≤ ∑ i, f i := calc
        _ = ∑ _ : Fin k, m := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => A.min'_le (f i) (hf i)
      have hhi : ∑ i, f i ≤ k * M := calc
        _ ≤ ∑ _ : Fin k, M := Finset.sum_le_sum fun i _ => A.le_max' (f i) (hf i)
        _ = _ := by simp
      have hsum : (∑ i, (f i : ZMod d)) = (k : ZMod d) * r := by
        simp [(fun i => (hA _ (hf i)).2)]
      have hsc : (k : ZMod d) + ((h - k : ℕ) : ZMod d) = h := by
        simpa only [Nat.cast_add] using congrArg (fun z : ℕ => (z : ZMod d)) (Nat.add_sub_of_le hkh)
      refine ⟨S.add_mem (S.sum_mem fun i _ => (hA _ (hf i)).1) hgS, ?_, ?_, ?_⟩
      · have hj' : n ≤ h * m + j * p + H := hj
        have hm' := hbase m
        change n ≤ (∑ i, f i) + ((h - k) * m + j * p) + H
        omega
      · change (∑ i, f i) + ((h - k) * m + j * p) + L ≤ n
        omega
      · simp only [g, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hsum, (hA m hm).2, hpR, mul_zero, add_zero]
        rw [← add_mul, hsc, hres]
    let G := F.image (fun x => n - (x + g))
    have hG (z : ℕ) (hz : z ∈ G) : z ∉ S ∧ L ≤ z ∧ z ≤ H ∧ (z : ZMod d) = v := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hxS, hxlo, hxhi, hxres⟩ := hF x hx
      have hxn : x + g ≤ n := by omega
      refine ⟨fun hz => hom ?_, by omega, by omega, ?_⟩
      · simpa [Nat.add_sub_of_le hxn] using S.add_mem hxS hz
      · rw [Nat.cast_sub hxn, ← hxres]
        ring
    have hGcard : G.card = F.card := Finset.card_image_iff.mpr fun x hx y hy heq => by
      have hx' := (hF x hx).2.2.1
      have hy' := (hF y hy).2.2.1
      omega
    have hdisj : Disjoint G R := Finset.disjoint_left.mpr fun z hzG hzR => (hG z hzG).1 (hR z hzR).1
    have hGR (z : ℕ) (hz : z ∈ G ∪ R) : L ≤ z ∧ z ≤ H ∧ (z : ZMod d) = v := by
      rcases Finset.mem_union.mp hz with hz | hz
      · exact (hG z hz).2
      · exact (hR z hz).2
    have hpack := mul_card_le_of_modEq (F := G ∪ R) (A := L) (B := H)
      (fun z hz => ⟨by exact_mod_cast (hGR z hz).1, by exact_mod_cast (hGR z hz).2.1⟩)
      (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((hGR z hz).2.2.trans (hGR z' hz').2.2.symm))
    rw [Finset.card_union_of_disjoint hdisj, hGcard, max_eq_right (by omega)] at hpack
    have hgrow : k * A.card ≤ F.card + (k - 1) := by
      simpa [F] using sumsetGrowth k (fun _ => A) hk (fun _ => hne)
    zify [hk] at hgrow
    push_cast at hpack
    calc
      (d : ℤ) * ((k : ℤ) * A.card + R.card) ≤ d * ((F.card : ℤ) + R.card + k - 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hgrow]) (Int.natCast_nonneg d)
      _ = (d : ℤ) * ((F.card : ℤ) + R.card) + d * k - d := by ring
      _ ≤ (H : ℤ) - L + d * k := by linarith only [hpack]
  · have hpack := mul_card_le_of_modEq (F := R) (A := L) (B := H)
      (fun z hz => ⟨by exact_mod_cast (hR z hz).2.1, by exact_mod_cast (hR z hz).2.2.1⟩)
      (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((hR z hz).2.2.2.trans (hR z' hz').2.2.2.symm))
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add]
    rw [max_eq_right (by omega)] at hpack
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hd := mul_le_mul_of_nonneg_left hk' (Int.natCast_nonneg d)
    linarith only [hpack, hd]

/-- The complementary words and target identities of the second order-eleven core. -/
theorem secondCoreWords (b : ZMod 11) :
    b - 3 * (8 * b) ∈ secondElevenCore b ∧ b - 4 * (9 * b) ∈ secondElevenCore b ∧
      b - 9 * (10 * b) ∈ secondElevenCore b ∧ 5 * (9 * b) = b ∧
      3 * (8 * b) + 10 * b = b ∧ 9 * (10 * b) + 10 * b = b := by
  have h : ∀ b : ZMod 11, b - 3 * (8 * b) ∈ secondElevenCore b ∧
      b - 4 * (9 * b) ∈ secondElevenCore b ∧ b - 9 * (10 * b) ∈ secondElevenCore b ∧
      5 * (9 * b) = b ∧ 3 * (8 * b) + 10 * b = b ∧ 9 * (10 * b) + 10 * b = b := by decide +kernel
  exact h b

private theorem secondEleven_receivers {S : AddSubmonoid ℕ} {n p : ℕ} {b : ZMod 11}
    (hom : n ∉ S) (hn : 10000 ≤ n) (hbn : (n : ZMod 11) = b)
    (hp : 0 < p) (hpS : p ∈ S) (hpR : (p : ZMod 11) = 0) (hpU : (p : ℝ) ≤ 21 / 500 * n)
    (htail : ShortElevenTails S n (secondElevenCore b)) :
    let T := ⌊anchor * n⌋₊
    let L := ⌊(1 / 10 : ℝ) * n⌋₊
    let Y := ⌊(59 / 200 : ℝ) * n⌋₊
    (11 : ℤ) * (((labelMembers S T 11 (8 * b)).card : ℤ) + (labelMembers S T 11 (10 * b)).card) ≤
      2 * (T : ℤ) - L - Y + 55 := by
  classical
  dsimp only
  let T := ⌊anchor * n⌋₊
  let L := ⌊(1 / 10 : ℝ) * n⌋₊
  let Y := ⌊(59 / 200 : ℝ) * n⌋₊
  change (11 : ℤ) * (((labelMembers S T 11 (8 * b)).card : ℤ) + (labelMembers S T 11 (10 * b)).card) ≤
    2 * (T : ℤ) - L - Y + 55
  let A := labelMembers S Y 11 (8 * b)
  let B := labelMembers S L 11 (10 * b)
  let E := labelMembers S T 11 (8 * b)
  let F := labelMembers S T 11 (10 * b)
  let G := E.filter (fun z => Y ≤ z)
  let R := F.filter (fun z => L ≤ z)
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hTlo : anchor * n < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  norm_num [anchor] at hTlo
  have hLhi : (L : ℝ) ≤ 1 / 10 * n := Nat.floor_le (by positivity)
  have hYhi : (Y : ℝ) ≤ 59 / 200 * n := Nat.floor_le (by positivity)
  have hLT : L ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num [anchor]) (Nat.cast_nonneg n))
  have hYT : Y ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num [anchor]) (Nat.cast_nonneg n))
  have hA (x : ℕ) (hx : x ∈ A) : x ∈ S ∧ (x : ZMod 11) = 8 * b := (mem_labelMembers.mp hx).2
  have hB (x : ℕ) (hx : x ∈ B) : x ∈ S ∧ (x : ZMod 11) = 10 * b := (mem_labelMembers.mp hx).2
  have hR (z : ℕ) (hz : z ∈ R) : z ∈ S ∧ L ≤ z ∧ z ≤ T ∧ (z : ZMod 11) = 10 * b := by
    obtain ⟨hzF, hzL⟩ := Finset.mem_filter.mp hz
    have hz' := mem_labelMembers.mp hzF
    exact ⟨hz'.2.1, hzL, hz'.1.2, hz'.2.2⟩
  have hwords := secondCoreWords b
  have hAcharge := shifted_reflection_charge hom hLT hp hpS hpR (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
    (show (3 : ZMod 11) * (8 * b) + 10 * b = n by rw [hbn]; exact hwords.2.2.2.2.1)
    hA hR (by
      intro z hz
      have hz' : (z : ℝ) ≤ Y := by exact_mod_cast (mem_labelMembers.mp hz).1.2
      exact_mod_cast (show (3 : ℝ) * z + L ≤ n by linarith)) (by
      intro x hx z hz
      have hz' : (z : ℝ) ≤ Y := by exact_mod_cast (mem_labelMembers.mp hz).1.2
      have hx' := core_complement_floor (k := 3) hom htail (hA x hx).1 (by rw [hbn, (hA x hx).2]; exact hwords.1)
      have hx'' : (13 : ℝ) * n ≤ 20 * (3 * x) := by exact_mod_cast hx'
      exact_mod_cast (show (2 : ℝ) * z + p + L ≤ 2 * x + T by
        linarith only [hz', hx'', hYhi, hLhi, hTlo, hn', hpU]))
  have hBcharge := shifted_reflection_charge hom hLT hp hpS hpR (by decide : 1 ≤ 5) (by decide : 5 ≤ 9)
    (show (9 : ZMod 11) * (10 * b) + 10 * b = n by rw [hbn]; exact hwords.2.2.2.2.2)
    hB hR (by
      intro z hz
      have hz' : (z : ℝ) ≤ L := by exact_mod_cast (mem_labelMembers.mp hz).1.2
      exact_mod_cast (show (9 : ℝ) * z + L ≤ n by linarith)) (by
      intro x hx z hz
      have hz' : (z : ℝ) ≤ L := by exact_mod_cast (mem_labelMembers.mp hz).1.2
      have hx' := core_complement_floor (k := 9) hom htail (hB x hx).1 (by rw [hbn, (hB x hx).2]; exact hwords.2.2.1)
      have hx'' : (13 : ℝ) * n ≤ 20 * (9 * x) := by exact_mod_cast hx'
      exact_mod_cast (show (5 : ℝ) * z + p + L ≤ 5 * x + T by
        linarith only [hz', hx'', hLhi, hTlo, hn', hpU]))
  have hGpack := mul_card_le_of_modEq (F := G) (A := Y) (B := T) (e := 11)
    (fun z hz => ⟨by exact_mod_cast (Finset.mem_filter.mp hz).2,
      by exact_mod_cast (mem_labelMembers.mp (Finset.mem_filter.mp hz).1).1.2⟩)
    (fun z hz w hw => (ZMod.natCast_eq_natCast_iff _ _ _).mp
      ((mem_labelMembers.mp (Finset.mem_filter.mp hz).1).2.2.trans
        (mem_labelMembers.mp (Finset.mem_filter.mp hw).1).2.2.symm))
  rw [max_eq_right (by omega)] at hGpack
  have hE : E.card ≤ A.card + G.card := by
    refine (Finset.card_le_card (show E ⊆ A ∪ G from ?_)).trans (Finset.card_union_le _ _)
    intro z hz
    by_cases hzY : Y ≤ z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hzY⟩)
    · obtain ⟨⟨hz₀, -⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      exact Finset.mem_union_left _ (mem_labelMembers.mpr ⟨⟨hz₀, by omega⟩, hzS, hzr⟩)
  have hF : F.card ≤ B.card + R.card := by
    refine (Finset.card_le_card (show F ⊆ B ∪ R from ?_)).trans (Finset.card_union_le _ _)
    intro z hz
    by_cases hzL : L ≤ z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hzL⟩)
    · obtain ⟨⟨hz₀, -⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      exact Finset.mem_union_left _ (mem_labelMembers.mpr ⟨⟨hz₀, by omega⟩, hzS, hzr⟩)
  change (11 : ℤ) * ((E.card : ℤ) + F.card) ≤ _
  have hE' : (E.card : ℤ) ≤ (A.card : ℤ) + G.card := by exact_mod_cast hE
  have hF' : (F.card : ℤ) ≤ (B.card : ℤ) + R.card := by exact_mod_cast hF
  norm_num at hAcharge hBcharge hGpack
  linarith only [hE', hF', hAcharge, hBcharge, hGpack, Int.natCast_nonneg B.card]

/-- The second order-eleven core is inconsistent with excess at the geometric join.
Early classes eight and ten both charge the same late class-ten receiver. -/
theorem secondEleven_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    {b : ZMod 11} (hb : b ≠ 0) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (hperiod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 11) = 0)
    (htail : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n (secondElevenCore b)) : P anchor ≤ benchmark := by
  let T (n : ℕ) := ⌊anchor * n⌋₊
  let L (n : ℕ) := ⌊(1 / 10 : ℝ) * n⌋₊
  let Y (n : ℕ) := ⌊(59 / 200 : ℝ) * n⌋₊
  have hS : 0 ≤ anchor := by norm_num [anchor]
  have ha₀ : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha
  have ha' : a < 21 / 500 := haU.trans_lt (by norm_num [highStart])
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 anchor) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hS))
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 (1 / 10)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hY : Tendsto (fun n => (Y n : ℝ) / n) U (𝓝 (59 / 200)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  obtain ⟨μ₀, h₀⟩ := exists_label_mass (U := U) (S := S) (0 : ZMod 11)
  obtain ⟨μ₈, h₈⟩ := exists_label_mass (U := U) (S := S) (8 * b)
  obtain ⟨μ₉, h₉⟩ := exists_label_mass (U := U) (S := S) (9 * b)
  obtain ⟨μ₁₀, h₁₀⟩ := exists_label_mass (U := U) (S := S) (10 * b)
  have hcov : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ T n → z ∈ S n →
      (z : ZMod 11) ∈ secondElevenCore b := by
    filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz0 hzT hzS
    exact core_covers_prefix hom ht (by rw [hbn]; exact fun r => (orderElevenCore_complement b r hb).2)
      (mem_labelMembers.mpr ⟨⟨hz0, hzT⟩, hzS, rfl⟩)
  have hp := hP.scale.eventually (Ioo_mem_nhds ha₀ ha')
  have hbelow : a - anchor < 0 := by norm_num [anchor] at *; linarith
  have hyT := (hP.scale.sub hT).eventually (Iic_mem_nhds hbelow)
  have hzcap := packedLabelMass hP.le_atTop hP.scale h₀ (by
    filter_upwards [hyT, hP.le_atTop (eventually_gt_atTop 0)] with n hyt hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hle : leastPositive (S n) ≤ T n := by
      exact_mod_cast ((div_le_div_iff_of_pos_right hn').mp (sub_nonpos.mp (Set.mem_Iic.mp hyt)))
    exact ⟨hle, fun z hz => Nat.sInf_le ⟨(mem_labelMembers.mp hz).1.1, (mem_labelMembers.mp hz).2.1⟩⟩)
  have hfloors := secondCoreWords b
  have hcap9 := T6.labelWidth_le_radius (by decide : 0 < 11) (by decide : 2 ≤ 5) (9 * b)
    (X := fun n => labelMembers (S n) (T n) 11 (9 * b))
    (ρ := anchor - 1 / 5) (by norm_num [anchor]) (θ := fun _ => 0) hP.le_atTop hP.omits
    (hn.mono fun _ h => by rw [h]; exact hfloors.2.2.2.1) (by
      filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hhi : (z : ℝ) ≤ anchor * n :=
        (show (z : ℝ) ≤ T n by exact_mod_cast hzT).trans (Nat.floor_le (mul_nonneg hS (Nat.cast_nonneg n)))
      have hlo := core_complement_floor (k := 4) hom ht hzS (by rw [hbn, hzr]; exact hfloors.2.1)
      have hlo' : (13 : ℝ) * n ≤ 20 * (4 * z) := by exact_mod_cast hlo
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> norm_num [anchor] at * <;> linarith [Nat.cast_nonneg (α := ℝ) n])
    (by simp) h₉
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (55 : ℝ)).mono_left hP.le_atTop
  have hcap := le_of_tendsto_of_tendsto ((h₈.add h₁₀).const_mul 11) ((((hT.const_mul 2).sub hL).sub hY).add hε) (by
    filter_upwards [hP.omits, hP.le_atTop (eventually_ge_atTop 10000), hn, hp, hperiod, htail] with n hom hn0 hbn hp' hpr ht
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp₀' : (0 : ℝ) < leastPositive (S n) := by
      simpa only [zero_mul] using (lt_div_iff₀ hn').mp (Set.mem_Ioo.mp hp').1
    have hp₀ : 0 < leastPositive (S n) := by exact_mod_cast hp₀'
    have hpU := (div_le_iff₀ hn').mp (Set.mem_Ioo.mp hp').2.le
    have hrecv := secondEleven_receivers hom hn0 hbn hp₀ (Row2.leastPositive_mem hp₀) hpr hpU ht
    change (11 : ℤ) * (((labelMembers (S n) (T n) 11 (8 * b)).card : ℤ) +
      (labelMembers (S n) (T n) 11 (10 * b)).card) ≤ 2 * (T n : ℤ) - L n - Y n + 55 at hrecv
    have hcast : (11 : ℝ) * (((labelMembers (S n) (T n) 11 (8 * b)).card : ℝ) +
        (labelMembers (S n) (T n) 11 (10 * b)).card) ≤ 2 * (T n : ℝ) - L n - Y n + 55 := by
      exact_mod_cast hrecv
    simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right hcast hn'.le)
  have htotal := labelMass_sum hP h₀ h₈ h₉ h₁₀ hcov
  norm_num [anchor, benchmark, shortStart] at ha hzcap hcap9 hcap htotal ⊢
  linarith

/-- A full order-eleven tail at each of the first two powers of a saturated
tripled core excludes profile excess at the geometric join. -/
theorem orderEleven_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    {b : ZMod 11} {D : Finset (ZMod 11)} (hzero : 0 ∈ D) (hcard : D.card = 4) (hmiss : b ∉ D + D + D)
    (hn : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (hperiod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 11) = 0)
    (htail : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n D) : P anchor ≤ benchmark := by
  have hb : b ≠ 0 := by
    rintro rfl
    have hpair : (0 : ZMod 11) ∈ D + D := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, hpair, 0, hzero, zero_add _⟩)
  rcases orderElevenCore_shape D hb hzero hcard hmiss with hD | hD
  · rw [hD] at htail
    exact firstEleven_profile_le hP hb hn htail
  · rw [hD] at htail
    exact secondEleven_profile_le hP ha haU hb hn hperiod htail

end Erdos361.Row20
