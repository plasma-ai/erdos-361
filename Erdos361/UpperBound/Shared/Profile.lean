module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.GoodCoreTransfer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Profiles of submonoids

Prefix counts of a submonoid grow by at most one per step, so the normalized counts `F_n` are
nondecreasing in the cutoff and `1`-Lipschitz up to `1 / n`. Every bounded sequence converges
along an ultrafilter, which gives a profile of any family along an ultrafilter finer than a
given filter of large targets. Row bounds are equivalent to bounds on profiles: a family of
exceptional targets gives an ultrafilter profile above the bound, and a row bound controls every
profile on the same class. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Shared

/-! ## Prefix counts -/

open Classical in
/-- The prefix count through `E'` adds the members in `(E, E']` to the prefix count through
`E`. -/
theorem semigroupPrefixCard_eq_add (S : AddSubmonoid ℕ) {E E' : ℕ} (h : E ≤ E') :
    semigroupPrefixCard S E' =
      semigroupPrefixCard S E + ((Finset.Ioc E E').filter (· ∈ S)).card := by
  have hunion : Finset.Icc 1 E' = Finset.Icc 1 E ∪ Finset.Ioc E E' := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 E) (Finset.Ioc E E') := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hz hz'
    omega
  unfold semigroupPrefixCard
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

/-- No positive integer lies at or below `0`. -/
theorem semigroupPrefixCard_zero (S : AddSubmonoid ℕ) : semigroupPrefixCard S 0 = 0 := by
  simp [semigroupPrefixCard]

/-- Prefix counts grow with the cutoff. -/
theorem semigroupPrefixCard_mono (S : AddSubmonoid ℕ) {E E' : ℕ} (h : E ≤ E') :
    semigroupPrefixCard S E ≤ semigroupPrefixCard S E' := by
  rw [semigroupPrefixCard_eq_add S h]
  exact Nat.le_add_right _ _

/-- Prefix counts grow by at most the increase of the cutoff. -/
theorem semigroupPrefixCard_le_add (S : AddSubmonoid ℕ) {E E' : ℕ} (h : E ≤ E') :
    semigroupPrefixCard S E' ≤ semigroupPrefixCard S E + (E' - E) := by
  classical
  rw [semigroupPrefixCard_eq_add S h, ← Nat.card_Ioc E E']
  exact Nat.add_le_add_left (Finset.card_filter_le _ _) _

/-- The prefix count through `E` is at most `E`. -/
theorem semigroupPrefixCard_le_self (S : AddSubmonoid ℕ) (E : ℕ) : semigroupPrefixCard S E ≤ E := by
  have h := semigroupPrefixCard_le_add S (Nat.zero_le E)
  rwa [semigroupPrefixCard_zero, Nat.zero_add, Nat.sub_zero] at h

/-- A member of `S` in `[1, E]` puts the least positive member of `S` in `[1, E]`. -/
theorem leastPositive_le_of_semigroupPrefixCard_pos {S : AddSubmonoid ℕ} {E : ℕ}
    (h : 0 < semigroupPrefixCard S E) : 0 < leastPositive S ∧ leastPositive S ≤ E := by
  classical
  unfold semigroupPrefixCard at h
  obtain ⟨m, hm⟩ := Finset.card_pos.mp h
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  have hmem : m ∈ {x | 0 < x ∧ x ∈ S} := ⟨hm.1.1, hm.2⟩
  exact ⟨(Nat.sInf_mem ⟨m, hmem⟩).1, (Nat.sInf_le hmem).trans hm.1.2⟩

/-! ## Normalized counts -/

/-- `F_n` vanishes at cutoffs `z ≤ 0`. -/
theorem prefixDensity_of_nonpos (S : AddSubmonoid ℕ) (n : ℕ) {z : ℝ} (hz : z ≤ 0) :
    prefixDensity S n z = 0 := by
  have hfloor : ⌊z * n⌋₊ = 0 := Nat.floor_eq_zero.mpr
    ((mul_nonpos_of_nonpos_of_nonneg hz (Nat.cast_nonneg n)).trans_lt one_pos)
  rw [prefixDensity, hfloor, semigroupPrefixCard_zero, Nat.cast_zero, zero_div]

/-- `F_n` is nonnegative. -/
theorem prefixDensity_nonneg (S : AddSubmonoid ℕ) (n : ℕ) (z : ℝ) : 0 ≤ prefixDensity S n z := by
  unfold prefixDensity
  positivity

/-- `F_n(z) ≤ z` for `z ≥ 0`. -/
theorem prefixDensity_le (S : AddSubmonoid ℕ) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    prefixDensity S n z ≤ z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [prefixDensity, hz]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [prefixDensity, div_le_iff₀ hn']
  calc (semigroupPrefixCard S ⌊z * n⌋₊ : ℝ) ≤ ⌊z * n⌋₊ := by
        exact_mod_cast semigroupPrefixCard_le_self S _
    _ ≤ z * n := Nat.floor_le (by positivity)

/-- `F_n` is nondecreasing. -/
theorem prefixDensity_mono (S : AddSubmonoid ℕ) (n : ℕ) {z w : ℝ} (h : z ≤ w) :
    prefixDensity S n z ≤ prefixDensity S n w := by
  unfold prefixDensity
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast semigroupPrefixCard_mono S
    (Nat.floor_le_floor (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)))

/-- `F_n(w) - F_n(z) ≤ w - z + 1 / n` for `z ≤ w`. -/
theorem prefixDensity_sub_le (S : AddSubmonoid ℕ) (n : ℕ) {z w : ℝ} (h : z ≤ w) :
    prefixDensity S n w - prefixDensity S n z ≤ w - z + 1 / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [prefixDensity, Nat.cast_zero, div_zero, sub_zero]
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfloor : ⌊z * n⌋₊ ≤ ⌊w * n⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_right h hn'.le)
  have hcount : (semigroupPrefixCard S ⌊w * n⌋₊ : ℝ) ≤
      semigroupPrefixCard S ⌊z * n⌋₊ + ((⌊w * n⌋₊ - ⌊z * n⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast semigroupPrefixCard_le_add S hfloor
  rw [Nat.cast_sub hfloor] at hcount
  -- The floors differ by at most `(w - z) n + 1`.
  have hgap : (⌊w * n⌋₊ : ℝ) - ⌊z * n⌋₊ ≤ w * n - z * n + 1 := by
    have hlow := Nat.lt_floor_add_one (z * n)
    rcases le_or_gt 0 (w * n) with hw | hw
    · linarith [Nat.floor_le hw]
    · rw [Nat.floor_eq_zero.mpr (by linarith), Nat.cast_zero]
      linarith [mul_le_mul_of_nonneg_right h hn'.le, Nat.cast_nonneg (α := ℝ) ⌊z * n⌋₊]
  have hsplit : w - z + 1 / (n : ℝ) = (w * n - z * n + 1) / n := by
    field_simp
  rw [prefixDensity, prefixDensity, ← sub_div, hsplit]
  exact div_le_div_of_nonneg_right (by linarith) hn'.le

/-- A sequence within a bounded distance of `c n` has normalized limit `c`. -/
theorem tendsto_div_of_abs_sub_le {l : Filter ℕ} (hl : l ≤ atTop) {f : ℕ → ℝ} {c K : ℝ}
    (h : ∀ᶠ n in l, |f n - c * n| ≤ K) : Tendsto (fun n => f n / n) l (𝓝 c) := by
  have hK : Tendsto (fun n : ℕ => K / (n : ℝ)) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat K).mono_left hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hK
  filter_upwards [h, hl (eventually_gt_atTop 0)] with n hn hpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  rw [Real.norm_eq_abs, show f n / n - c = (f n - c * n) / n by field_simp, abs_div,
    abs_of_pos hn']
  exact div_le_div_of_nonneg_right hn hn'.le

/-- The cutoff `⌊α n⌋` is within `2` of `α n`. -/
theorem abs_floor_sub_le {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : |(⌊α * n⌋₊ : ℝ) - α * n| ≤ 2 := by
  have hlo := Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg (α := ℝ) n))
  have hhi := Nat.lt_floor_add_one (α * n)
  rw [abs_le]
  constructor <;> linarith

/-- The reflected cutoff `n - ⌊α n⌋ - 1` is within `2` of `(1 - α) n`. -/
theorem abs_reflectedCutoff_sub_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    |((n - ⌊α * n⌋₊ - 1 : ℕ) : ℝ) - (1 - α) * n| ≤ 2 := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hlo := Nat.floor_le (mul_nonneg hα0 hn)
  have hhi := Nat.lt_floor_add_one (α * n)
  rw [abs_le]
  rcases le_or_gt (⌊α * n⌋₊ + 1) n with h | h
  · rw [Nat.sub_sub, Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  · rw [show n - ⌊α * n⌋₊ - 1 = 0 by omega, Nat.cast_zero]
    have hle : (n : ℝ) ≤ ⌊α * n⌋₊ := by exact_mod_cast (show n ≤ ⌊α * n⌋₊ by omega)
    constructor <;> nlinarith

/-! ## Bounded sequences along ultrafilters -/

/-- **Bounded reals.** -/
theorem boundedTendsto : BoundedTendsto := by
  intro U f lo hi hf
  obtain ⟨c, hc, hle⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map f)
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hf)
  exact ⟨c, hc.1, hc.2, by rwa [Ultrafilter.coe_map] at hle⟩

/-- **Bounded integers.** -/
theorem boundedEventuallyConst : BoundedEventuallyConst := by
  intro U f C hf
  obtain ⟨c, hc, hpure⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_Iic C)
    (Ultrafilter.mem_map.mpr hf : Set.Iic C ∈ U.map f)
  refine ⟨c, hc, ?_⟩
  have hsingle : ({c} : Set ℕ) ∈ U.map f := by
    rw [hpure]
    exact Ultrafilter.mem_pure.mpr rfl
  exact Ultrafilter.mem_map.mp hsingle

/-! ## Profiles -/

section Profile

variable {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

/-- A profile is nonnegative. -/
theorem profile_nonneg [l.NeBot] (hP : IsProfile l S P) (z : ℝ) : 0 ≤ P z :=
  ge_of_tendsto' (hP.tendsto z) fun n => prefixDensity_nonneg (S n) n z

/-- A profile is nondecreasing. -/
theorem profile_monotone [l.NeBot] (hP : IsProfile l S P) : Monotone P := fun _ _ h =>
  le_of_tendsto_of_tendsto' (hP.tendsto _) (hP.tendsto _) fun n => prefixDensity_mono (S n) n h

/-- A profile grows by at most the increase of the cutoff. -/
theorem profile_sub_le [l.NeBot] (hP : IsProfile l S P) {z w : ℝ} (h : z ≤ w) :
    P w - P z ≤ w - z := by
  have hlim : Tendsto (fun n : ℕ => w - z + 1 / (n : ℝ)) l (𝓝 (w - z)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop)
  exact le_of_tendsto_of_tendsto' ((hP.tendsto w).sub (hP.tendsto z)) hlim
    fun n => prefixDensity_sub_le (S n) n h

/-- A profile vanishes at cutoffs `z ≤ 0`. -/
theorem profile_of_nonpos [l.NeBot] (hP : IsProfile l S P) {z : ℝ} (hz : z ≤ 0) : P z = 0 := by
  have h := hP.tendsto z
  have hzero : (fun n => prefixDensity (S n) n z) = fun _ => 0 :=
    funext fun n => prefixDensity_of_nonpos (S n) n hz
  rw [hzero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- A profile lies below the diagonal. -/
theorem profile_le_self [l.NeBot] (hP : IsProfile l S P) {z : ℝ} (hz : 0 ≤ z) : P z ≤ z :=
  le_of_tendsto' (hP.tendsto z) fun n => prefixDensity_le (S n) n hz

end Profile

/-- Every family has a profile along every ultrafilter of large targets. -/
theorem exists_isProfile (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (S : ℕ → AddSubmonoid ℕ) : ∃ P : ℝ → ℝ, IsProfile U S P := by
  have hlim : ∀ z : ℝ, ∃ c, Tendsto (fun n => prefixDensity (S n) n z) U (𝓝 c) := by
    intro z
    obtain ⟨c, -, -, hc⟩ := boundedTendsto U _ 0 (max z 0)
      (Eventually.of_forall fun n => ⟨prefixDensity_nonneg _ _ _, by
        rcases le_total 0 z with hz | hz
        · exact (prefixDensity_le _ _ hz).trans (le_max_left _ _)
        · rw [prefixDensity_of_nonpos _ _ hz]
          exact le_max_right _ _⟩)
    exact ⟨c, hc⟩
  choose P hP using hlim
  exact ⟨P, hU, hP⟩

/-- **Extraction.** -/
theorem profileExtraction : ProfileExtraction := by
  intro l _ hl S
  obtain ⟨P, hP⟩ := exists_isProfile (Ultrafilter.of l) ((Ultrafilter.of_le l).trans hl) S
  exact ⟨Ultrafilter.of l, P, Ultrafilter.of_le l, hP⟩

/-- **Monotonicity and Lipschitz continuity.** -/
theorem profileMonotoneLipschitz : ProfileMonotoneLipschitz := by
  intro l _ S P hP
  refine ⟨profile_monotone hP, LipschitzWith.of_le_add fun x y => ?_,
    fun z hz => profile_of_nonpos hP hz, fun z hz => profile_le_self hP hz⟩
  rcases le_total x y with hxy | hxy
  · linarith [profile_monotone hP hxy, dist_nonneg (x := x) (y := y)]
  · have hsub := profile_sub_le hP hxy
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith

/-- **Convergence along integer cutoffs.** -/
theorem profileAlongCutoffs : ProfileAlongCutoffs := by
  intro l S P hP Z z hZ
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hpos : ∀ᶠ n in l, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  rw [tendsto_order]
  constructor
  · -- A cutoff just below `z` already counts more than `b`.
    intro b hb
    have hδ : 0 < (P z - b) / 2 := by linarith
    have hlow : b < P (z - (P z - b) / 2) := by
      linarith [profile_sub_le hP (sub_le_self z hδ.le)]
    filter_upwards [(hP.tendsto _).eventually (lt_mem_nhds hlow),
      hZ.eventually (lt_mem_nhds (sub_lt_self z hδ)), hpos] with n hbn hZn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine hbn.trans_le (div_le_div_of_nonneg_right ?_ hn'.le)
    refine Nat.cast_le.mpr (semigroupPrefixCard_mono _ (Nat.floor_le_of_le ?_))
    rw [lt_div_iff₀ hn'] at hZn
    exact hZn.le
  · -- A cutoff just above `z` counts less than `b`.
    intro b hb
    have hδ : 0 < (b - P z) / 2 := by linarith
    have hup : P (z + (b - P z) / 2) < b := by
      linarith [profile_sub_le hP (le_add_of_nonneg_right (a := z) hδ.le)]
    filter_upwards [(hP.tendsto _).eventually (gt_mem_nhds hup),
      hZ.eventually (gt_mem_nhds (lt_add_of_pos_right z hδ)), hpos] with n hbn hZn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hn'.le) hbn
    refine Nat.cast_le.mpr (semigroupPrefixCard_mono _ (Nat.le_floor ?_))
    rw [div_lt_iff₀ hn'] at hZn
    exact hZn.le

/-- **Vanishing below the least scale.** -/
theorem profileZeroBelowScale : ProfileZeroBelowScale := by
  intro l _ S P a hP ha z hz
  have hpos : ∀ᶠ n in l, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  -- Strictly below the scale, no member of `S n` is counted.
  have hbelow : ∀ w < a, P w = 0 := by
    intro w hw
    have hzero : ∀ᶠ n in l, prefixDensity (S n) n w = 0 := by
      filter_upwards [ha.eventually (lt_mem_nhds hw), hpos] with n hwn hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [prefixDensity, div_eq_zero_iff, Nat.cast_eq_zero]
      left
      by_contra hcard
      obtain ⟨hx, hxE⟩ := leastPositive_le_of_semigroupPrefixCard_pos (Nat.pos_of_ne_zero hcard)
      have hE : (1 : ℝ) ≤ w * n := Nat.floor_pos.mp (hx.trans_le hxE)
      have hle : (leastPositive (S n) : ℝ) ≤ w * n :=
        (Nat.cast_le.mpr hxE).trans (Nat.floor_le (by linarith))
      rw [lt_div_iff₀ hn'] at hwn
      linarith
    exact tendsto_nhds_unique ((hP.tendsto w).congr' hzero) tendsto_const_nhds
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (profile_nonneg hP z)
  have hsub := profile_sub_le hP (sub_le_self z hδ.le)
  rw [hbelow (z - δ) (by linarith)] at hsub
  linarith

/-- **Profiles under filter refinement.** -/
theorem profileMono : ProfileMono := fun _ _ _ _ hP h' =>
  ⟨h'.trans hP.le_atTop, fun z => (hP.tendsto z).mono_left h'⟩

/-! ## Row bounds and profiles -/

/-- If a row bound fails, its exceptional targets carry submonoids omitting them with prefixes
above the bound, and an ultrafilter on those targets gives a standing profile with mass above
the bound. -/
theorem middleThresholdOfProfiles : MiddleThresholdOfProfiles := by
  intro d s v hs0 hs1 hv H
  by_contra hfail
  unfold MiddleThreshold at hfail
  push Not at hfail
  obtain ⟨ε, hε, hbad⟩ := hfail
  obtain ⟨M, hM0, hM⟩ := intervalMaximumSize_le_repetitionMaximum_eventually (ε / 2) (by linarith)
  -- The exceptional targets.
  let G : Set ℕ := {n | M ≤ n ∧ d ∣ n ∧ v + ε < (maximumSizeReal s n : ℝ) / n}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hd, hlarge⟩ := hbad (max N M)
    exact ⟨n, (le_max_left _ _).trans hn, (le_max_right _ _).trans hn, hd, hlarge⟩
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hUle : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 G := Ultrafilter.of_le _
  have hUtop : (U : Filter ℕ) ≤ atTop := hUle.trans inf_le_left
  have hUG : ∀ᶠ n in (U : Filter ℕ), n ∈ G := hUle.trans inf_le_right (mem_principal_self G)
  -- Each exceptional target carries a submonoid omitting it with a large prefix.
  have hex : ∀ n ∈ G, ∃ T : AddSubmonoid ℕ, n ∉ T ∧
      (v + ε / 2) * n < semigroupPrefixCard T ⌊s * n⌋₊ := by
    rintro n ⟨hMn, -, hlarge⟩
    have hn : (0 : ℝ) < n := by exact_mod_cast hM0.trans_le hMn
    have hfloor : ⌊s * n⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left hn.le hs1)
    have htransfer : (maximumSizeReal s n : ℝ) ≤
        repetitionMaximum ⌊s * n⌋₊ n + ε / 2 * n := hM n hMn _ hfloor
    rw [lt_div_iff₀ hn] at hlarge
    by_contra hnone
    push Not at hnone
    have hk : repetitionMaximum ⌊s * n⌋₊ n ≤ ⌊(v + ε / 2) * n⌋₊ :=
      (repetitionMaximum_le_iff_semigroupPrefixCard_le _ _ _).mpr
        fun T hT => Nat.le_floor (hnone T hT)
    have hkr := (Nat.cast_le (α := ℝ)).mpr hk
    have hfl := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ v + ε / 2) hn.le)
    linarith
  choose! T hT using hex
  obtain ⟨P, hP⟩ := exists_isProfile U hUtop T
  have hlarge : ∀ᶠ n in (U : Filter ℕ), d ∣ n ∧ 0 < leastPositive (T n) ∧
      (leastPositive (T n) : ℝ) ≤ s * n ∧ v + ε / 2 ≤ prefixDensity (T n) n s := by
    filter_upwards [hUG] with n hn
    obtain ⟨-, hcard⟩ := hT n hn
    obtain ⟨hMn, hd, -⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hM0.trans_le hMn
    have hcardpos : 0 < semigroupPrefixCard (T n) ⌊s * n⌋₊ := by
      have : (0 : ℝ) < semigroupPrefixCard (T n) ⌊s * n⌋₊ :=
        lt_of_le_of_lt (mul_nonneg (by linarith) hn'.le) hcard
      exact_mod_cast this
    obtain ⟨hx, hxE⟩ := leastPositive_le_of_semigroupPrefixCard_pos hcardpos
    refine ⟨hd, hx, (Nat.cast_le.mpr hxE).trans (Nat.floor_le (by positivity)), ?_⟩
    rw [prefixDensity, le_div_iff₀ hn']
    exact hcard.le
  obtain ⟨a, ha0, has, ha⟩ := boundedTendsto U (fun n => (leastPositive (T n) : ℝ) / n) 0 s (by
    filter_upwards [hlarge, hUtop (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by positivity, (div_le_iff₀ hn').mpr h.2.2.1⟩)
  have hstand : StandingProfile U T P a :=
    ⟨hP, by filter_upwards [hUG] with n hn using (hT n hn).1, ha⟩
  have hPs : v + ε / 2 ≤ P s := ge_of_tendsto (hP.tendsto s) (hlarge.mono fun _ h => h.2.2.2)
  exact H U T P a hstand (hlarge.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ha0 has (by linarith)

/-- **Anchors.** -/
theorem profileLeOfThreshold : ProfileLeOfThreshold := by
  intro l _ S P d s v hP _ hS hthr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := hthr ε hε
  refine le_of_tendsto (hP.tendsto s) ?_
  filter_upwards [hS, hP.le_atTop (eventually_ge_atTop (max N 1))] with n hn hNn
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrep : semigroupPrefixCard (S n) ⌊s * n⌋₊ ≤ repetitionMaximum ⌊s * n⌋₊ n :=
    (repetitionMaximum_le_iff_semigroupPrefixCard_le _ _ _).mp le_rfl (S n) hn.2
  have hmax : (repetitionMaximum ⌊s * n⌋₊ n : ℝ) ≤ maximumSizeReal s n := by
    exact_mod_cast repetitionMaximum_le_intervalMaximumSize ⌊s * n⌋₊ n
  calc prefixDensity (S n) n s ≤ (maximumSizeReal s n : ℝ) / n :=
        div_le_div_of_nonneg_right ((Nat.cast_le.mpr hrep).trans hmax) hpos.le
    _ ≤ v + ε := hN n ((le_max_left _ _).trans hNn) hn.1

end Erdos361.Shared
