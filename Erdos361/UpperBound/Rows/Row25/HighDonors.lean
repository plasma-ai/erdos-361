module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Rows.Row25.HighWords
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.SurplusWord
import Erdos361.UpperBound.Outer.Counting
import Erdos361.UpperBound.Rows.Row25.TopQuotients
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The short donor in the High range

The Lev intervals belong to sums of the donor itself. Compatible
arities bound its mass by adjacent endpoints. A positive interval in
the sums also rules out a fixed quotient of any word that holds those
copies.
-/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)
open scoped Pointwise

namespace Erdos361.Row25

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The lower endpoint of the translated Lev interval. -/
def high_levLower (a w p : ℝ) (d k H : ℕ) : ℝ :=
  (H : ℝ) * a + 2 * k * w - k * ((k : ℝ) + 1) * d * p

/-- The upper endpoint of the translated Lev interval. -/
def high_levUpper (a w p : ℝ) (d k H : ℕ) : ℝ :=
  (H : ℝ) * a + ((H : ℝ) - 2 * k) * w + k * ((k : ℝ) + 1) * d * p

/-- The interval and span data of one positive prefix donor. -/
structure HighDonor (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (a t w : ℝ) (d k : ℕ) (ρ : ZMod d) : Prop where
  step_pos : 0 < d
  parameter_pos : 0 < k
  span_le : w ≤ t - a
  packing : (d : ℝ) * k * P t ≤ w
  span_upper : w ≤ (d : ℝ) * ((k : ℝ) + 1) * P t
  residue : ∀ᶠ n in U, (leastPositive (S n) : ZMod d) = ρ
  prefix_class : ∀ᶠ n in U, ∀ z ∈ prefixMembers (S n) ⌊t * n⌋₊, (z : ZMod d) = ρ
  zero_of_double : 2 * a < t → ρ = 0
  fill : ∀ H : ℕ, 2 * k ≤ H → ∀ lo hi : ℝ,
    high_levLower a w (P t) d k H < lo → hi < high_levUpper a w (P t) d k H →
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = H * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n →
      z ∈ H • prefixMembers (S n) ⌊t * n⌋₊

/-- A prefix either has mass at most one eighth of its host or has a
positive Lev type with product at most seven. -/
theorem high_donor (hP : StandingProfile U S P a) (ha : 0 < a) {t W : ℝ}
    (ht : a ≤ t) (hW : t - a ≤ W) :
    P t ≤ W / 8 ∨ ∃ w d k ρ, 0 < P t ∧ d * k ≤ 7 ∧ HighDonor U S P a t w d k ρ := by
  classical
  rcases le_or_gt (P t) (W / 8) with hlow | hhigh
  · exact Or.inl hlow
  have hp : 0 < P t := by linarith
  let X (n : ℕ) := prefixMembers (S n) ⌊t * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  obtain ⟨y, b, hab, hbt, -, -, hspan, hprefix⟩ := exists_prefixTop hP (ha.le.trans ht) hp
  have hcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := hP.tendsto t
  obtain ⟨d, k, ρ, hd, hk, -, -, htype, hpack, hup, hfill, hlim⟩ :=
    levLimitingBlock U X x y (P t) a (b - a) hP.le_atTop hprefix hcard hp hP.scale hspan
  have hdk : d * k ≤ 7 := by
    by_contra! hdk
    have hdkR : (8 : ℝ) ≤ d * k := by exact_mod_cast (by omega : 8 ≤ d * k)
    have hmul := mul_le_mul_of_nonneg_right hdkR hp.le
    linarith
  refine Or.inr ⟨b - a, d, k, ρ, hp, hdk, hd, hk, by linarith, hpack, hup,
    htype.mono (fun _ hn => hn.2.2), ?_, ?_, ?_⟩
  · filter_upwards [htype, hprefix] with n hdn hpn z hz
    have hxle : x n ≤ z := (Finset.mem_Icc.mp (hpn.2.2 hz)).1
    have hgz : differenceStep (X n) (x n) ∣ z - x n :=
      Finset.gcd_dvd (f := fun v => v - x n) hz
    rw [hdn.1] at hgz
    have hz0 := (ZMod.natCast_eq_zero_iff (z - x n) d).mpr hgz
    rw [Nat.cast_sub hxle, sub_eq_zero] at hz0
    exact hz0.trans hdn.2.2
  · intro hdouble
    have hscale : ∀ᶠ n : ℕ in U, 2 * ((x n : ℝ) / n) < t :=
      (hx.tendsto.const_mul 2).eventually (gt_mem_nhds hdouble)
    have hx₀ : ∀ᶠ n in U, 0 < x n := by
      filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha)] with n hn
      exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hn
    have hn₀ : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
    obtain ⟨n, hn, hxS, hxpos, hpos, hscaled⟩ :=
      (htype.and (hx.mem.and (hx₀.and (hn₀.and hscale)))).exists
    have hposR : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
    have hcast : ((2 * x n : ℕ) : ℝ) ≤ t * n := by
      rw [← mul_div_assoc, div_lt_iff₀ hposR] at hscaled
      push_cast
      exact hscaled.le
    have hmem : 2 * x n ∈ X n := by
      refine mem_prefixMembers.mpr ⟨⟨by omega,
        (Nat.le_floor_iff (mul_nonneg (ha.le.trans ht) (Nat.cast_nonneg n))).mpr hcast⟩, ?_⟩
      simpa only [Nat.nsmul_eq_mul] using (S n).nsmul_mem hxS 2
    have hdvd : d ∣ 2 * x n - x n := hn.1 ▸ Finset.gcd_dvd (f := fun z => z - x n) hmem
    rw [← hn.2.2]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (by simpa [two_mul] using hdvd)
  · intro H hH lo hi hlo hhi
    let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hlo' := (hlim H).1.eventually (gt_mem_nhds hlo)
    have hhi' := (hlim H).2.eventually (lt_mem_nhds hhi)
    filter_upwards [hfill H hH, hlo', hhi', hP.le_atTop (eventually_gt_atTop 0)]
      with n hblock hln hrn hn z hz hzlo hzhi
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    change ((H * x n + Γ n : ℕ) : ℝ) / n < lo at hln
    change hi < ((H * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n at hrn
    rw [div_lt_iff₀ hnR] at hln
    rw [← sub_div, lt_div_iff₀ hnR] at hrn
    refine hblock z hz (by exact_mod_cast hln.le.trans hzlo) ?_
    exact_mod_cast (show (z : ℝ) + Γ n ≤ ((H * y n : ℕ) : ℝ) by linarith)

/-- Compatible Lev intervals miss the divided target. If the donor
contains twice the minimum, all arities are compatible. -/
theorem HighDonor.omits (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    {t w : ℝ} {d k : ℕ} {ρ : ZMod d} (D : HighDonor U S P a t w d k ρ)
    {q H : ℕ} (hq : 0 < q) (hqd : q * d ∣ 4620) (hH : 2 * k ≤ H)
    (hcompat : d ∣ H ∨ 2 * a < t) :
    1 / (q : ℝ) ≤ high_levLower a w (P t) d k H ∨
      high_levUpper a w (P t) d k H ≤ 1 / (q : ℝ) := by
  by_contra! hb
  obtain ⟨hτ, hnot⟩ := high_dividedTarget hP h4620 hq ((dvd_mul_right q d).trans hqd)
  let lo := (high_levLower a w (P t) d k H + 1 / (q : ℝ)) / 2
  let hi := (high_levUpper a w (P t) d k H + 1 / (q : ℝ)) / 2
  have hfill := D.fill H hH lo hi (by dsimp [lo]; linarith [hb.1])
    (by dsimp [hi]; linarith [hb.2])
  have hclass : ∀ᶠ n : ℕ in U, ((n / q : ℕ) : ZMod d) = H * ρ := by
    filter_upwards [h4620] with n hn
    have hz : ((n / q : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_div_of_mul_dvd (hqd.trans hn))
    rw [hz]
    rcases hcompat with hdiv | hdouble
    · rw [(ZMod.natCast_eq_zero_iff H d).mpr hdiv, zero_mul]
    · rw [D.zero_of_double hdouble, mul_zero]
  have hbad : ∀ᶠ n in (U : Filter ℕ), False := by
    filter_upwards [hnot, hfill, hclass, hτ.eventually (Ioo_mem_nhds
      (show lo < 1 / (q : ℝ) by dsimp [lo]; linarith [hb.1])
      (show 1 / (q : ℝ) < hi by dsimp [hi]; linarith [hb.2])),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hfn hcn hτn hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hz := hfn (n / q) hcn ((lt_div_iff₀ hnR).mp hτn.1).le ((div_lt_iff₀ hnR).mp hτn.2).le
    exact hn.1 (mem_of_mem_nsmul (fun z hz => (mem_prefixMembers.mp hz).2) hz)
  obtain ⟨_, hfalse⟩ := hbad.exists
  exact hfalse

/-- At the first compatible interval whose lower endpoint reaches the
target, the previous compatible interval ends at or below the target. -/
theorem HighDonor.consecutive (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) {t w : ℝ} {d k : ℕ} {ρ : ZMod d}
    (D : HighDonor U S P a t w d k ρ) {q first step last : ℕ}
    (hq : 0 < q) (hqd : q * d ∣ 4620) (hfirst : 2 * k ≤ first)
    (hcompat : ∀ j : ℕ, d ∣ first + j * step ∨ 2 * a < t)
    (hlast : 1 / (q : ℝ) ≤ high_levLower a w (P t) d k (first + last * step)) :
    ∃ j ≤ last, 1 / (q : ℝ) ≤ high_levLower a w (P t) d k (first + j * step) ∧
      ∀ i : ℕ, j = i + 1 →
        high_levUpper a w (P t) d k (first + i * step) ≤ 1 / (q : ℝ) := by
  classical
  let reaches (j : ℕ) := 1 / (q : ℝ) ≤ high_levLower a w (P t) d k (first + j * step)
  have hex : ∃ j, reaches j := ⟨last, hlast⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hlast, Nat.find_spec hex, ?_⟩
  intro i hi
  have hlt : i < Nat.find hex := by omega
  exact (D.omits hP h4620 hq hqd (hfirst.trans (Nat.le_add_right _ _)) (hcompat i)).resolve_left
    (Nat.find_min hex hlt)

/-- A positive donor interval reaches the target class of any fixed
quotient of the actual minimum. -/
theorem HighDonor.hits_quotient (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) (ha : 0 < a)
    {t w : ℝ} {d k : ℕ} {ρ : ZMod d} (D : HighDonor U S P a t w d k ρ)
    (hp : 0 < P t) (hdD : d ∣ 4620) {e H : ℕ} (he : 0 < e) (hH : 2 * k + 1 ≤ H)
    {b : ZMod e} (hfix : ∀ᶠ n in U, e ∣ leastPositive (S n) ∧ (n : ZMod e) = b) :
    ∀ᶠ n : ℕ in U, ∃ z : ℕ, (z : ZMod e) = b ∧ z ∈ H • prefixMembers (S n) ⌊t * n⌋₊ := by
  classical
  let _ : NeZero d := ⟨D.step_pos.ne'⟩
  let c : ZMod d := H * ρ
  have hdN : ∀ᶠ n : ℕ in U, d ≤ n := hP.le_atTop (eventually_ge_atTop d)
  obtain ⟨n₀, hn₀, hnD, hρ, heX, hbn⟩ :=
    (hdN.and (h4620.and (D.residue.and hfix))).exists
  have hc : Nat.gcd d e ∣ c.val := by
    rw [show c = H * ρ from rfl, ← hρ, ← Nat.cast_mul, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left _ _)).mpr
      (((Nat.gcd_dvd_right d e).trans heX).mul_left H)
  have hcn : c.val ≤ n₀ := c.val_lt.le.trans hn₀
  obtain ⟨j, hj⟩ := exists_mul_modEq_of_gcd_dvd he
    (Nat.dvd_sub (((Nat.gcd_dvd_left d e).trans hdD).trans hnD) hc)
  let r : ℕ := c.val + j * d
  have hrd : (r : ZMod d) = c := by
    simp [r]
  have hre : (r : ZMod e) = b := by
    have hj' := Nat.ModEq.add_left c.val hj
    rw [Nat.add_sub_of_le hcn] at hj'
    exact ((ZMod.natCast_eq_natCast_iff r n₀ e).mpr hj').trans hbn
  let L := high_levLower a w (P t) d k H
  let R := high_levUpper a w (P t) d k H
  have hKR : (1 : ℝ) ≤ k := by exact_mod_cast D.parameter_pos
  have hHR : 2 * (k : ℝ) + 1 ≤ H := by exact_mod_cast hH
  have hdR : 0 < (d : ℝ) := by exact_mod_cast D.step_pos
  have hw : 0 < w :=
    (mul_pos (mul_pos hdR (Nat.cast_pos.mpr D.parameter_pos)) hp).trans_le D.packing
  have hdp : 0 ≤ (d : ℝ) * P t := mul_nonneg hdR.le hp.le
  have hleft : (k : ℝ) * ((k : ℝ) + 1) * d * P t ≤ 2 * k * w := by
    have hm := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ 2 * k by linarith) hdp
    have hmid : ((k : ℝ) + 1) * d * P t ≤ 2 * w := by
      nlinarith only [hm, D.packing]
    nlinarith only [mul_le_mul_of_nonneg_left hmid (Nat.cast_nonneg k)]
  have hL : 0 ≤ L := by
    dsimp only [L, high_levLower]
    linarith [mul_nonneg (Nat.cast_nonneg H) ha.le]
  have hLR : L < R := by
    have hmid := mul_le_mul_of_nonneg_left D.span_upper (show (0 : ℝ) ≤ 2 * k by positivity)
    dsimp only [L, R, high_levLower, high_levUpper]
    nlinarith only [hmid, mul_pos (show 0 < (H : ℝ) - 2 * k by linarith) hw]
  let lo := (2 * L + R) / 3
  let hi := (L + 2 * R) / 3
  have hlo : 0 ≤ lo := by dsimp [lo]; linarith
  have hgap : 0 < hi - lo := by dsimp [lo, hi]; linarith
  let M := d * e
  have hM : 0 < M := Nat.mul_pos D.step_pos he
  have hfill := D.fill H (by omega) lo hi (by dsimp [lo]; linarith) (by dsimp [hi]; linarith)
  filter_upwards [hfill, hP.le_atTop (eventually_ge_atTop ⌈(M : ℝ) / (hi - lo)⌉₊)]
    with n hfn hn
  have hnR : (M : ℝ) / (hi - lo) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hwid := (div_le_iff₀ hgap).mp hnR
  obtain ⟨z, hz, hzlo, hzhi⟩ := A1.exists_label_ge hM (lo * n)
    (mul_nonneg hlo (Nat.cast_nonneg n)) (r : ZMod M)
  have hzmod := (ZMod.natCast_eq_natCast_iff z r M).mp hz
  have hzd := (ZMod.natCast_eq_natCast_iff z r d).mpr (hzmod.of_dvd (dvd_mul_right d e))
  have hze := (ZMod.natCast_eq_natCast_iff z r e).mpr (hzmod.of_dvd (dvd_mul_left e d))
  exact ⟨z, hze.trans hre, hfn z (hzd.trans hrd) hzlo (by linarith)⟩

/-- If the still-available slots can hold at least `2k+1` copies of the
donor, the mixed word has the growing-order cap. Each slot's cutoff must
be at least the sum of the cutoffs of the copies assigned to it. -/
theorem HighDonor.word_le (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) {t w : ℝ} {d k : ℕ} {ρ : ZMod d} (D : HighDonor U S P a t w d k ρ)
    (ht : 0 ≤ t) (hp : 0 < P t) (hdD : d ∣ 4620)
    {h : ℕ} (hh : 2 ≤ h) {v : Fin h → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hbudget : ∑ i, v i < 1 + a) (alloc : Fin h → ℕ)
    (hcopy : ∀ i, (alloc i : ℝ) * t ≤ v i) (hncopies : 2 * k + 1 ≤ ∑ i, alloc i) :
    ∑ i, windowMass P a (v i) ≤ a := by
  classical
  by_contra! hlarge
  let x (n : ℕ) := leastPositive (S n)
  let T (i : Fin h) (n : ℕ) := ⌊v i * n⌋₊
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hT (i : Fin h) : Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (v i)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (hv i)))
  have hbud := high_floorBudget hP hx (tendsto_natCast_div_self hP.le_atTop) hv hbudget
  have hnest (i j : Fin h) (hij : v i ≤ v j) : ∀ᶠ n in U, T i n ≤ T j n :=
    Eventually.of_forall fun n => Nat.floor_le_floor (mul_le_mul_of_nonneg_right hij (Nat.cast_nonneg n))
  obtain ⟨e, b, C, he, -, hfix, -, hmiss, -, -, -, -⟩ :=
    surplusWord hP (h4620.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn) hx hh hT hbud hnest hlarge
  let H := ∑ i, alloc i
  have hhit := D.hits_quotient hP h4620 ha hp hdD (by omega : 0 < e)
    (H := H) hncopies (hfix.mono fun _ hn => ⟨hn.1, hn.2.1⟩)
  obtain ⟨n, ⟨z, hzb, hz⟩, hex, _, hC⟩ := (hhit.and hfix).exists
  let X := prefixMembers (S n) ⌊t * n⌋₊
  change z ∈ (∑ i, alloc i) • X at hz
  rw [← Finset.sum_nsmul_assoc, ← high_sumFinset_eq_sum] at hz
  obtain ⟨f, hf, hsum⟩ := (mem_sumFinset_iff _ _).mp hz
  have hlabel (i : Fin h) : (f i : ZMod e) ∈ C i := by
    have hsource : X ⊆ Finset.Icc 0 ⌊t * n⌋₊ :=
      fun z hz => Finset.mem_Icc.mpr ⟨Nat.zero_le _, (mem_prefixMembers.mp hz).1.2⟩
    have hfi : f i ≤ alloc i * ⌊t * n⌋₊ := by
      simpa only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero] using
        (Finset.mem_Icc.mp (Anchors.nsmul_subset_Icc hsource (alloc i) (hf i))).2
    have hbound : alloc i * ⌊t * n⌋₊ ≤ T i n := by
      have hfl := Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg n))
      apply (Nat.le_floor_iff (mul_nonneg (hv i) (Nat.cast_nonneg n))).mpr
      push_cast
      calc (alloc i : ℝ) * (⌊t * n⌋₊ : ℝ) ≤ alloc i * (t * n) :=
            mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg _)
        _ = ((alloc i : ℝ) * t) * n := by ring
        _ ≤ v i * n := mul_le_mul_of_nonneg_right (hcopy i) (Nat.cast_nonneg n)
    have hfS : f i ∈ S n := mem_of_mem_nsmul (fun z hz => (mem_prefixMembers.mp hz).2) (hf i)
    rw [← hC i, image_cast_rowResidues hex]
    exact natCast_mem_rowResidues hfS (hfi.trans hbound)
  apply hmiss
  refine (mem_sumFinset_iff C b).mpr ⟨fun i => (f i : ZMod e), hlabel, ?_⟩
  rw [← Nat.cast_sum, hsum, hzb]

end Erdos361.Row25
