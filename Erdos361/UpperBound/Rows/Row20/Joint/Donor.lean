module

public import Erdos361.Certificates.Row20Joint.Donor
public import Erdos361.UpperBound.Rows.Row20.Joint.Cover
public import Erdos361.UpperBound.Anchors.A15.DonorGeometry

import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The physical translated donor rows of the joint ramp -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20.Joint

open Certificates Shared A15

private theorem affine_at_sound {sampled s cap : NQ} {offset slope : ℤ} {height mass : ℕ}
    (h : donorAffineAtOK sampled s cap offset slope height mass = true) :
    (offset : ℝ) + (slope : ℝ) * s.val + (height : ℝ) * sampled.val ≤ (mass : ℝ) * cap.val := by
  have hz := of_decide_eq_true h
  have hc : (0 : ℝ) < cap.den := by exact_mod_cast cap.den_pos
  have hs : (0 : ℝ) < s.den := by exact_mod_cast s.den_pos
  have ht : (0 : ℝ) < sampled.den := by exact_mod_cast sampled.den_pos
  have hR : ((offset : ℝ) * s.den * sampled.den + (slope : ℝ) * s.num * sampled.den +
      (height : ℝ) * sampled.num * s.den) * cap.den ≤
        (mass : ℝ) * cap.num * s.den * sampled.den := by
    exact_mod_cast hz
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < (s.den : ℝ) * sampled.den * cap.den by positivity)).mp
  have hv (q : NQ) : (q.val : ℝ) = (q.num : ℝ) / q.den := by simp [NQ.val]
  rw [hv s, hv sampled, hv cap]
  convert hR using 1 <;> field_simp

private theorem affine_sound {c : Cell} {cap : NQ} {offset slope : ℤ} {height mass : ℕ}
    {a : ℝ} (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ c.aHi.val)
    (h : donorAffineOK c cap offset slope height mass = true) :
    (offset : ℝ) + (slope : ℝ) * a + (height : ℝ) * (sampling c).val ≤ (mass : ℝ) * cap.val := by
  by_cases hs : slope ≤ 0
  · have h₁ := affine_at_sound (by simpa only [donorAffineOK, ite_eq_left hs] using h)
    have hs' : (slope : ℝ) ≤ 0 := by exact_mod_cast hs
    exact le_trans (by linarith only [mul_le_mul_of_nonpos_left hlo hs']) h₁
  · have h₁ := affine_at_sound (by simpa only [donorAffineOK, ite_eq_right hs] using h)
    have hs' : 0 ≤ (slope : ℝ) := by exact_mod_cast (le_of_not_ge hs)
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hhi hs']) h₁

private theorem packing_sound {c : Cell} {i m : ℕ} {cap : NQ} {a p w : ℝ}
    (hlo : (c.aLo.val : ℝ) ≤ a) (hm : 0 < m)
    (hspan : w ≤ (sampling c).val - (i : ℝ) * a - a) (hpack : (m : ℝ) * p ≤ w)
    (h : donorPackingOK c i cap m = true) : p ≤ cap.val := by
  have hnumeric := cast_le h
  simp only [NQ.val_add, NQ.val_nsmul, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one] at hnumeric
  have hi : 0 ≤ (i : ℝ) + 1 := by positivity
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mp
  norm_num only [Nat.cast_one] at hnumeric
  nlinarith only [hnumeric, hspan, hpack, mul_le_mul_of_nonneg_left hlo hi]

private theorem left_sound {c : Cell} {i d k h : ℕ} {cap : NQ} {a p w : ℝ}
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ c.aHi.val)
    (hd : 0 < d) (hk : 0 < k)
    (hspan : w ≤ (sampling c).val - (i : ℝ) * a - a)
    (hleft : 1 ≤ (h : ℝ) * a + 2 * k * w - (k : ℝ) * (k + 1) * d * p)
    (hcheck : donorLeftOK c i cap d k h = true) : p ≤ cap.val := by
  have hcap := affine_sound hlo hhi hcheck
  push_cast [donorMassFactor] at hcap
  have hfactor : 0 < (k : ℝ) * (k + 1) * d := by positivity
  have hw := mul_le_mul_of_nonneg_left hspan (show (0 : ℝ) ≤ 2 * k by positivity)
  apply (mul_le_mul_iff_right₀ hfactor).mp
  nlinarith only [hcap, hleft, hw]

private theorem seam_sound {c : Cell} {i d k h period : ℕ} {cap : NQ} {a p w : ℝ}
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ c.aHi.val)
    (hd : 0 < d) (hk : 0 < k) (hh : 2 * k ≤ h)
    (hspan : w ≤ (sampling c).val - (i : ℝ) * a - a)
    (hpack : (d : ℝ) * k * p ≤ w)
    (hleft : 1 ≤ ((h + period : ℕ) : ℝ) * a + 2 * k * w - (k : ℝ) * (k + 1) * d * p)
    (hright : (h : ℝ) * a + ((h : ℝ) - 2 * k) * w + (k : ℝ) * (k + 1) * d * p ≤ 1)
    (hcheck : donorSeamOK c i cap d k h period = true) : p ≤ cap.val := by
  simp only [donorSeamOK, Bool.or_eq_true] at hcheck
  have hr : 0 ≤ (h : ℝ) - 2 * k := by
    exact sub_nonneg.mpr (by exact_mod_cast hh)
  rcases hcheck with (hl | hp) | hpair
  · exact left_sound hlo hhi hd hk hspan hleft hl
  · have hcap := affine_sound hlo hhi hp
    push_cast [donorMassFactor, Nat.cast_sub hh] at hcap
    have hw := mul_le_mul_of_nonneg_left hpack hr
    have hfactor : 0 < (k : ℝ) * (k + 1) * d + ((h : ℝ) - 2 * k) * ((d : ℝ) * k) :=
      add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hr (by positivity))
    apply (mul_le_mul_iff_right₀ hfactor).mp
    nlinarith only [hcap, hright, hw]
  · have hcap := affine_sound hlo hhi hpair
    push_cast [donorMassFactor] at hcap
    have hh' : 0 < h := by omega
    have hfactor : 0 < (h : ℝ) * ((k : ℝ) * (k + 1) * d) := by positivity
    have h₁ := mul_le_mul_of_nonneg_left hleft hr
    have h₂ := mul_le_mul_of_nonneg_left hright (show (0 : ℝ) ≤ 2 * k by positivity)
    push_cast at h₁
    apply (mul_le_mul_iff_right₀ hfactor).mp
    nlinarith only [hcap, h₁, h₂]

private theorem donorFirst_ge {period k : ℕ} (hp : 0 < period) :
    2 * k ≤ donorFirst period k := by
  have h := Nat.mod_add_div (2 * k + period - 1) period
  have hrem := Nat.mod_lt (2 * k + period - 1) hp
  unfold donorFirst
  omega

/-- A compatible seam below the omitted target is within the checked arity range. -/
private theorem seam_arity_le {c : Cell} {limit h : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hlo : (c.aLo.val : ℝ) ≤ a) (hshort : NQ.lt (NQ.ofNat 1) (NQ.nsmul (limit + 1) c.aLo) = true)
    (hsmall : (h : ℝ) * a ≤ 1) : h ≤ limit := by
  by_contra! hbad
  have hcheck := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hshort)
  norm_num [NQ.val_ofNat, NQ.val_nsmul, Nat.cast_add, Rat.cast_mul] at hcheck
  have hh : ((limit : ℝ) + 1) ≤ h := by exact_mod_cast hbad
  exact (not_lt_of_ge hsmall) (hcheck.trans_le
    ((mul_le_mul_of_nonneg_left hlo (by positivity)).trans (mul_le_mul_of_nonneg_right hh ha)))

private theorem type_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {c : Cell}
    {modulus limit i : ℕ} {cap : NQ} {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p)
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ c.aHi.val)
    (hshort : NQ.lt (NQ.ofNat 1) (NQ.nsmul (limit + 1) c.aLo) = true)
    (hS : ∀ᶠ n in U, modulus ∣ n ∧ 0 < leastPositive (S n))
    (D : DonorGeometry U S a ((sampling c).val - (i : ℝ) * a) p)
    (hres : NQ.le (NQ.nsmul (i + 2) c.aHi) (sampling c) = true → D.residue = 0)
    (hcheck : donorTypeOK modulus limit c i cap D.step D.parameter = true) : p ≤ cap.val := by
  let d := D.step
  let k := D.parameter
  let period := donorPeriod c i d
  let first := donorFirst period k
  have hd : 0 < d := D.positive.1
  have hk : 0 < k := D.positive.2
  have hpack : (d : ℝ) * k * p ≤ D.span := D.packing.1
  have hspan : D.span ≤ (sampling c).val - (i : ℝ) * a - a := D.packing.2.2
  by_cases hsimple : donorPackingOK c i cap (d * k) = true
  · exact packing_sound hlo (Nat.mul_pos hd hk) hspan (by push_cast; exact hpack) hsimple
  have h' : ((modulus % d == 0) && donorLeftOK c i cap d k first &&
      (List.range' first (limit + 1 - first)).all (fun h =>
        if (h - first) % period == 0 then donorSeamOK c i cap d k h period else true)) = true := by
    have hsimple' : ¬ donorPackingOK c i cap (D.step * D.parameter) = true := hsimple
    simpa only [donorTypeOK, ite_eq_right hsimple'] using hcheck
  obtain ⟨⟨hmod, hfst⟩, hseams⟩ := by simpa only [Bool.and_eq_true] using h'
  have hdv : d ∣ modulus := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
  have hperiod : 0 < period := by
    unfold period donorPeriod
    split
    · decide
    · exact hd
  have hfirst : 2 * k ≤ first := donorFirst_ge hperiod
  have hcompat (m : ℕ) : ∀ᶠ n : ℕ in U,
      (n : ZMod d) = ((first + m * period : ℕ) : ZMod d) * D.residue := by
    filter_upwards [hS] with n hn
    have hn₀ := (ZMod.natCast_eq_zero_iff n d).mpr (hdv.trans hn.1)
    by_cases hw : NQ.le (NQ.nsmul (i + 2) c.aHi) (sampling c) = true
    · rw [hn₀, hres hw, mul_zero]
    · have hperiod' : period = d := by simp only [period, donorPeriod, ite_eq_right hw]
      have hdArity : d ∣ first + m * period := by
        rw [hperiod']
        apply Nat.dvd_add _ (dvd_mul_left _ _)
        simp [first, donorFirst, hperiod']
      rw [hn₀, (ZMod.natCast_eq_zero_iff _ d).mpr hdArity, zero_mul]
  rcases D.bracket ha hp hfirst hperiod hcompat with hl | ⟨m, hlow, hr, hl⟩
  · exact left_sound hlo hhi hd hk hspan hl hfst
  · let h := first + m * period
    have hlow' : (h : ℝ) * a ≤ 1 := by exact_mod_cast hlow
    have hle := seam_arity_le ha.le hlo hshort hlow'
    have hge : first ≤ h := Nat.le_add_right _ _
    have hh : h ∈ List.range' first (limit + 1 - first) :=
      List.mem_range'_1.mpr ⟨hge, by omega⟩
    have hm : (h - first) % period = 0 := by simp [h]
    have hseam := List.all_eq_true.mp hseams h hh
    simp only [hm, beq_self_eq_true, ite_true] at hseam
    have hr' : (h : ℝ) * a + ((h : ℝ) - 2 * k) * D.span +
        (k : ℝ) * (k + 1) * d * p ≤ 1 := by exact_mod_cast hr
    have hl' : 1 ≤ ((h + period : ℕ) : ℝ) * a + 2 * k * D.span -
        (k : ℝ) * (k + 1) * d * p := by
      dsimp [h]
      push_cast
      nlinarith only [hl]
    exact seam_sound hlo hhi hd hk (hfirst.trans hge) hspan hpack hl' hr' hseam

/-- A checked donor bound holds at the enlarged cutoff in every actual standing profile. -/
theorem donorPrefix_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {modulus limit i : ℕ} {a : ℝ} {c : Cell} {cap : NQ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, modulus ∣ n ∧ 0 < leastPositive (S n))
    (hlo : (c.aLo.val : ℝ) ≤ a) (hhi : a ≤ c.aHi.val)
    (h : donorPrefixOK modulus limit c i cap = true) :
    P ((sampling c).val - (i : ℝ) * a) ≤ cap.val := by
  simp only [donorPrefixOK, Bool.and_eq_true] at h
  obtain ⟨⟨hshort, hlarge⟩, hsmall⟩ := h
  let t : ℝ := (sampling c).val - (i : ℝ) * a
  have ha : 0 < a := by
    have hlow := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hshort)
    norm_num [NQ.val_ofNat, NQ.val_nsmul, Rat.cast_mul] at hlow
    by_contra! hna
    have hx := mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α := ℝ) (limit + 1)) (hlo.trans hna)
    push_cast at hx
    linarith only [hx, hlow]
  by_cases hzero : t ≤ a
  · change P t ≤ cap.val
    rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale t hzero]
    exact_mod_cast NQ.val_nonneg cap
  have ht : 0 ≤ t := ha.le.trans (le_of_not_ge hzero)
  by_cases hp : 0 < P t
  swap
  · exact (le_of_not_gt hp).trans (by exact_mod_cast NQ.val_nonneg cap)
  let wide := NQ.le (NQ.nsmul (i + 2) c.aHi) (sampling c)
  let T (n : ℕ) : ℕ :=
    if wide then max ⌊t * n⌋₊ (2 * leastPositive (S n)) else ⌊t * n⌋₊
  have hfloor : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le ht))
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) := by
    by_cases hw : wide = true
    · have hwide := cast_le hw
      norm_num [NQ.val_nsmul, Nat.cast_add, Rat.cast_mul] at hwide
      have hxa := mul_le_mul_of_nonneg_left hhi (show (0 : ℝ) ≤ (i : ℝ) + 2 by positivity)
      have hlim := hfloor.max (hP.scale.const_mul 2)
      rw [max_eq_left (show 2 * a ≤ t by dsimp [t]; linarith only [hwide, hxa])] at hlim
      refine hlim.congr fun n => ?_
      simp only [T, ite_eq_left hw, Nat.cast_max]
      push_cast
      rw [← mul_div_assoc, max_div_div_right (Nat.cast_nonneg n)]
    · simpa only [T, ite_eq_right hw] using hfloor
  obtain ⟨D, hD⟩ := exists_donorGeometry hP hT hp (hS.mono fun _ hn => hn.2)
  let d := D.step
  let k := D.parameter
  have hd : 0 < d := D.positive.1
  have hk : 0 < k := D.positive.2
  have hpack : (d : ℝ) * k * P t ≤ D.span := D.packing.1
  by_cases hdk : 20 ≤ d * k
  · have h20 : (20 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast hdk
    exact packing_sound hlo (by decide) D.packing.2.2
      ((mul_le_mul_of_nonneg_right h20 hp.le).trans hpack) hlarge
  have hd' : d ≤ 19 := (Nat.le_mul_of_pos_right d hk).trans (by omega)
  have hk' : k ≤ 19 / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  have hdmem : d ∈ List.range' 1 19 := List.mem_range'_1.mpr ⟨hd, by omega⟩
  have hkmem : k ∈ List.range' 1 (19 / d) := List.mem_range'_1.mpr ⟨hk, by omega⟩
  have htype := List.all_eq_true.mp (List.all_eq_true.mp hsmall d hdmem) k hkmem
  refine type_sound ha hp.le hlo hhi hshort hS D ?_ htype
  intro hw
  apply hD
  have hw' : wide = true := hw
  exact Eventually.of_forall fun n => by simp only [T, ite_eq_left hw']; exact le_max_right _ _

private theorem sum_suffix_eq {m : ℕ → ℝ} {n i : ℕ} (hi : i ≤ n) :
    (∑ k ∈ Finset.range n, ((List.range' i (n - i)).count k : ℝ) * m k) =
      (∑ k ∈ Finset.range n, m k) - ∑ k ∈ Finset.range i, m k := by
  have hlt : (Finset.range n).filter (fun k => ¬ i ≤ k) = Finset.range i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, not_le]
    omega
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k => i ≤ k) m
  rw [hlt, ← eq_sub_iff_add_eq] at hsum
  rw [← hsum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  by_cases hki : i ≤ k
  · have hmem : k ∈ List.range' i (n - i) := List.mem_range'_1.mpr ⟨hki, by omega⟩
    rw [List.count_eq_one_of_mem List.nodup_range' hmem]
    simp [hki]
  · have hmem : k ∉ List.range' i (n - i) := fun h => hki (List.mem_range'_1.mp h).1
    simp [List.count_eq_zero_of_not_mem hmem, hki]

/-- A verified donor row bounds its physical suffix at any cutoff through the cell sample. -/
theorem donorRow_sound_for {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {modulus limit : ℕ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, modulus ∣ n ∧ 0 < leastPositive (S n))
    {c : Cell} (hs : s ≤ (sampling c).val) (hlo : (c.aLo.val : ℝ) ≤ a)
    (hhi : a ≤ c.aHi.val) {r : Row} (hr : donorRowOKFor modulus limit c r = true) :
    ∑ k ∈ Finset.range c.bins, coeff r k * windowMass P a (s - (k : ℝ) * a) ≤
      cost (c.position a) r := by
  unfold donorRowOKFor at hr
  split at hr
  · rename_i i is hpos hneg
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨⟨⟨hi, hshape⟩, hend⟩, hprefix⟩ := hr
    have hcap := donorPrefix_sound hP hS hlo hhi hprefix
    have hm := profile_monotone hP.toIsProfile (sub_le_sub_right hs ((i : ℝ) * a))
    have hbound := hm.trans hcap
    have hθ := Cell.position_mem hlo hhi
    have hcost := mul_le_mul_of_nonneg_left (cast_le hend) hθ.1
    have hnonneg := profile_nonneg hP.toIsProfile (s - (c.bins : ℝ) * a)
    simp only [coeff, hneg, List.count_nil, Nat.cast_zero, sub_zero, hpos, hshape]
    rw [sum_suffix_eq hi.le, sum_windowMass_range, sum_windowMass_range, cost]
    linarith only [hbound, hcost, hnonneg]
  · contradiction

/-- The joint donor row soundness for multiples of 420. -/
theorem donorRow_sound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    {c : Cell} (hs : s ≤ (sampling c).val) (hlo : (c.aLo.val : ℝ) ≤ a)
    (hhi : a ≤ c.aHi.val) {r : Row} (hr : donorRowOK c r = true) :
    ∑ k ∈ Finset.range c.bins, coeff r k * windowMass P a (s - (k : ℝ) * a) ≤
      cost (c.position a) r :=
  donorRow_sound_for hP hS hs hlo hhi hr

end Erdos361.Row20.Joint
