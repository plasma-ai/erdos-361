module

public import Erdos361.UpperBound.Outer.Counting
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Missing terms in a second residue class

For each small multiple in the submonoid, divide its distance from the
omitted multiple by a step in the submonoid. The remainder gives a missing
term in the second class. The quotient distinguishes equal remainders.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

/-- Small positive multiples up to the omitted deficit. -/
noncomputable def twoW (S : AddSubmonoid ℕ) (n N d X h : ℕ) : ℕ :=
  ((Finset.Icc 1 (min (n - h * X) N)).filter (fun w => w ∈ S ∧ d ∣ w)).card

/-- Missing members of the second class from its first member onward. -/
noncomputable def twoH (S : AddSubmonoid ℕ) (N d X : ℕ) : ℕ :=
  ((Finset.Icc X N).filter (fun w => w ≡ X [MOD d] ∧ w ∉ S)).card

/-- If the deficit and the second class both have room for a step of
length between L and 2L, each hole accounts for at most C + 1 multiples. -/
theorem rigid_two_padding {S : AddSubmonoid ℕ} {n N d x X h L C : ℕ}
    (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hdx : d ∣ x) (hXS : X ∈ S)
    (hh : 1 ≤ h) (hhX : h * X ≡ n [MOD d]) (hxL : x ≤ L)
    (hXL : X + 2 * L ≤ N) (hYL : h * X + 2 * L ≤ n) (hC : n ≤ C * L) :
    let y := n - h * X
    let W := (Finset.Icc 1 (min y N)).filter (fun w => w ∈ S ∧ d ∣ w)
    let H := (Finset.Icc X N).filter (fun w => w ≡ X [MOD d] ∧ w ∉ S)
    W.card ≤ (C + 1) * H.card := by
  intro y W H
  let p := (L / x + 1) * x
  have hLp : L < p := (Nat.div_lt_iff_lt_mul hx).mp (Nat.lt_succ_self _)
  have hpL : p ≤ 2 * L := by
    unfold p
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self L x
    omega
  have hpS : p ∈ S := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using S.nsmul_mem hxS (L / x + 1)
  have hdp : d ∣ p := dvd_mul_of_dvd_right hdx _
  have hdy : d ∣ y := (Nat.modEq_iff_dvd' (by omega : h * X ≤ n)).mp hhX
  have hwle {w : ℕ} (hw : w ∈ W) : w ≤ y :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).2.trans (min_le_left _ _)
  have hcount : W.card ≤ (Finset.range (C + 1) ×ˢ H).card := by
    refine Finset.card_le_card_of_injOn (fun w => ((y - w) / p, X + (y - w) % p)) ?_ ?_
    · intro w hw
      obtain ⟨-, hwS, hdw⟩ := Finset.mem_filter.mp hw
      have hwy := hwle hw
      have hp : 0 < p := by omega
      refine Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
        have := Nat.mul_le_mul_left C hLp.le
        unfold y at *
        omega
      · have := Nat.mod_lt (y - w) hp
        change X + (y - w) % p ∈ Finset.Icc X N
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hd : d ∣ (y - w) % p := by
          rw [Nat.mod_eq_sub_div_mul]
          exact Nat.dvd_sub (Nat.dvd_sub hdy hdw) (dvd_mul_of_dvd_right hdp _)
        simpa using (Nat.ModEq.refl X).add (Nat.modEq_zero_iff_dvd.mpr hd)
      · intro hhole
        apply hn
        have hsum : (h - 1) * X + (X + (y - w) % p) + w + (y - w) / p * p = n := by
          have hsplit := Nat.div_add_mod' (y - w) p
          rw [Nat.sub_one_mul]
          have := Nat.le_mul_of_pos_left X hh
          unfold y at *
          omega
        rw [← hsum]
        exact S.add_mem (S.add_mem (S.add_mem
          (by simpa only [nsmul_eq_mul, Nat.cast_id] using S.nsmul_mem hXS (h - 1)) hhole) hwS)
          (by simpa only [nsmul_eq_mul, Nat.cast_id] using S.nsmul_mem hpS ((y - w) / p))
    · intro w hw z hz heq
      obtain ⟨hdiv, hmod⟩ := Prod.mk.inj heq
      have hsplit := Nat.div_add_mod' (y - w) p
      rw [hdiv, Nat.add_left_cancel hmod, Nat.div_add_mod'] at hsplit
      have := hwle hw
      have := hwle hz
      omega
  simpa only [Finset.card_product, Finset.card_range] using hcount

/-- If the second class has positive length and negligible holes, a
positive limiting deficit forces negligible mass of small multiples. -/
theorem rigid_two_shift {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {N X : ℕ → ℕ}
    {d h : ℕ} {A T W H : ℝ} (hU : (U : Filter ℕ) ≤ atTop) (hh : 1 ≤ h)
    (hgood : ∀ᶠ n in (U : Filter ℕ), n ∉ S n ∧ leastPositive (S n) ∈ S n ∧
      0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧ X n ∈ S n ∧ h * X n ≡ n [MOD d])
    (hx : Tendsto (fun n => (leastPositive (S n) : ℝ) / n) U (𝓝 0))
    (hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 A))
    (hX : Tendsto (fun n => (X n : ℝ) / n) U (𝓝 T))
    (hW : Tendsto (fun n => (twoW (S n) n (N n) d (X n) h : ℝ) / n) U (𝓝 W))
    (hH : Tendsto (fun n => (twoH (S n) (N n) d (X n) : ℝ) / n) U (𝓝 H))
    (hT : T < A) (hy : h * T < 1) (hH0 : H = 0) : W ≤ 0 := by
  let δ := min (A - T) (1 - h * T) / 3
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr hT) (sub_pos.mpr hy)) (by norm_num)
  have hδN : 0 < A - (T + 2 * δ) := by
    unfold δ
    linarith [min_le_left (A - T) (1 - h * T)]
  have hδy : h * T + 2 * δ < 1 := by
    unfold δ
    linarith [min_le_right (A - T) (1 - h * T)]
  obtain ⟨C, hC⟩ := exists_nat_gt (1 / δ)
  let L (n : ℕ) := ⌊δ * n⌋₊
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 δ) :=
    Shared.tendsto_div_of_abs_sub_le hU
      (Eventually.of_forall (Shared.abs_floor_sub_le hδ.le))
  have hCL := (hL.const_mul (C : ℝ)).eventually (lt_mem_nhds ((div_lt_iff₀ hδ).mp hC))
  have hxL := (hL.sub hx).eventually (lt_mem_nhds (sub_pos.mpr hδ))
  have hXL := (hN.sub (hX.add (hL.const_mul 2))).eventually (lt_mem_nhds hδN)
  have hYL := ((hX.const_mul (h : ℝ)).add (hL.const_mul 2)).eventually (gt_mem_nhds hδy)
  have hbound := hH.const_mul ((C : ℝ) + 1)
  rw [hH0, mul_zero] at hbound
  refine le_of_tendsto_of_tendsto hW hbound ?_
  filter_upwards [hgood, hxL, hXL, hYL, hCL, hU (eventually_gt_atTop 0)]
    with n hg hstep hroom hgap hcount hn
  obtain ⟨homit, hmem, hpos, hd, hXS, hhX⟩ := hg
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← sub_div, lt_div_iff₀ hnR, zero_mul] at hstep
  rw [← mul_div_assoc, ← add_div, ← sub_div, lt_div_iff₀ hnR, zero_mul] at hroom
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_iff₀ hnR, one_mul] at hgap
  rw [← mul_div_assoc, lt_div_iff₀ hnR, one_mul] at hcount
  have hfin := rigid_two_padding (C := C) (N := N n) (L := L n)
    homit hmem hpos hd hXS hh hhX (by exact_mod_cast (sub_pos.mp hstep).le)
    (by exact_mod_cast (sub_pos.mp hroom).le) (by exact_mod_cast hgap.le)
    (by exact_mod_cast hcount.le)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hnR.le
  exact_mod_cast hfin

end Erdos361.Reciprocal
