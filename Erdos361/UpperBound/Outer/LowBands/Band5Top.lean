module

public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band5
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Positivity

/-! # Bounded top quotients of band five

At the join `4/21`, the top supports of orders 40 through 51 on targets divisible by `420`
either satisfy the packing cap or have at most five labels after projection to order 22. The
projected row gives the bound `5/231` if no fiber at that missing order is more than half full.
At orders 38 and 39, the packing cap bounds the profile by `1/42`. -/

@[expose] public section

namespace Erdos361

open Filter Certificates.LowBandsDense

/-- The proper divisor representing the normalized target is the gcd of the target and order. -/
private theorem exists_gcd_target {d n : ℕ} [NeZero d] (hdn : ¬ d ∣ n) :
    ∃ σ : ZMod d ≃+ ZMod d, σ (n : ZMod d) = (n.gcd d : ℕ) ∧ n.gcd d < d := by
  obtain ⟨σ, b, hbd, hbl, hgb, hσ⟩ := exists_divisor_target hdn
  obtain ⟨q, hq⟩ := hbd
  have hq0 : 0 < q := by
    by_contra h
    exact NeZero.ne d (by simp [hq, Nat.eq_zero_of_not_pos h])
  have hmul : d ∣ q * n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul, ← nsmul_eq_mul]
    apply σ.injective
    rw [map_zero, map_nsmul, hσ, nsmul_eq_mul,
      ← Nat.cast_mul, mul_comm q b, ← hq, ZMod.natCast_self]
  have hbn : b ∣ n := Nat.dvd_of_mul_dvd_mul_left hq0 (by rwa [mul_comm q b, ← hq])
  have hgcd : n.gcd d = b := Nat.dvd_antisymm (hgb _ (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_left _ _)) (Nat.dvd_gcd hbn ⟨q, hq⟩)
  exact ⟨σ, by rwa [hgcd], by rwa [hgcd]⟩

/-- Reduction modulo 22 identifies the same pairs as doubling modulo 44. Doubling commutes
with the automorphism, so the projected cardinality can be read from the normalized row. -/
private theorem card_cast_image_eq_card_double_image (A : Finset (ZMod 44))
    (σ : ZMod 44 ≃+ ZMod 44) :
    (A.image (ZMod.cast : ZMod 44 → ZMod 22)).card =
      ((A.image σ).image fun r => r + r).card := by
  classical
  let δ (r : ZMod 22) : ZMod 44 := (2 * r.val : ℕ)
  have hδ : Function.Injective δ := by
    intro r s hrs
    calc r = (r.val : ZMod 22) := (ZMod.natCast_zmod_val r).symm
      _ = (s.val : ZMod 22) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (Nat.ModEq.mul_left_cancel' (c := 2) (by decide)
          ((ZMod.natCast_eq_natCast_iff _ _ _).mp hrs))
      _ = s := ZMod.natCast_zmod_val s
  have hdouble (r : ZMod 44) : δ (r.cast : ZMod 22) = r + r := by
    calc
      δ (r.cast : ZMod 22) = ((2 * (r.val % 22) : ℕ) : ZMod 44) := by
        simp only [δ, ZMod.cast_eq_val, ZMod.val_natCast]
      _ = ((2 * r.val : ℕ) : ZMod 44) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        ((Nat.mod_modEq r.val 22).mul_left' 2)
      _ = r + r := by rw [two_mul, Nat.cast_add, ZMod.natCast_zmod_val]
  have himage : ((A.image (ZMod.cast : ZMod 44 → ZMod 22)).image δ).image σ =
      (A.image σ).image (fun r => r + r) := by
    simp only [Finset.image_image, Function.comp_def, hdouble, map_add]
  simpa only [Finset.card_image_of_injective _ σ.injective, Finset.card_image_of_injective _ hδ]
    using congrArg Finset.card himage

/-- **Band-five bounded top supports.** At the join `4/21`, on targets divisible by `420`, a
quotient of order `40 ≤ d < 52` dividing the least positive members, whose row is a support of
arity `5` with sums missing the target, bounds the profile by `1/42` when no fiber is more than
half full at order 22 if that order divides the least positive member and misses the target. -/
theorem band5_top_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    {d : ℕ} (hd40 : 40 ≤ d) (hd52 : d < 52)
    (hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d))
    (hhalf : ∀ᶠ n : ℕ in U, 22 ∣ leastPositive (S n) → ¬ 22 ∣ n →
      ∀ r : ZMod 22, 2 * (windowFiber (S n) (leastPositive (S n)) 22 ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / 22) :
    P (4 / 21) ≤ 1 / 42 := by
  have hd0 : 0 < d := by omega
  let : NeZero d := ⟨hd0.ne'⟩
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht d
  obtain ⟨n, hn, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hmiss
  have hb' : ∀ᶠ m : ℕ in U, (m : ZMod d) = (n : ZMod d) := hb.mono fun _ h => h.trans hbn.symm
  have hrows := packingRows_of_profile hP hd0 ht ha (hrow.mono fun _ h => h.1) hL hA hb'
  obtain ⟨σ, hσ, hlt⟩ := exists_gcd_target hdn
  have hgcd : Nat.gcd d 420 ∣ Nat.gcd n d := Nat.dvd_gcd
    ((Nat.gcd_dvd_right d 420).trans hn) (Nat.gcd_dvd_left d 420)
  rcases band5_topCap hd40 hd52 (Nat.gcd_dvd_right n d) hlt hgcd (hS.image σ)
      (by rwa [← hσ, wordSum_image_iff]) (hσ ▸ hrows.image σ) with hsum | ⟨rfl, hgcd4, hcard⟩
  · rw [show ∑ r, μ (σ.symm r) = ∑ r, μ r from Equiv.sum_comp σ.symm.toEquiv μ,
      sum_labelMass hP.toIsProfile hL] at hsum
    exact le_of_mul_le_mul_left hsum (by positivity)
  · have hdiv : 22 ∣ 44 := by norm_num
    have h22n : ¬ 22 ∣ n := by
      intro hn22
      have := Nat.dvd_gcd hn22 hdiv
      rw [hgcd4] at this
      norm_num at this
    have hcardA : (A.image (ZMod.cast : ZMod 44 → ZMod 22)).card ≤ 5 := by
      rwa [card_cast_image_eq_card_double_image A σ]
    refine (profile_le_of_sparse (d := 22) (m := 5) hP.toIsProfile ht (by norm_num) ?_).trans
      (by norm_num)
    filter_upwards [hx, hrow, hA, hb', hhalf] with m hxm hrowm hAm hbm hhalfm
    have hdvd := hdiv.trans hrowm.1
    have h22m : ¬ 22 ∣ m := by
      simpa only [← ZMod.natCast_eq_zero_iff, ← ZMod.cast_natCast hdiv, hbm] using h22n
    refine ⟨hxm, hdvd, ?_, hhalfm hdvd h22m⟩
    rw [← image_cast_rowResidues hdiv, hAm]
    exact hcardA

/-- **Band-five top supports at orders 38 and 39.** At the join `4/21`, on targets divisible by
`420`, a quotient of order 38 or 39 dividing the least positive members, whose row is a
support of arity `5` with sums missing the target, bounds the profile by `1/42`. -/
theorem band5_top_edge_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    {d : ℕ} (hd : d = 38 ∨ d = 39)
    (hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d)) :
    P (4 / 21) ≤ 1 / 42 := by
  have hd0 : 0 < d := by omega
  let : NeZero d := ⟨hd0.ne'⟩
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht d
  obtain ⟨n, hn, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile hP hd0 ht ha (hrow.mono fun _ h => h.1) hL hA
    (hb.mono fun _ h => h.trans hbn.symm)
  have hsum := sum_le_of_topCap (fun c hcd hcl hgc => band5_topEdgeCap hd hcd hcl
    (hgc _ (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hn))) hdn hS hmiss hrows
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  exact le_of_mul_le_mul_left hsum (by positivity)

end Erdos361
