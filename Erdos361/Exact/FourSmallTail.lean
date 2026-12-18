module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Counting a tail of residue classes

When at least three sevenths of the labels are filled beyond a
threshold, the limiting profile grows at least that fast there.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Each complete block of length e contributes one member per label. -/
private theorem four_small_blocks {S : AddSubmonoid ℕ} {e L R : ℕ} [NeZero e]
    {C : Finset (ZMod e)} (he : 3 * e ≤ 7 * C.card) (hl : L ≤ R)
    (ht : ∀ y : ℕ, (y : ZMod e) ∈ C → L < y → y ∈ S) :
    3 * R + 7 * semigroupPrefixCard S L ≤ 7 * semigroupPrefixCard S R + 3 * L + 3 * e := by
  classical
  let q := (R - L) / e
  let D := C ×ˢ Finset.range q
  let T := (Finset.Ioc L R).filter (· ∈ S)
  let f (p : ZMod e × ℕ) := L + 1 + (p.1 - ↑(L + 1)).val + p.2 * e
  have hf (p : ZMod e × ℕ) : (f p : ZMod e) = p.1 := by
    simp only [f, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
      mul_zero, add_zero, add_sub_cancel]
  have hp : 0 < e := NeZero.pos _
  have hmaps : Set.MapsTo f D T := by
    intro p h
    obtain ⟨hc, hq⟩ := Finset.mem_product.mp h
    have hi := Nat.mul_le_mul_right e (show p.2 + 1 ≤ q from Finset.mem_range.mp hq)
    rw [Nat.add_mul, one_mul] at hi
    have hbound := hi.trans (Nat.div_mul_le_self (R - L) e)
    have hlo : L < f p := by dsimp [f]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, ?_⟩, ht _ (by rwa [hf]) hlo⟩
    have hval := ZMod.val_lt (p.1 - (↑(L + 1) : ZMod e))
    dsimp [f]
    omega
  have hinj : Set.InjOn f D := by
    rintro ⟨r, i⟩ _ ⟨w, j⟩ _ heq
    have h : r = w := (hf (r, i)).symm.trans ((congrArg Nat.cast heq).trans (hf (w, j)))
    subst w
    simpa only [f, Nat.add_left_cancel_iff, mul_left_inj' hp.ne', Prod.mk.injEq,
      true_and] using heq
  have hcount := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product, Finset.card_range] at hcount
  have hsize := Nat.mul_le_mul_right q he
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm e q] at hsize
  have hrest : R - L < q * e + e := by
    rw [Nat.mul_comm q, ← Nat.mul_succ]
    exact Nat.lt_mul_div_succ _ hp
  rw [Shared.semigroupPrefixCard_eq_add S hl]
  unfold T at hcount
  omega

/-- Count the labels between the two cutoffs and pass to the limit. -/
theorem four_small_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u z t : ℝ} {e : ℕ} [NeZero e] {C : Finset (ZMod e)}
    {F : ℕ → ℝ} (hP : StandingProfile U S P a) (he : 3 * e ≤ 7 * C.card)
    (hz : 0 ≤ z) (hu : u < z) (ht : z ≤ t)
    (hF : Tendsto (fun n => F n / n) U (𝓝 u))
    (htail : ∀ᶠ n in U, ∀ y : ℕ, (y : ZMod e) ∈ C → F n ≤ y → y ∈ S n) :
    3 * (t - z) / 7 ≤ P t - P z := by
  have hL := Shared.tendsto_div_of_abs_sub_le hP.le_atTop
    (Eventually.of_forall (Shared.abs_floor_sub_le hz))
  have hR := Shared.tendsto_div_of_abs_sub_le hP.le_atTop
    (Eventually.of_forall (Shared.abs_floor_sub_le (hz.trans ht)))
  have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
  suffices 3 * t + 7 * P z ≤ 7 * P t + 3 * z + 3 * 0 by linarith
  refine le_of_tendsto_of_tendsto ((hR.const_mul 3).add ((hP.tendsto z).const_mul 7))
    ((((hP.tendsto t).const_mul 7).add (hL.const_mul 3)).add (he0.const_mul 3)) ?_
  filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hF.eventually (gt_mem_nhds hu),
    htail] with n hn hfn htn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : ⌊z * n⌋₊ ≤ ⌊t * n⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right ht hn'.le)
  have h := four_small_blocks he hle (S := S n) fun y hy hyz =>
    htn y hy (((div_lt_iff₀ hn').mp hfn).trans (Nat.lt_of_floor_lt hyz)).le
  simp only [prefixDensity, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hn']
  exact_mod_cast h

end Erdos361.Reciprocal
