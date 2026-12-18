module

public import Erdos361.UpperBound.Anchors.A15.PureEight
public import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Algebra.Field.ZMod

/-! # Normalized supports of a fixed prime eightfold quotient -/

@[expose] public section

open Filter
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.A15

open Shared Certificates.A15Powers

/-- An eventually constant actual quotient at a prime order has a fixed
normalization sending the omitted target to one and preserving its rank. -/
theorem exists_normalized_eight_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {e r : ℕ} [Fact e.Prime]
    (hx : ∀ᶠ n in U, 0 < x n)
    (hquot : ∀ᶠ n in U, ActualEightfoldQuotient (S n) n (x n) e (T n))
    (hrank : ∀ᶠ n in U,
      ((rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)).card = r) :
    ∃ (u : ℕ) (Q : Finset (ZMod e)) (R : Finset ℕ),
      IsUnit (u : ZMod e) ∧ Q.card = r ∧ R.card = r ∧ 0 ∈ R ∧ R ⊆ Finset.range e ∧
      (∀ j ∈ R, ∃ p ∈ Q, (u : ZMod e) * p = (j : ZMod e)) ∧
      (∀ core : List ℕ, core.toFinset ⊆ R → 1 ∉ power e core 8) ∧
      ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = 1 ∧ 0 < x n ∧ e ∣ x n ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q := by
  have he : e.Prime := Fact.out
  have : NeZero e := ⟨he.ne_zero⟩
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨n, hQn, hbn, hact, hr⟩ := (hQ.and (hb.and (hquot.and hrank))).exists
  obtain ⟨_, _, hm, _, _, _⟩ := hact
  change (n : ZMod e) ∉ sumFinset (fun _ : Fin 8 =>
    (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)) at hm
  rw [hbn, hQn] at hm
  have hQ₀ : (0 : ZMod e) ∈ Q := by
    rw [← hQn]
    exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hbnz : b ≠ 0 := by
    rintro rfl
    exact hm ((mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hQ₀, by simp⟩)
  let u := b⁻¹.val
  have hu' : (u : ZMod e) = b⁻¹ := ZMod.natCast_zmod_val _
  have hub : (u : ZMod e) * b = 1 := by
    rw [hu', inv_mul_cancel₀ hbnz]
  have hu : IsUnit (u : ZMod e) := isUnit_iff_ne_zero.mpr fun hn => by
    rw [hn, zero_mul] at hub
    exact zero_ne_one hub
  let R := Q.image (fun p => ((u : ZMod e) * p).val)
  have hR₀ : 0 ∈ R := Finset.mem_image.mpr ⟨0, hQ₀, by simp⟩
  have hcard : Q.card = r := hQn ▸ hr
  have hRcard : R.card = r := by
    rw [Finset.card_image_of_injective _ ?_, hcard]
    intro v w h
    apply hu.mul_left_cancel
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod e) h
  have hbound : R ⊆ Finset.range e := by
    intro j hj
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  have hnormalized : ∀ j ∈ R, ∃ p ∈ Q, (u : ZMod e) * p = (j : ZMod e) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨p, hp, (ZMod.natCast_zmod_val _).symm⟩
  refine ⟨u, Q, R, hu, hcard, hRcard, hR₀, hbound, hnormalized, ?_, ?_⟩
  · intro core hc hmem
    obtain ⟨p, hp, hp₁⟩ := power_list_lifts
      (fun j hj => hnormalized j (hc (List.mem_toFinset.mpr hj))) 8 1 hmem
    apply hm
    have hp₁' : (u : ZMod e) * p = 1 := by simpa only [Nat.cast_one] using hp₁
    have hpb : p = b := hu.mul_left_cancel (hp₁'.trans hub.symm)
    rwa [hpb] at hp
  · filter_upwards [hQ, hb, hquot, hx] with n hQn hbn hact hx₀
    exact ⟨by rwa [hbn], hx₀, hact.2.1, hQn⟩

end Erdos361.A15
