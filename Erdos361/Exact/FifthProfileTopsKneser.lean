module

public import Erdos361.Certificates.LowBandsDense.Sound
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.UpperBound.Shared.KneserQuotient

/-! # Projections of dense sets of labels in the fifth band -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {d h : ℕ} [NeZero d] {A : Finset (ZMod d)} {b : ZMod d}

/-- The stabilizer quotient misses the projected target. Its kernel lies in the
sumset since the zero label belongs to the support. -/
private theorem fifth_profile_tops_projection (hh : 0 < h) (h0 : 0 ∈ A)
    (hmiss : ¬ WordSum A h b) :
    ∃ e : ℕ, 0 < e ∧ e ∣ d ∧ (ZMod.cast b : ZMod e) ≠ 0 ∧
      h * (A.image (ZMod.cast : ZMod d → ZMod e)).card + 2 ≤ e + h ∧
      e * A.card ≤ d * (A.image (ZMod.cast : ZMod d → ZMod e)).card ∧
      (∀ y : ZMod d, (ZMod.cast y : ZMod e) = 0 → WordSum A h y) := by
  have hm : b ∉ OpenMathAgents.sumFinset (fun _ : Fin h => A) := by
    rwa [mem_sumFinset_iff_wordSum h0]
  obtain ⟨e, hed, he, hpre, -, -, hrank, hcard⟩ :=
    Shared.kneserZModQuotient d h (fun _ => A) hh fun _ => ⟨0, h0⟩
  have hker (y : ZMod d) (hy : (ZMod.cast y : ZMod e) = 0) : WordSum A h y := by
    rw [← mem_sumFinset_iff_wordSum h0, hpre, hy, ← ZMod.cast_zero (n := d), ← hpre,
      mem_sumFinset_iff_wordSum h0]
    exact ⟨[], by simp, by simp, by simp⟩
  refine ⟨e, he, hed, fun hb => hmiss (hker b hb), ?_, ?_, hker⟩
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      using hrank b hm
  · rw [Nat.mul_comm e, Nat.mul_comm d]
    exact hcard ⟨0, hh⟩

/-- Kneser's bound for the image of one set in all slots. -/
theorem fifth_profile_tops_kneser (hh : 0 < h) (h0 : 0 ∈ A) (hmiss : ¬ WordSum A h b) :
    ∃ e : ℕ, 0 < e ∧ e ∣ d ∧ (ZMod.cast b : ZMod e) ≠ 0 ∧
      h * ((A.image (ZMod.cast : ZMod d → ZMod e)).card - 1) + 2 ≤ e := by
  obtain ⟨e, he, hed, hb, hrank, -, -⟩ := fifth_profile_tops_projection hh h0 hmiss
  refine ⟨e, he, hed, hb, ?_⟩
  set B := A.image (ZMod.cast : ZMod d → ZMod e)
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ h0⟩
  have hsub : h * (B.card - 1) + h = h * B.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  omega

/-- Above density two divided by the number of slots, the image consists of
zero alone. Hence the sumset is the entire kernel of the projection. -/
theorem fifth_profile_tops_small (hd : 0 < d) (hh : 0 < h) (h0 : 0 ∈ A)
    (hmiss : ¬ WordSum A h b) (hcard : 2 * d < h * A.card) :
    ∃ e : ℕ, 0 < e ∧ e ∣ d ∧ (ZMod.cast b : ZMod e) ≠ 0 ∧ e * A.card ≤ d ∧
      (∀ y ∈ A, (ZMod.cast y : ZMod e) = 0) ∧
      (∀ y : ZMod d, (ZMod.cast y : ZMod e) = 0 → WordSum A h y) := by
  obtain ⟨e, he, hed, hb, hrank, hsize, hker⟩ := fifth_profile_tops_projection hh h0 hmiss
  set B := A.image (ZMod.cast : ZMod d → ZMod e)
  have hbig : 2 * e < h * B.card := by
    apply (Nat.mul_lt_mul_left hd).mp
    calc
      d * (2 * e) = e * (2 * d) := by ac_rfl
      _ < e * (h * A.card) := Nat.mul_lt_mul_of_pos_left hcard he
      _ = h * (e * A.card) := by ac_rfl
      _ ≤ h * (d * B.card) := Nat.mul_le_mul_left _ hsize
      _ = d * (h * B.card) := by ac_rfl
  have hsingle : B.card ≤ 1 := by
    by_contra htwo
    have := Nat.mul_le_mul_left h (show 2 ≤ B.card by omega)
    omega
  have hz : (0 : ZMod e) ∈ B := Finset.mem_image.mpr ⟨0, h0, ZMod.cast_zero⟩
  refine ⟨e, he, hed, hb, ?_, fun y hy => ?_, hker⟩
  · exact hsize.trans (by simpa using Nat.mul_le_mul_left d hsingle)
  · exact Finset.card_le_one.mp hsingle _ (Finset.mem_image_of_mem _ hy) _ hz

end Erdos361.Reciprocal
