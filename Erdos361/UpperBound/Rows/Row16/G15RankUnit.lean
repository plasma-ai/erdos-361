module

public import Erdos361.UpperBound.Rows.Row16.G15RankProfile
import Erdos361.Certificates.Row16G15Rank.UnitData
import Erdos361.Certificates.Row16R40Envelope.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A normalized affine bound for the finite half-pair rank orders -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Row16

open Certificates (NQ)
open Certificates.Row16R40Envelope (word occupancy point cast_point point_mono point_last
  point_budget cast_score)
open Certificates.Row16G15Rank (orders unitScore unitOK unit_ok)

private theorem cast_unitScore (e : ℕ) :
    ((unitScore e).val : ℝ) =
      let m := (e + 1) / 2
      let Q (j : ℕ) : ℝ := (point (NQ.ofNat 1) (NQ.ofNat 2) m j).val
      ∑ j ∈ Finset.range m, (occupancy e 60 m (word m j) : ℝ) * (Q (j + 1) - Q j) := by
  unfold unitScore
  rw [cast_score]

private theorem g15_profile_le_unitScore {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (he : 0 < e)
    (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 19 / 60)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC₀ : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s)) :
    (e : ℝ) * P s ≤ s * (unitScore e).val := by
  obtain ⟨V, z, hz, hmass, _, hcap⟩ :=
    g15_exists_labelWidths hP h60 he hs₀ hs₁ hb hC₀ hcard hmiss htail
  let m := (e + 1) / 2
  let Q (j : ℕ) : ℝ := (point (NQ.ofNat 1) (NQ.ofNat 2) m j).val
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hm : 0 < m := by dsimp [m]; omega
  have hmono : Monotone Q := point_mono _ _ _
  have hQ₀ : Q 0 = 0 := by simp [Q, cast_point]
  have hQm : Q m = 1 := by
    simpa [Q, NQ.val_ofNat] using
      (point_last (u := NQ.ofNat 1) (B := NQ.ofNat 2) hm (by norm_num [NQ.val_ofNat]))
  let cut j := s * Q j
  have hcut₀ : cut 0 = 0 := by simp [cut, hQ₀]
  have hcutm : cut m = s := by simp [cut, hQm]
  have hcut_mono : Monotone cut := fun _ _ h => mul_le_mul_of_nonneg_left (hmono h) hs
  have hh (j : ℕ) : (word m j : ℝ) * cut (j + 1) ≤ 2 * s := by
    have hQ : (word m j : ℝ) * Q (j + 1) ≤ 2 := by
      simpa [Q, NQ.val_ofNat] using point_budget (NQ.ofNat 1) (NQ.ofNat 2) m j
    dsimp [cut]
    rw [show (word m j : ℝ) * (s * Q (j + 1)) = ((word m j : ℝ) * Q (j + 1)) * s by ring]
    exact mul_le_mul_of_nonneg_right hQ hs
  have h := width_le_cutoffRectangles V z cut m hcut_mono hcut₀ hz
    (fun j => occupancy e 60 m (word m j))
    (fun j _ => hcap (word m j) (cut (j + 1)) (by unfold word; positivity) (hh j))
  have hsum :
      (∑ j ∈ Finset.range m, (occupancy e 60 m (word m j) : ℝ) * (cut (j + 1) - cut j)) =
        s * (unitScore e).val := by
    rw [cast_unitScore]
    change _ = s * ∑ j ∈ Finset.range m,
      (occupancy e 60 m (word m j) : ℝ) * (Q (j + 1) - Q j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [cut]
    ring
  rw [hcutm, hsum] at h
  exact hmass.trans h

private theorem g15_unit_endpoint {e : ℕ} {q : NQ} (h : unitOK e q = true)
    (hlo : (1 / 4 : ℝ) ≤ q.val) :
    (q.val : ℝ) * (unitScore e).val < (e : ℝ) * ((2 * (q.val : ℝ) - 1 / 6) / 7) := by
  have hR := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp h)
  have hnonneg : 0 ≤ 2 * (q.val : ℝ) - 1 / 6 := by linarith only [hlo]
  simp only [NQ.val_mul, NQ.val_nsmul, NQ.val_tsub, NQ.val_ofFrac _ (by decide : 0 < 7),
    NQ.val_ofFrac _ (by decide : 0 < 6), Rat.cast_mul, Rat.cast_natCast, Rat.cast_max,
    Rat.cast_sub, Rat.cast_div, Rat.cast_zero] at hR
  push_cast at hR
  rw [max_eq_left hnonneg] at hR
  convert hR using 1
  ring

/-- The finite odd half-pair orders are strictly below the benchmark throughout
the ordinary cutoff range, using the linear normalized width certificate. -/
theorem g15_profile_le_rankFinite {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (he : 11 ≤ e) (he' : e < 43) (ho : Odd e) (hno : ¬ e ∣ 60)
    (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 19 / 60)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC₀ : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s)) :
    P s < (2 * s - 1 / 6) / 7 := by
  have hmem : e ∈ orders := by
    have hodd : e % 2 = 1 := by obtain ⟨k, hk⟩ := ho; omega
    have h₁₅ : e ≠ 15 := fun h => hno (h ▸ (by decide : 15 ∣ 60))
    unfold orders
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hcert := Bool.and_eq_true_iff.mp (List.all_eq_true.mp unit_ok e hmem)
  let c := ((unitScore e).val : ℝ)
  have h₀ : (11 / 40 : ℝ) * c < (e : ℝ) * ((2 * (11 / 40) - 1 / 6) / 7) := by
    simpa [c, NQ.val_ofFrac _ (by decide : 0 < 40)] using
      g15_unit_endpoint (q := NQ.ofFrac 11 40) hcert.1
        (by norm_num [NQ.val_ofFrac _ (by decide : 0 < 40)])
  have h₁ : (19 / 60 : ℝ) * c < (e : ℝ) * ((2 * (19 / 60) - 1 / 6) / 7) := by
    simpa [c, NQ.val_ofFrac _ (by decide : 0 < 60)] using
      g15_unit_endpoint (q := NQ.ofFrac 19 60) hcert.2
        (by norm_num [NQ.val_ofFrac _ (by decide : 0 < 60)])
  have hscore : s * c < (e : ℝ) * ((2 * s - 1 / 6) / 7) := by
    by_cases h : c ≤ (e : ℝ) * (2 / 7)
    · nlinarith only [h₀, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs₀)]
    · nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hs₁)]
  have heP := g15_profile_le_unitScore hP h60 (by omega) hs₀ hs₁ hb hC₀ hcard hmiss htail
  exact lt_of_mul_lt_mul_left (heP.trans_lt hscore) (Nat.cast_nonneg e)

end Erdos361.Row16
