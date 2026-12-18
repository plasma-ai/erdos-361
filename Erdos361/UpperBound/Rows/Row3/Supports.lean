module

public import Erdos361.Certificates.Row3Caps.Sound
public import Erdos361.Certificates.Row3Supports.Sound
public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Scaled
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.Certificates.Row3Caps.Cover
import Erdos361.Certificates.Row3Supports.Cover
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Rows.Row3.SupportTails
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the support cases of the power caps

`exists_supportIndex` leaves a violation of the cap `Z_Y(t) ≤ β Y` at arity `6 ≤ h ≤ 9` in a
support case `(e, |B|)` of `Certificates.Row3Caps.supports`, or at `h = 6` above order `45`. In a
support case the normalized label masses of the prefix through `c = 67/220` (`T6.exists_massData`
under the unit `u` of `Certificates.Row3Supports.support_mass_le`) satisfy the facts of the
support certificate: first heights at least `1/25`, at least `(1 + 1/25)/h` outside `B`, floors
from the tails of every valid level (`level_tail`: `A1.pair_tail`, `A1.worst_tail`,
`mixed_tail` and `class_tail`, whose heights decrease in `Y ≥ 1/25`), packing, the symmetric
bound and the zero label. The certificate then bounds `P(c)` by `μ = 3/55`
(`support_case_false`).

The case `9-(8,1)` (`B = {0}`, target `4`) is by hand (`nine_eight_false`): label `0` is filled
from `H = 886/5625`, so the even labels are empty, each odd label has symmetric width `c - 1/4`,
and the pairs `{1, 3}` and `{5, 7}` each hold one occupied label at most, since `2c < 1 - H`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A1 T6
open Certificates.Row3Caps (delta beta supports val_delta val_beta9)
open Certificates.Row3Supports (Level LevelHolds fill Facts valid valid_sound support_mass_le)

/-- Multiplication by a unit carries the filled sets of `B` and `w` to those of their images. -/
theorem fill_image {e : ℕ} {f : ZMod e →+ ZMod e} (hf : Function.Injective f)
    (B : Finset (ZMod e)) (w : ZMod e) (lv : Level) :
    fill (B.image f) (f w) lv = (fill B w lv).image f := by
  rcases lv with ⟨kind, r, k⟩
  match kind with
  | 0 => exact (Finset.image_nsmul f B r).symm
  | 1 =>
    show (r • B.image f).erase (r • f w) = ((r • B).erase (r • w)).image f
    rw [Finset.image_erase hf, Finset.image_nsmul, map_nsmul]
  | 2 =>
    show k • (B.image f).erase (f w) + (r - k) • B.image f =
      (k • B.erase w + (r - k) • B).image f
    rw [Finset.image_add, Finset.image_nsmul, Finset.image_nsmul, Finset.image_erase hf]
  | n + 3 =>
    show (B.image f).erase (f w) + (r - 1) • B.image f = (B.erase w + (r - 1) • B).image f
    rw [Finset.image_add, Finset.image_nsmul, Finset.image_erase hf]

/-- **The tails of the valid levels.** At a violation `β Y < z` of the window mass at
`t = (1 + Y)/h` with `Y ≥ 1/25`, every label of the set filled by a valid level has a tail from
`(H + ε) n`, `H` the level's height at `Y = 1/25`: the tail heights are linear in `Y` and `s < δ Y`
with slopes at most `0`. -/
theorem level_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {y T : ℕ → ℕ} {Y z : ℝ}
    {h e : ℕ} {w : ZMod e} {B : Finset (ZMod e)} (hl : (U : Filter ℕ) ≤ atTop) (he : 0 < e)
    (hY : 1 / 25 ≤ Y) (hh : 1 ≤ h) (hβ : (e : ℝ) * (beta h).val < B.card)
    (hviol : ((beta h).val : ℝ) * Y < z) (hwB : w ∈ B)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 ((1 + Y) / h)))
    (hz : Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y))
    (hfix : ∀ᶠ n : ℕ in U, 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B ∧
      ∀ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ windowHoles (S n) (y n) e (T n) w)
    {lv : Level} (hlv : LevelHolds h e B.card lv) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in U, ∀ x : ℕ, (x : ZMod e) ∈ fill B w lv →
      (((Certificates.Row3Supports.height h e B.card lv).val : ℝ) + ε) * n ≤ x → x ∈ S n := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hY0 : (0 : ℝ) < Y := by linarith
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hfix4 : ∀ᶠ n : ℕ in U, 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B :=
    hfix.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  -- The excess over the cap: `δ = j - e β` and `j Y - e z < δ Y`.
  have hsY : (B.card : ℝ) * Y - e * z < (delta h e B.card).val * Y := by
    have hβq : (e : ℚ) * (beta h).val < B.card :=
      (Rat.cast_lt (K := ℝ)).mp (by push_cast; exact hβ)
    have hδ : ((delta h e B.card).val : ℝ) = B.card - e * (beta h).val := by
      rw [val_delta, max_eq_left (by linarith)]
      push_cast
      ring
    rw [hδ]
    have := mul_lt_mul_of_pos_left hviol he'
    linarith
  rcases lv with ⟨kind, r, k⟩
  match kind, hlv with
  | 0, hlv =>
    -- Pair tails of `r B` from `k` pairs.
    obtain ⟨hk, hr, hδk, hslope, hH⟩ := hlv
    dsimp only at hk hr hδk hslope hH
    generalize (delta h e B.card).val = δ at hsY hδk hslope hH
    generalize (Certificates.Row3Supports.height h e B.card ⟨0, r, k⟩).val = Hq at hH ⊢
    have hH₁ : (r : ℚ) * ((1 + 1 / 25) / h + 1 / 25 * δ) - r * (1 / 25) ≤ Hq :=
      hH ▸ le_max_left _ _
    have hδk' := (Rat.cast_le (K := ℝ)).mpr hδk
    have hslope' := (Rat.cast_le (K := ℝ)).mpr hslope
    have hH₁' := (Rat.cast_le (K := ℝ)).mpr hH₁
    push_cast at hδk' hslope' hH₁'
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hr' : (2 * k : ℝ) ≤ r := by exact_mod_cast hr
    have hr0 : (0 : ℝ) < r := by linarith
    have hkY : Y < 2 * k * (Y - 2 * (B.card * Y - e * z)) := by
      have h₁ := mul_lt_mul_of_pos_left hsY (by linarith : (0 : ℝ) < 4 * k)
      have h₂ := mul_le_mul_of_nonneg_right hδk' hY0.le
      linarith
    have hHY : ((2 * k + (r - 2 * k) : ℕ) : ℝ) * ((1 + Y) / h - Y + (B.card * Y - e * z)) <
        Hq + ε := by
      rw [show 2 * k + (r - 2 * k) = r by omega]
      have h₁ := mul_lt_mul_of_pos_left hsY hr0
      have h₂ : Y * (1 / h - 1 + δ) ≤ 1 / 25 * (1 / h - 1 + δ) :=
        mul_le_mul_of_nonpos_right hY (by linarith)
      have h₃ := mul_le_mul_of_nonneg_left h₂ hr0.le
      have e₁ : (r : ℝ) * ((1 + Y) / h - Y + (B.card * Y - e * z)) = r * (1 / h) +
          r * (Y * (1 / h - 1 + δ)) + (r * (B.card * Y - e * z) - r * (δ * Y)) := by ring
      have e₂ : (r : ℝ) * ((1 + 1 / 25) / h + 1 / 25 * δ) - r * (1 / 25) =
          r * (1 / h) + r * (1 / 25 * (1 / h - 1 + δ)) := by ring
      rw [e₁]
      rw [e₂] at hH₁'
      linarith
    have htail := pair_tail he hl hT hy hz hfix4 hkY hHY
    rw [show 2 * k + (r - 2 * k) = r by omega] at htail
    exact htail
  | 1, hlv =>
    -- Tails of `r B` without `r w`.
    obtain ⟨hr, hδ2, hslope, hH⟩ := hlv
    dsimp only at hr hδ2 hslope hH
    generalize (delta h e B.card).val = δ at hsY hδ2 hslope hH
    generalize (Certificates.Row3Supports.height h e B.card ⟨1, r, k⟩).val = Hq at hH ⊢
    have hH₁ : (r : ℚ) * ((1 + 1 / 25) / h) + ((r - 1 : ℕ) : ℚ) * (δ * (1 / 25)) -
        r * (1 / 25) ≤ Hq := hH ▸ le_max_left _ _
    have hr1 : 1 ≤ r := by omega
    have hδ2' := (Rat.cast_le (K := ℝ)).mpr hδ2
    have hslope' := (Rat.cast_le (K := ℝ)).mpr hslope
    have hH₁' := (Rat.cast_le (K := ℝ)).mpr hH₁
    push_cast [Nat.cast_sub hr1] at hδ2' hslope' hH₁'
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hsY2 : 2 * ((B.card : ℝ) * Y - e * z) < Y := by
      have := mul_le_mul_of_nonneg_right hδ2' hY0.le
      linarith
    have hHY : (r : ℝ) * ((1 + Y) / h - Y) + ((r : ℝ) - 1) * (B.card * Y - e * z) < Hq + ε := by
      have h₁ := mul_lt_mul_of_pos_left hsY (by linarith : (0 : ℝ) < r - 1)
      have h₂ : Y * (r / h - r + (r - 1) * δ) ≤ 1 / 25 * (r / h - r + (r - 1) * δ) :=
        mul_le_mul_of_nonpos_right hY (by linarith)
      have e₁ : (r : ℝ) * ((1 + Y) / h - Y) + ((r : ℝ) - 1) * (B.card * Y - e * z) =
          r * (1 / h) + Y * (r / h - r + (r - 1) * δ) +
            ((r - 1) * (B.card * Y - e * z) - (r - 1) * (δ * Y)) := by ring
      have e₂ : (r : ℝ) * ((1 + 1 / 25) / h) + (r - 1) * (δ * (1 / 25)) - r * (1 / 25) =
          r * (1 / h) + 1 / 25 * (r / h - r + (r - 1) * δ) := by ring
      rw [e₁]
      rw [e₂] at hH₁'
      linarith
    exact worst_tail he hl hwB hT hy hz hfix hsY2 hr hHY
  | 2, hlv =>
    -- Tails of `k` good pairs and `r - 2k` single labels.
    obtain ⟨hk, hr, hδk, hslope, hH⟩ := hlv
    dsimp only at hk hr hδk hslope hH
    generalize (delta h e B.card).val = δ at hsY hδk hslope hH
    generalize (Certificates.Row3Supports.height h e B.card ⟨2, r, k⟩).val = Hq at hH ⊢
    have hH₁ : (r : ℚ) * ((1 + 1 / 25) / h) + ((r - k : ℕ) : ℚ) * (δ * (1 / 25)) -
        r * (1 / 25) ≤ Hq := hH ▸ le_max_left _ _
    have hδk' := (Rat.cast_le (K := ℝ)).mpr hδk
    have hslope' := (Rat.cast_le (K := ℝ)).mpr hslope
    have hH₁' := (Rat.cast_le (K := ℝ)).mpr hH₁
    push_cast at hδk' hslope' hH₁'
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hρ : (0 : ℝ) < ((r - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - k)
    have hkY : Y < 2 * k * (Y - (B.card * Y - e * z)) := by
      have h₁ := mul_lt_mul_of_pos_left hsY (by linarith : (0 : ℝ) < 2 * k)
      have h₂ := mul_le_mul_of_nonneg_right hδk' hY0.le
      linarith
    have hHY : (r : ℝ) * ((1 + Y) / h - Y) + ((r - k : ℕ) : ℝ) * (B.card * Y - e * z) <
        Hq + ε := by
      have h₁ := mul_lt_mul_of_pos_left hsY hρ
      have h₂ : Y * (r / h - r + ((r - k : ℕ) : ℝ) * δ) ≤
          1 / 25 * (r / h - r + ((r - k : ℕ) : ℝ) * δ) :=
        mul_le_mul_of_nonpos_right hY (by linarith)
      have e₁ : (r : ℝ) * ((1 + Y) / h - Y) + ((r - k : ℕ) : ℝ) * (B.card * Y - e * z) =
          r * (1 / h) + Y * (r / h - r + ((r - k : ℕ) : ℝ) * δ) +
            (((r - k : ℕ) : ℝ) * (B.card * Y - e * z) - ((r - k : ℕ) : ℝ) * (δ * Y)) := by
        ring
      have e₂ : (r : ℝ) * ((1 + 1 / 25) / h) + ((r - k : ℕ) : ℝ) * (δ * (1 / 25)) -
          r * (1 / 25) = r * (1 / h) + 1 / 25 * (r / h - r + ((r - k : ℕ) : ℝ) * δ) := by ring
      rw [e₁]
      rw [e₂] at hH₁'
      linarith
    exact mixed_tail he hl hwB hT hy hz hfix hr hkY hHY
  | 3, hlv =>
    -- Class tails of `(B \ {w}) + (r - 1) B`.
    obtain ⟨hr, hδ1, hslope, hH⟩ := hlv
    dsimp only at hr hδ1 hslope hH
    generalize (delta h e B.card).val = δ at hsY hδ1 hslope hH
    generalize (Certificates.Row3Supports.height h e B.card ⟨3, r, k⟩).val = Hq at hH ⊢
    have hH₁ : (r : ℚ) * ((1 + 1 / 25) / h) + ((r - 1 : ℕ) : ℚ) * (δ * (1 / 25)) -
        ((r - 1 : ℕ) : ℚ) * (1 / 25) ≤ Hq := hH ▸ le_max_left _ _
    have hr1 : 1 ≤ r := by omega
    have hδ1' := (Rat.cast_le (K := ℝ)).mpr hδ1
    have hslope' := (Rat.cast_le (K := ℝ)).mpr hslope
    have hH₁' := (Rat.cast_le (K := ℝ)).mpr hH₁
    push_cast [Nat.cast_sub hr1] at hδ1' hslope' hH₁'
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hsY1 : (B.card : ℝ) * Y - e * z < Y := by
      have := mul_le_mul_of_nonneg_right hδ1' hY0.le
      linarith
    have hHY : (r : ℝ) * ((1 + Y) / h - Y) + Y + ((r - 1 : ℕ) : ℝ) * (B.card * Y - e * z) <
        Hq + ε := by
      push_cast [Nat.cast_sub hr1]
      have h₁ := mul_lt_mul_of_pos_left hsY (by linarith : (0 : ℝ) < r - 1)
      have h₂ : Y * (r / h - r + 1 + (r - 1) * δ) ≤ 1 / 25 * (r / h - r + 1 + (r - 1) * δ) :=
        mul_le_mul_of_nonpos_right hY (by linarith)
      have e₁ : (r : ℝ) * ((1 + Y) / h - Y) + Y + ((r : ℝ) - 1) * (B.card * Y - e * z) =
          r * (1 / h) + Y * (r / h - r + 1 + (r - 1) * δ) +
            ((r - 1) * (B.card * Y - e * z) - (r - 1) * (δ * Y)) := by ring
      have e₂ : (r : ℝ) * ((1 + 1 / 25) / h) + (r - 1) * (δ * (1 / 25)) - (r - 1) * (1 / 25) =
          r * (1 / h) + 1 / 25 * (r / h - r + 1 + (r - 1) * δ) := by ring
      rw [e₁]
      rw [e₂] at hH₁'
      linarith
    exact class_tail he hl hwB hT hy hz hfix hr hsY1 hHY
  | n + 4, hlv => exact (hlv : False).elim

/-- **The support cases close**. Let the index of `exists_supportIndex` be a support case
`(e, |B|)` of `Certificates.Row3Caps.supports` other than `9-(8,1)`. The normalized label
masses of the prefix through `67/220` satisfy the facts of the support certificate, which
bounds `P(67/220)` by `3/55`, against the excess. -/
theorem support_case_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y T : ℕ → ℕ} {a Y : ℝ} {h e : ℕ} {b w : ZMod e} {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a) (hY : 1 / 25 ≤ Y)
    (h60060 : ∀ᶠ n in U, 60060 ∣ n) (hexcess : 3 / 55 < P (67 / 220)) (hh₀ : 6 ≤ h)
    (hh₁ : h ≤ 9) (he : 0 < e) (hsupp : (e, B.card) ∈ supports h)
    (hne : (h, e, B.card) ≠ (9, 8, 1)) (hβ : (e : ℝ) * (beta h).val < B.card)
    (h0B : (0 : ZMod e) ∈ B) (hwB : w ∈ B) (hbB : b ∉ h • B)
    (hgrow : ∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1))
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 ((1 + Y) / h)))
    (hz : Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
      (𝓝 (windowMass P Y ((1 + Y) / h))))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y))
    (hviol : ((beta h).val : ℝ) * Y < windowMass P Y ((1 + Y) / h))
    (hfix : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B ∧
      ∀ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ windowHoles (S n) (y n) e (T n) w) :
    False := by
  have : NeZero e := ⟨he.ne'⟩
  have hl := hP.le_atTop
  have hh : 1 ≤ h := by omega
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hfix5 := hfix.mono fun _ h => h.2
  -- The target is a nonzero multiple of `gcd(60060, e)`.
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : h • (0 : ZMod e) ∈ h • B := Finset.nsmul_mem_nsmul h0B
    rw [nsmul_zero] at this
    exact hbB this
  have hdiv : Nat.gcd 60060 e ∣ b.val := by
    obtain ⟨n, hn6, hbn⟩ := (h60060.and (hfix.mono fun _ h => h.1)).exists
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hn6)
  obtain ⟨u, hu, hmass⟩ := support_mass_le hh₀ hh₁ hsupp hne hb0 hdiv
  obtain ⟨E, hE, ⟨D⟩⟩ := T6.exists_massData (s := 67 / 220) hP (by norm_num) he hu
  -- Multiplication by `u` normalizes the labels.
  let f := AddMonoidHom.mulLeft (u : ZMod e)
  have hf : Function.Injective f := fun _ _ h => hu.mul_left_cancel h
  have hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (u : ZMod e) * b :=
    hfix.mono fun _ h => by rw [h.1]
  have hF : Facts h e B.card (B.image f) ((u : ZMod e) * b) (f w) E D.height D.mass := by
    refine ⟨fun r hr => ha.trans (A15.first_height_ge_minimum D hP hr), fun r hr hrB => ?_,
      fun lv hlv r hr q hq hmem => ?_, fun r hr => D.packing r hr, fun r hr k hk hkr => ?_, ?_⟩
    · -- Labels outside `B` first appear above the window.
      have hwin : (1 + Y) / h ≤ D.height r := by
        refine le_of_tendsto_of_tendsto hT (D.first_limit r hr) ?_
        filter_upwards [D.first_mem_min r hr, hfix] with n hn hfn
        obtain ⟨⟨-, -⟩, hxS, hxl⟩ := mem_labelMembers.mp hn.1
        obtain ⟨-, -, -, hdvd, hBn, -⟩ := hfn
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        by_contra hlt
        apply hrB
        have hxB : ((D.first r n : ℕ) : ZMod e) ∈ B := by
          rw [← hBn]
          exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hxS
            (by exact_mod_cast (not_le.mp hlt).le), ZMod.cast_natCast hdvd _⟩
        refine Finset.mem_image.mpr ⟨_, hxB, ?_⟩
        show (u : ZMod e) * _ = _
        rw [hxl, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
      exact (div_le_div_of_nonneg_right (by linarith) hh'.le).trans hwin
    · -- A valid level floors `q` copies of the label.
      have hH := Certificates.NQ.val_nonneg (Certificates.Row3Supports.height h e B.card lv)
      have htail : A15.ProfileTail U S (u : ZMod e) ((u : ZMod e) * b - q • (r : ZMod e))
          (Certificates.Row3Supports.height h e B.card lv).val := by
        intro ε hε
        filter_upwards [level_tail hl he hY hh hβ hviol hwB hT hz hy hfix5 hlv hε] with n hn x hx
          hxH
        refine hn x ?_ hxH
        rw [← hx, fill_image hf] at hmem
        obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hmem
        exact hf hvx ▸ hv
      have hword := A15.first_word_ge_of_tail D hP hu (by exact_mod_cast hH) htail hb
        (fun _ : Fin q => r) (fun _ => hr) (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, add_sub_cancel])
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hword
      linarith
    · exact A15.width_le_symmetric D hP (by norm_num) he hk hu hb hr le_rfl
        (by rw [← nsmul_eq_mul]; exact hkr)
    · have := D.zero_mass
      have hmin : (1 : ℝ) / 25 ≤ min a (67 / 220) := le_min ha (by norm_num)
      linarith
  have hsum := hmass (Finset.mem_image.mpr ⟨0, h0B, map_zero f⟩)
    (Finset.card_image_of_injective _ hf) (Finset.mem_image_of_mem f hwB)
    (by
      rw [← Finset.image_nsmul]
      intro hm
      obtain ⟨v, hv, hvb⟩ := Finset.mem_image.mp hm
      exact hbB (hf hvb ▸ hv))
    (by
      rw [← Finset.image_nsmul, Finset.card_image_of_injective _ hf]
      have := hgrow 2 (by omega) (by norm_num)
      omega)
    hE hF
  rw [← D.total] at hsum
  nlinarith

/-- **The case `9-(8,1)`** (`B = {0}`). The target is `4`, and `2B = {0}` is filled from
`H = 2((1 + 1/25)/9 - 1/25 + δ/25) = 886/5625` (`δ = 2/25`). So `q` copies of a label `r` with
`q r ≡ 4` start at `(1 - H)/q`: the even labels exceed `c = 67/220`, and the odd labels have
symmetric width `c - 1/4`. The words `1 + 3` and `5 + 7` hit `4`, and `2c < 1 - H`, so each pair
holds one occupied label at most: `8 P(c) ≤ (c - 1/25) + 2(c - 1/4) < 24/55`. -/
theorem nine_eight_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y T : ℕ → ℕ} {a Y : ℝ} {b w : ZMod 8} {B : Finset (ZMod 8)}
    (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a) (hY : 1 / 25 ≤ Y)
    (h60060 : ∀ᶠ n in U, 60060 ∣ n) (hexcess : 3 / 55 < P (67 / 220)) (hcard : B.card = 1)
    (hβ : (8 : ℝ) * (beta 9).val < B.card) (h0B : (0 : ZMod 8) ∈ B) (hwB : w ∈ B)
    (hbB : b ∉ 9 • B)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 ((1 + Y) / (9 : ℕ))))
    (hz : Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
      (𝓝 (windowMass P Y ((1 + Y) / (9 : ℕ)))))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y))
    (hviol : ((beta 9).val : ℝ) * Y < windowMass P Y ((1 + Y) / (9 : ℕ)))
    (hfix : ∀ᶠ n : ℕ in U, (n : ZMod 8) = b ∧ 0 < y n ∧ y n ∈ S n ∧ 8 ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod 8) = B ∧
      ∀ r ∈ B, windowHoles (S n) (y n) 8 (T n) r ≤ windowHoles (S n) (y n) 8 (T n) w) :
    False := by
  have hl := hP.le_atTop
  have hfix5 := hfix.mono fun _ h => h.2
  -- The target is `4`.
  have hb4 : b = 4 := by
    have hb0 : b ≠ 0 := by
      rintro rfl
      have : 9 • (0 : ZMod 8) ∈ 9 • B := Finset.nsmul_mem_nsmul h0B
      rw [nsmul_zero] at this
      exact hbB this
    have hdiv : 4 ∣ b.val := by
      obtain ⟨n, hn6, hbn⟩ := (h60060.and (hfix.mono fun _ h => h.1)).exists
      rw [← hbn, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (by norm_num)).mpr ((by norm_num : 4 ∣ 60060).trans hn6)
    have key : ∀ b : ZMod 8, b ≠ 0 → 4 ∣ b.val → b = 4 := by decide
    exact key b hb0 hdiv
  -- Label `0` is filled from `H = 886/5625`.
  have hv : LevelHolds 9 8 1 ⟨0, 2, 1⟩ := valid_sound (by decide)
  have hlv : LevelHolds 9 8 B.card ⟨0, 2, 1⟩ := by
    rw [hcard]
    exact hv
  have hH : (Certificates.Row3Supports.height 9 8 B.card ⟨0, 2, 1⟩).val = 886 / 5625 := by
    obtain ⟨-, -, -, -, h⟩ := hv
    dsimp only at h
    rw [hcard, h, val_delta, val_beta9]
    norm_num
  obtain ⟨E, hE, ⟨D⟩⟩ := T6.exists_massData (s := 67 / 220) (d := 8) (u := 1) hP (by norm_num)
    (by norm_num) (by rw [Nat.cast_one]; exact isUnit_one)
  have hb : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod 8) * (n : ZMod 8) = 4 :=
    hfix.mono fun _ h => by rw [Nat.cast_one, one_mul, h.1, hb4]
  have htail : A15.ProfileTail U S ((1 : ℕ) : ZMod 8) 0 (886 / 5625) := by
    intro ε hε
    filter_upwards [level_tail hl (by norm_num) hY (by norm_num) hβ hviol hwB hT hz hy hfix5 hlv
      hε] with n hn x hx hxH
    refine hn x ?_ (by rw [hH]; push_cast; exact hxH)
    rw [Nat.cast_one, one_mul] at hx
    have h00 : 2 • (0 : ZMod 8) ∈ 2 • B := Finset.nsmul_mem_nsmul h0B
    rw [nsmul_zero, ← hx] at h00
    exact h00
  have hfloor {k q : ℕ} (hk : k ∈ E) (hq : (4 : ZMod 8) - q • (k : ZMod 8) = 0) :
      1 - 886 / 5625 ≤ q * D.height k := by
    have hword := A15.first_word_ge_of_tail D hP (by rw [Nat.cast_one]; exact isUnit_one)
      (by norm_num) htail hb (fun _ : Fin q => k) (fun _ => hk) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hq, add_sub_cancel])
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hword
  have hpair {k₁ k₂ : ℕ} (h₁ : k₁ ∈ E) (h₂ : k₂ ∈ E) (hk : (k₁ : ZMod 8) + k₂ = 4) : False := by
    have hword := A15.first_word_ge_of_tail D hP (by rw [Nat.cast_one]; exact isUnit_one)
      (by norm_num) htail hb ![k₁, k₂] (fun i => by fin_cases i <;> assumption) (by
        rw [Fin.sum_univ_two, add_zero]
        exact hk)
    rw [Fin.sum_univ_two] at hword
    have := (D.height_mem k₁ h₁).2
    have := (D.height_mem k₂ h₂).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hword
    linarith
  -- The occupied labels are odd, each of width at most `c - 1/4`, one in each pair.
  have hodd : ∀ k ∈ E, (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) ∧ D.mass k ≤ 67 / 220 - 1 / 4 := by
    intro k hk
    obtain ⟨hk0, hk8⟩ := Finset.mem_Ioo.mp (hE hk)
    have hc := (D.height_mem k hk).2
    have hodd {k : ℕ} (hk : k ∈ E) (hq : (4 : ZMod 8) - 4 • (k : ZMod 8) = 0)
        (hhit : ((4 : ℕ) : ZMod 8) * (k : ZMod 8) = 4) : D.mass k ≤ 67 / 220 - 1 / 4 := by
      have h₁ := hfloor hk hq
      have h₂ := A15.width_le_symmetric (h := 4) D hP (by norm_num) (by norm_num) (by norm_num)
        (by rw [Nat.cast_one]; exact isUnit_one) hb hk le_rfl hhit
      push_cast at h₁ h₂
      exact h₂.trans (max_le (le_refl _) (by linarith))
    interval_cases k
    · exact ⟨Or.inl rfl, hodd hk (by decide) (by decide)⟩
    · have := hfloor (q := 2) hk (by decide)
      push_cast at this
      linarith
    · exact ⟨Or.inr (Or.inl rfl), hodd hk (by decide) (by decide)⟩
    · have := hfloor (q := 1) hk (by decide)
      push_cast at this
      linarith
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hodd hk (by decide) (by decide)⟩
    · have := hfloor (q := 2) hk (by decide)
      push_cast at this
      linarith
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hodd hk (by decide) (by decide)⟩
  have hcardE : E.card ≤ 2 := by
    have := Finset.card_le_card_of_injOn (t := Finset.range 2) (fun k => k / 4)
      (fun k hk => by
        have := (hodd k hk).1
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
      (fun k₁ h₁ k₂ h₂ heq => by
        have o₁ := (hodd k₁ h₁).1
        have o₂ := (hodd k₂ h₂).1
        simp only at heq
        by_contra hne
        have : (k₁ = 1 ∧ k₂ = 3) ∨ (k₁ = 3 ∧ k₂ = 1) ∨ (k₁ = 5 ∧ k₂ = 7) ∨
            (k₁ = 7 ∧ k₂ = 5) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpair h₁ h₂ (by decide)
        · exact hpair h₂ h₁ (by decide)
        · exact hpair h₁ h₂ (by decide)
        · exact hpair h₂ h₁ (by decide))
    rwa [Finset.card_range] at this
  have hsumE : ∑ k ∈ E, D.mass k ≤ 2 * (67 / 220 - 1 / 4) := by
    have h₁ := Finset.sum_le_card_nsmul E D.mass (67 / 220 - 1 / 4) fun k hk => (hodd k hk).2
    rw [nsmul_eq_mul] at h₁
    have h₂ : (E.card : ℝ) ≤ 2 := by exact_mod_cast hcardE
    nlinarith
  have h0E : 0 ∉ E := fun h => lt_irrefl 0 (Finset.mem_Ioo.mp (hE h)).1
  have htotal := D.total
  rw [Finset.sum_insert h0E] at htotal
  have := D.zero_mass
  have hmin : (1 : ℝ) / 25 ≤ min a (67 / 220) := le_min ha (by norm_num)
  push_cast at htotal
  linarith

end Erdos361.Row3
