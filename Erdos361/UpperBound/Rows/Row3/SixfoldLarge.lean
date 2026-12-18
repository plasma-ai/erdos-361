module

public import Erdos361.Certificates.Row3Caps.Sound
public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Scaled
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.Certificates.Row3Caps.Cover
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the sixfold orders above 45

At arity `6` the index of `exists_supportIndex` may have any order `e > 45`. Its projection has
`6|B| = e + d` with `d ∈ {1, 2, 3}` (`d ≤ 2` at even `e`), so the excess is `δ = d/6`, and the
heights of the pair and worst tails at `Y = 1/25` depend on `d` only. One chain of layers per
class counts each segment by at most `α e + β` labels with `β ≥ 0`, so its total decreases
in `e` and its value at the least order of the class above `45` bounds the class:

* `d = 1`, `e ≥ 47`: `6B` to `4/25`, `6B` without `6w` to `1/6`, the window to `13/75`, `5B` to
  `3/10`, `5B` without `5w` to `c`; total `554/12925`.
* `d = 2`, `e ≥ 46`: `6B` to `3/25`, `6B` without `6w` to `2/15`, the window, `5B` to `4/15`,
  `5B` without `5w` to `7/25`, `4B` to `c`; total `1393/30360`.
* `d = 3`, `e ≥ 51`: `6B` without `6w` to `1/10`, the window, `5B` without `5w` to `19/75`, `4B`
  without `4w` to `c`; total `8887/168300`.

Each total is below `μ = 3/55`, against the excess `P(67/220) > μ`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A1
open Certificates.Row3Caps (Seg SegHolds segCount delta beta val_delta val_beta6 val_frac)

/-- **The sixfold orders above 45**. Let the index of `exists_supportIndex` at arity `6` have
order `e > 45`. The chain of its class bounds `P(67/220)` by at most `8887/168300 < 3/55`,
against the excess. -/
theorem sixfold_large_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y T : ℕ → ℕ} {a Y : ℝ} {e : ℕ} {b w : ZMod e} {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a) (hY : 1 / 25 ≤ Y)
    (hexcess : 3 / 55 < P (67 / 220)) (he : 45 < e) (hβ : (e : ℝ) * (beta 6).val < B.card)
    (hrank : 6 * B.card + 2 ≤ e + 6) (hodd : Even 6 → e % 2 = 1 → 6 * B.card + 3 ≤ e + 6)
    (heven : Even 6 → e % 2 = 0 → 6 * B.card + 4 ≤ e + 6) (h0B : (0 : ZMod e) ∈ B)
    (hwB : w ∈ B) (hgrow : ∀ k ≤ 6, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1))
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 ((1 + Y) / (6 : ℕ))))
    (hz : Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
      (𝓝 (windowMass P Y ((1 + Y) / (6 : ℕ)))))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y))
    (hviol : ((beta 6).val : ℝ) * Y < windowMass P Y ((1 + Y) / (6 : ℕ)))
    (hfix : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B ∧
      ∀ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ windowHoles (S n) (y n) e (T n) w) :
    False := by
  have : NeZero e := ⟨by omega⟩
  -- The class `6|B| = e + d`.
  have hlo : e < 6 * B.card := by
    rw [val_beta6] at hβ
    push_cast at hβ
    have : (e : ℝ) < 6 * B.card := by linarith
    exact_mod_cast this
  have hodd' := hodd ⟨3, rfl⟩
  have heven' := heven ⟨3, rfl⟩
  have hδ (d : ℕ) (hk : 6 * B.card = e + d) : (delta 6 e B.card).val = d / 6 := by
    have hk' : ((6 * B.card : ℕ) : ℚ) = (e + d : ℕ) := by rw [hk]
    push_cast at hk'
    rw [val_delta, val_beta6, max_eq_left (by linarith)]
    linarith
  -- Each checked segment is counted by at most `α e + β` labels.
  have hlay {prev : ℚ} {s : Seg} {α β : ℝ} {e₀ : ℕ} (hprev : 1 / 25 ≤ prev)
      (hs : SegHolds 6 e B.card prev s) (hc : (segCount 6 e B.card s : ℝ) ≤ α * e + β)
      (hβ0 : 0 ≤ β) (he₀ : e₀ ≤ e) (he₀' : 0 < e₀) :
      P s.top.val - P prev ≤ (α + β / e₀) * ((s.top.val : ℝ) - prev) := by
    have hle := (Rat.cast_le (K := ℝ)).mpr hs.1
    exact le_of_mul_card_le (capSegment_le hP hY (by norm_num) hβ hviol h0B hwB hgrow hT hz hy
      hfix hprev hs) hc hβ0 he₀ he₀' (by linarith)
  have hcnt {N k p q : ℕ} (hk : 0 < k) (h : k * N ≤ p * e + q) :
      (N : ℝ) ≤ (p / k : ℝ) * e + q / k := by
    have h' : ((k * N : ℕ) : ℝ) ≤ (p * e + q : ℕ) := by exact_mod_cast h
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    push_cast at h'
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hk']
    linarith
  have hzero : P (1 / 25) = 0 := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ha
  rcases (by omega : 6 * B.card = e + 1 ∧ 47 ≤ e ∨ 6 * B.card = e + 2 ∧ 46 ≤ e ∨
    6 * B.card = e + 3 ∧ 51 ≤ e) with ⟨hk, he₀⟩ | ⟨hk, he₀⟩ | ⟨hk, he₀⟩
  · -- `d = 1`.
    have hδ := hδ 1 hk
    have c₁ := hlay (prev := 1 / 25) (s := ⟨⟨4, 24⟩, 1, 6, 3⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 1) (p := 0) (q := 4) (by norm_num)
        (by show 1 * (e - (6 * (B.card - 1) + 1)) ≤ 0 * e + 4; omega))
      (by norm_num) he₀ (by norm_num)
    have c₂ := hlay (prev := 4 / 25) (s := ⟨⟨1, 5⟩, 2, 6, 0⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 1) (p := 0) (q := 5) (by norm_num)
        (by show 1 * (e - 6 * (B.card - 1)) ≤ 0 * e + 5; omega))
      (by norm_num) he₀ (by norm_num)
    have c₃ := hlay (prev := 1 / 6) (s := ⟨⟨13, 74⟩, 0, 0, 0⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [val_frac]⟩
      (hcnt (k := 6) (p := 1) (q := 1) (by norm_num)
        (by show 6 * B.card ≤ 1 * e + 1; omega))
      (by norm_num) he₀ (by norm_num)
    have c₄ := hlay (prev := 13 / 75) (s := ⟨⟨3, 9⟩, 1, 5, 2⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 6) (p := 1) (q := 19) (by norm_num)
        (by show 6 * (e - (5 * (B.card - 1) + 1)) ≤ 1 * e + 19; omega))
      (by norm_num) he₀ (by norm_num)
    have c₅ := hlay (prev := 3 / 10) (s := ⟨⟨67, 219⟩, 2, 5, 0⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 6) (p := 1) (q := 25) (by norm_num)
        (by show 6 * (e - 5 * (B.card - 1)) ≤ 1 * e + 25; omega))
      (by norm_num) he₀ (by norm_num)
    norm_num [val_frac] at c₁ c₂ c₃ c₄ c₅
    linarith
  · -- `d = 2`.
    have hδ := hδ 2 hk
    have c₁ := hlay (prev := 1 / 25) (s := ⟨⟨3, 24⟩, 1, 6, 3⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 1) (p := 0) (q := 3) (by norm_num)
        (by show 1 * (e - (6 * (B.card - 1) + 1)) ≤ 0 * e + 3; omega))
      (by norm_num) he₀ (by norm_num)
    have c₂ := hlay (prev := 3 / 25) (s := ⟨⟨2, 14⟩, 2, 6, 0⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 1) (p := 0) (q := 4) (by norm_num)
        (by show 1 * (e - 6 * (B.card - 1)) ≤ 0 * e + 4; omega))
      (by norm_num) he₀ (by norm_num)
    have c₃ := hlay (prev := 2 / 15) (s := ⟨⟨13, 74⟩, 0, 0, 0⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [val_frac]⟩
      (hcnt (k := 6) (p := 1) (q := 2) (by norm_num)
        (by show 6 * B.card ≤ 1 * e + 2; omega))
      (by norm_num) he₀ (by norm_num)
    have c₄ := hlay (prev := 13 / 75) (s := ⟨⟨4, 14⟩, 1, 5, 2⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 6) (p := 1) (q := 14) (by norm_num)
        (by show 6 * (e - (5 * (B.card - 1) + 1)) ≤ 1 * e + 14; omega))
      (by norm_num) he₀ (by norm_num)
    have c₅ := hlay (prev := 4 / 15) (s := ⟨⟨7, 24⟩, 2, 5, 0⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 6) (p := 1) (q := 20) (by norm_num)
        (by show 6 * (e - 5 * (B.card - 1)) ≤ 1 * e + 20; omega))
      (by norm_num) he₀ (by norm_num)
    have c₆ := hlay (prev := 7 / 25) (s := ⟨⟨67, 219⟩, 1, 4, 2⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 3) (p := 1) (q := 5) (by norm_num)
        (by show 3 * (e - (4 * (B.card - 1) + 1)) ≤ 1 * e + 5; omega))
      (by norm_num) he₀ (by norm_num)
    norm_num [val_frac] at c₁ c₂ c₃ c₄ c₅ c₆
    linarith
  · -- `d = 3`.
    have hδ := hδ 3 hk
    have c₁ := hlay (prev := 1 / 25) (s := ⟨⟨1, 9⟩, 2, 6, 0⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 1) (p := 0) (q := 3) (by norm_num)
        (by show 1 * (e - 6 * (B.card - 1)) ≤ 0 * e + 3; omega))
      (by norm_num) he₀ (by norm_num)
    have c₂ := hlay (prev := 1 / 10) (s := ⟨⟨13, 74⟩, 0, 0, 0⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [val_frac]⟩
      (hcnt (k := 6) (p := 1) (q := 3) (by norm_num)
        (by show 6 * B.card ≤ 1 * e + 3; omega))
      (by norm_num) he₀ (by norm_num)
    have c₃ := hlay (prev := 13 / 75) (s := ⟨⟨19, 74⟩, 2, 5, 0⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 6) (p := 1) (q := 15) (by norm_num)
        (by show 6 * (e - 5 * (B.card - 1)) ≤ 1 * e + 15; omega))
      (by norm_num) he₀ (by norm_num)
    have c₄ := hlay (prev := 19 / 75) (s := ⟨⟨67, 219⟩, 2, 4, 0⟩) (by norm_num)
      ⟨by norm_num [val_frac], by norm_num [hδ, val_frac]⟩
      (hcnt (k := 3) (p := 1) (q := 6) (by norm_num)
        (by show 3 * (e - 4 * (B.card - 1)) ≤ 1 * e + 6; omega))
      (by norm_num) he₀ (by norm_num)
    norm_num [val_frac] at c₁ c₂ c₃ c₄
    linarith

end Erdos361.Row3
