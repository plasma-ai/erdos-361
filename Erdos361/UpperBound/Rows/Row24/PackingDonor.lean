module

public import Erdos361.UpperBound.Anchors.A10.Donor
public import Erdos361.UpperBound.General.LeastWindows
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row24.SixfoldHeavy
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: short donors in packing band O

The consecutive triple puts the excess in the short donor. Where its
available width is at most six times the donor floor, only types with
`d k ≤ 5` remain. Compatible Lev blocks have a single no-hit threshold.
The fivefold block also charges a residue class to the shell above the
four reversed windows.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

/-- The consecutive triple forces a positive short donor under excess. -/
theorem exists_packingDonor (hP : StandingProfile U S P a) (ha : 0 < a)
    (hs : 4 * a ≤ s) (haB : a ≤ (5 * s - 1) / 11) (hex : (5 * s - 1) / 11 < P s)
    (hthree : leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 ≤ a) :
    (5 * s - 1) / 11 - a < P (s - 3 * a) ∧
      Nonempty (A10.PrefixDonor U S P a (s - 3 * a)) := by
  simp only [leastWindow, leastWindowTop, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, one_mul, sub_zero, windowMass] at hthree
  have hfloor : (5 * s - 1) / 11 - a < P (s - 3 * a) := by
    rw [show s - a - a = s - 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring] at hthree
    linarith
  exact ⟨hfloor, A10.exists_prefixDonor hP (by linarith) (by linarith)⟩

/-- The width gate excludes every type with product at least six. -/
theorem packingDonor_product_le (D : A10.PrefixDonor U S P a (s - 3 * a))
    (hp : 0 < P (s - 3 * a)) (hfloor : (5 * s - 1) / 11 - a < P (s - 3 * a))
    (hwidth : s - 4 * a ≤ 6 * ((5 * s - 1) / 11 - a)) : D.d * D.k ≤ 5 := by
  by_contra! h
  have hd : (6 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast Nat.succ_le_of_lt h
  have hroom := D.b_le
  linarith only [D.span, hroom, hwidth, hfloor, mul_le_mul_of_nonneg_right hd hp.le]

/-- For compatible arities below the first left endpoint at or above the target, every right
endpoint is at most the target. The threshold is at most eleven on the packing band. -/
theorem packingDonor_threshold (hP : StandingProfile U S P a) (D : A10.PrefixDonor U S P a t)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hd : D.d ∣ 420) (ha : 1 / 11 ≤ a) (hp : 0 < P t) :
    ∃ q ≤ 11, (∀ h, q ≤ h → 1 ≤ D.left h) ∧
      ∀ h, h < q → 2 * D.k ≤ h → (h : ZMod D.d) * D.r = 0 → D.right h ≤ 1 := by
  have hk : (1 : ℝ) ≤ D.k := by exact_mod_cast Nat.succ_le_of_lt D.k_pos
  have hkd : 0 ≤ (D.k : ℝ) * D.d * P t :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp.le
  have hleft : 1 ≤ D.left 11 := by
    unfold A10.PrefixDonor.left
    push_cast
    nlinarith only [ha, mul_le_mul_of_nonneg_left D.span (show 0 ≤ (2 : ℝ) * D.k by positivity),
      mul_le_mul_of_nonneg_right (show (D.k : ℝ) + 1 ≤ 2 * D.k by linarith) hkd]
  classical
  have hex : ∃ h : ℕ, 1 ≤ D.left h := ⟨11, hleft⟩
  let q := Nat.find hex
  refine ⟨q, Nat.find_min' hex hleft, ?_, ?_⟩
  · intro h hh
    have hq := Nat.find_spec hex
    change 1 ≤ D.left q at hq
    have hh' : (q : ℝ) ≤ h := by exact_mod_cast hh
    unfold A10.PrefixDonor.left at hq ⊢
    linarith only [hq, mul_le_mul_of_nonneg_right hh' (show 0 ≤ a by linarith)]
  · intro h hh hLev hres
    have hL : D.left h < 1 := lt_of_not_ge (Nat.find_min hex hh)
    have hclass : ∀ᶠ n : ℕ in U, (n : ZMod D.d) = h * D.r :=
      h420.mono fun n hn => ((ZMod.natCast_eq_zero_iff n D.d).mpr (hd.trans hn)).trans hres.symm
    exact le_of_not_gt fun hR => D.no_straddle hP hLev hclass ⟨hL, hR⟩

/-- A reflected class also charges the whole closed interval by shrinking it at both ends. -/
private theorem packing_closed_reflection (hP : StandingProfile U S P a)
    {d : ℕ} (hd : 0 < d) {c r₀ : ZMod d} {L : ℕ → ℕ} {H : ℕ → ℝ} {ℓ r u v : ℝ}
    (hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 ℓ))
    (hH : Tendsto (fun n => H n / n) U (𝓝 r))
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) - c = r₀)
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = r₀ → L n ≤ z → (z : ℝ) ≤ H n → z ∈ S n)
    (hu : 0 ≤ u) (huv : u < v) (hlo : 1 - r ≤ u) (hhi : v ≤ 1 - ℓ) :
    d * (P v - P u) ≤ (d - 1 : ℝ) * (v - u) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := min (ε / 2) ((v - u) / 3)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδuv : δ ≤ (v - u) / 3 := min_le_right _ _
  have hmid := profile_mul_sub_le_of_reflected_class hP hd hL hH hres hfill
    (u := u + δ) (w := v - δ) (by linarith) (by linarith) (by linarith) (by linarith)
  have hlow := profile_sub_le hP.toIsProfile (show u ≤ u + δ by linarith)
  have htop := profile_sub_le hP.toIsProfile (show v - δ ≤ v by linarith)
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  nlinarith only [hmid, hδε, mul_le_mul_of_nonneg_left hlow hd', mul_le_mul_of_nonneg_left htop hd']

/-- The fivefold donor removes one residue on its reflected overlap with the upper shell. -/
theorem profile_le_packingDonor_shell (hP : StandingProfile U S P a)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (h420 : ∀ᶠ n in U, 420 ∣ n) (hd : D.d ∣ 420)
    (hcap : WindowPairCap P a) (ha : 1 / 11 ≤ a) (ha' : a ≤ 1 / 5)
    (hτ : (1 + 7 * a) / 4 ≤ s) (hk : D.k ≤ 2) :
    let τ := (1 + 7 * a) / 4
    P s ≤ a + (s - τ) - max 0 (min s (1 - D.left 5) - max τ (1 - D.right 5)) / D.d := by
  dsimp only
  set τ := (1 + 7 * a) / 4 with hτdef
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (τ - 4 * a) (by linarith)
  have hPτ := fourReversedWindows hcap (by linarith) hzero (by linarith) (by linarith)
  set u := max τ (1 - D.right 5)
  set v := min s (1 - D.left 5)
  rcases le_or_gt v u with huv | huv
  · rw [max_eq_left (sub_nonpos.mpr huv), zero_div, sub_zero]
    linarith [profile_sub_le hP.toIsProfile hτ]
  have hτu : τ ≤ u := le_max_left _ _
  have hvs : v ≤ s := min_le_left _ _
  have hlo : 1 - D.right 5 ≤ u := le_max_right _ _
  have hhi : v ≤ 1 - D.left 5 := min_le_right _ _
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod D.d) - (-((5 : ℕ) * D.r)) = (5 : ℕ) * D.r := by
    filter_upwards [h420] with n hn
    rw [(ZMod.natCast_eq_zero_iff n D.d).mpr (hd.trans hn), zero_sub, neg_neg]
  have hgap := packing_closed_reflection hP D.d_pos (D.lower_limit 5) (D.upper_limit 5)
    hres (D.contains 5 (by omega)) (by linarith) huv hlo hhi
  have hd' : (0 : ℝ) < D.d := Nat.cast_pos.mpr D.d_pos
  have hcost : P v - P u ≤ (v - u) - (v - u) / D.d := by
    apply le_of_mul_le_mul_left _ hd'
    calc
      (D.d : ℝ) * (P v - P u) ≤ (D.d - 1 : ℝ) * (v - u) := hgap
      _ = (D.d : ℝ) * ((v - u) - (v - u) / D.d) := by field_simp [hd'.ne']
  rw [max_eq_right (sub_nonneg.mpr huv.le)]
  linarith only [hPτ, hcost, profile_sub_le hP.toIsProfile hτu, profile_sub_le hP.toIsProfile hvs]

end Erdos361.Row24
