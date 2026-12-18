module

public import Erdos361.Certificates.Row15Cells.Statements
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row15.Donor
import Erdos361.UpperBound.Rows.Row15.DonorBounds
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Applying the checked cells to a standing profile -/

@[expose] public section

open Filter

namespace Erdos361.Row15

open Erdos361.Certificates.Row15Cells

/-- The pure window estimates required by the Row 15 cells. -/
def PureWindows (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ (h : ℕ), 4 ≤ h → h ≤ 20 → ∀ {t : ℝ}, 0 ≤ t → (h : ℝ) * t ≤ 1 + a →
    windowMass P a t ≤ a * rho h

/-- The single-window alternative charges its clipped shell at the site rate. -/
theorem profile_le_oneWindow {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a top M : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (htop : 0 ≤ top)
    (hcap : PureWindows P a) (hcell : OneWindow top M a) : P top ≤ M := by
  obtain ⟨h, hh₄, hh₂₀, hmin, hM⟩ := hcell
  let t := min top ((1 + a) / (h : ℝ))
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have ht0 : 0 ≤ t := le_min htop (by positivity)
  have hts : t ≤ top := min_le_left _ _
  have hbudget : (h : ℝ) * t ≤ 1 + a := by
    rw [mul_comm]
    exact (le_div_iff₀ hh).mp (min_le_right _ _)
  have hmass := hcap h hh₄ hh₂₀ ht0 hbudget
  rw [windowMass, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale (t - a)
    (by linarith only [hmin, hts]), sub_zero] at hmass
  have hsite := Shared.profile_sub_le hP.toIsProfile hts
  have htrim : top - t = max 0 (top - (1 + a) / (h : ℝ)) := by
    dsimp [t]
    rcases le_total top ((1 + a) / (h : ℝ)) with hle | hle
    · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), sub_self]
    · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]
  linarith only [hmass, hsite, htrim, hM]

/-- The window charges telescope to the cutoff of the retained donor. -/
private theorem removed_windows {P : ℝ → ℝ} {a top : ℝ} (hcap : PureWindows P a)
    (powers : List ℕ)
    (hbudget : ∀ i : Fin powers.length, 4 ≤ powers.get i ∧ powers.get i ≤ 20 ∧
      0 ≤ top - i.val * a ∧ (powers.get i : ℝ) * (top - i.val * a) ≤ 1 + a) :
    P top ≤ P (top - (powers.length : ℝ) * a) + a * totalRate powers := by
  induction powers generalizing top with
  | nil => simp [totalRate]
  | cons h powers ih =>
    have htop : 4 ≤ h ∧ h ≤ 20 ∧ 0 ≤ top ∧ (h : ℝ) * top ≤ 1 + a := by
      simpa only [List.length_cons, List.get_cons_zero, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero]
        using hbudget (0 : Fin (powers.length + 1))
    have hfirst := hcap h htop.1 htop.2.1 htop.2.2.1 htop.2.2.2
    have htests (i : Fin powers.length) : 4 ≤ powers.get i ∧ powers.get i ≤ 20 ∧
        0 ≤ top - a - i.val * a ∧ (powers.get i : ℝ) * (top - a - i.val * a) ≤ 1 + a := by
      have hcut : top - (i.succ.val : ℝ) * a = top - a - i.val * a := by
        rw [Fin.val_succ, Nat.cast_succ]
        ring
      simpa only [List.get_cons_succ', hcut] using hbudget i.succ
    have hrest := ih (top := top - a) htests
    have hcut : top - a - (powers.length : ℝ) * a = top - ((h :: powers).length : ℝ) * a := by
      rw [List.length_cons, Nat.cast_succ]
      ring
    rw [hcut] at hrest
    simp only [windowMass] at hfirst
    simp only [totalRate, List.map_cons, List.sum_cons] at hrest ⊢
    linarith only [hfirst, hrest]

/-- The retained-donor alternative eliminates a strict excess at the top cutoff. -/
theorem profile_le_donorCell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a top M : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hcap : PureWindows P a) (hcell : Donor top M a) :
    P top ≤ M := by
  by_contra! hex
  obtain ⟨powers, -, hbudget, ht, hm, K, hspan, hgates⟩ := hcell
  let t := top - (powers.length : ℝ) * a
  let m := M - a * totalRate powers
  have hrem := removed_windows hcap powers hbudget
  have hmP : m < P t := by dsimp [m, t]; linarith only [hex, hrem]
  obtain ⟨D⟩ := A10.exists_prefixDonor hP (show 0 ≤ t from ha.le.trans ht) (hm.trans hmP)
  have hK := donor_parameter_le D hm hmP.le (K := K) (by simpa only [Nat.cast_add, Nat.cast_one]
    using hspan)
  have hleft {h : ℕ} (hh : 2 * D.k ≤ h) : D.left h ≤ leftEnd a t m D.d D.k h := by
    simpa only [leftEnd, Nat.cast_sub hh, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] using donor_left_le D hmP.le h
  have hright {h : ℕ} (hh : 2 * D.k ≤ h) : rightEnd a m D.d D.k h ≤ D.right h := by
    have hk : D.k ≤ h := by omega
    simpa only [rightEnd, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      using donor_right_ge D hmP.le hh
  have hdvd (hd : D.d ∣ 60) : ∀ᶠ n in U, D.d ∣ n := h60.mono fun _ hn => hd.trans hn
  rcases hgates D.d D.k D.d_pos D.k_pos hK with
    ⟨h, j, hd, hh, hdiv, hl, hr⟩ | ⟨h, hd, hh, hdiv, hwide, hl, hw⟩ |
      ⟨h, hd, hh, hdiv, hwide, hl, hw⟩
  · exact no_shifted_straddle hP ha D hh hdiv (hdvd hd)
      ⟨lt_of_le_of_lt (add_le_add (hleft hh) le_rfl) hl,
        lt_of_lt_of_le hr (add_le_add (hright hh) le_rfl)⟩
  · have hw' : widthLower m D.d D.k h ≤ D.right h - D.left h := by
      simpa only [widthLower, Nat.cast_sub hh, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        using donor_width_of_lower D hmP.le hwide
    exact no_donor_width D hP ha hh hdiv (hdvd hd) ⟨(hleft hh).trans_lt hl, hw.trans_le hw'⟩
  · have hw' : widthSpan a t m D.d D.k h ≤ D.right h - D.left h := by
      have hreal := donor_width_of_span D hmP.le hwide.le
      simp only [widthSpan, Nat.cast_sub hwide.le, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      linarith only [hreal]
    exact no_donor_width D hP ha hh hdiv (hdvd hd) ⟨(hleft hh).trans_lt hl, hw.trans_le hw'⟩

end Erdos361.Row15
