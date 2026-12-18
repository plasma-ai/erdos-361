module

public import Erdos361.UpperBound.Anchors.A15.PureSixSupport
public import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.Certificates.A15Powers.Sound
import Erdos361.Certificates.T5bPureSix.Data
import Erdos361.UpperBound.Anchors.A15.PureSixQuotient
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The pure-six gate on the 420 class

On multiples of `420`, a window through `t` with `6 t ≤ 1 + a` carries at most `2a/11`. A
violation fixes an order-16 sixfold support, whose widths counted at the cutoff `43/140` total
at most `591/12320` (`Erdos361.Certificates.T5bPureSix`), so `P(43/140) ≤ 591/12320`. Every
cutoff of rows 21 and 26 lies in `[3/10, 43/140]`, where the excess `R(s) < P(s)` with
`3/55 ≤ R(s)` contradicts this. The proof is `A15.ordinary420_pureSix` with this gate in place
of the anchor's.
-/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)

namespace Erdos361.T5b

open Shared T6 A15 Certificates Certificates.A15Powers Certificates.T5bPureSix

private theorem sixWide_height {h : ℕ} (hh : 2 ≤ h) (hh' : h ≤ 6) :
    ((height sixWide h).val : ℝ) =
      (h : ℝ) * (1 + 1 / 55) / 6 - ((h / 2 : ℕ) : ℝ) * (20 / 11) * (1 / 55) := by
  have hq : (height sixWide h).val =
      (h : ℚ) * (1 + 1 / 55) / 6 - ((h / 2 : ℕ) : ℚ) * (20 / 11) * (1 / 55) := by
    interval_cases h <;> decide +kernel
  have hr := congrArg (Rat.cast : ℚ → ℝ) hq
  push_cast at hr
  exact hr

private theorem sixWide_profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z : ℝ} {Q : Finset (ZMod 16)}
    (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ 16 ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod 16) = Q)
    (hrank : Q.card = 3) (hviol : (2 / 11 : ℝ) * a < z) (hbudget : 6 * t ≤ 1 + a)
    (ha₀ : 1 / 55 ≤ a) (ha₁ : a ≤ 11 / 49)
    {h : ℕ} (hh : 2 ≤ h) (hh' : h ≤ 6) {v r : ZMod 16} {j : ℕ}
    (hv : IsUnit v) (hvr : v * r = (j : ZMod 16)) (hr : r ∈ sumFinset (fun _ : Fin h => Q)) :
    ProfileTail U S v (j : ZMod 16) (height sixWide h).val := by
  have hk : 1 ≤ ((h / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ h / 2 by omega)
  have hcard : (Q.card : ℝ) = 3 := by exact_mod_cast hrank
  have hfit : 1 ≤ 2 * ((h / 2 : ℕ) : ℝ) * (1 - (2 * (Q.card : ℝ) - (4 / 11 : ℝ) * 16)) := by
    rw [hcard]
    linarith only [hk]
  have hsaving : (20 / 11 : ℝ) = 2 - (2 * (Q.card : ℝ) - (4 / 11 : ℝ) * 16) := by
    norm_num [hcard]
  have hbase : 0 ≤ 2 * ((1 + a) / 6) - (20 / 11 : ℝ) * a := by linarith only [ha₁]
  have htail := pure_profile_tail (by decide : 0 < 16) hh hx hl hT hz hQ
    (rate := 4 / 11) (by rw [hcard]; norm_num) (by linarith only [hviol])
    (by linarith only [hbudget]) hbase (Or.inr ⟨hsaving, hfit⟩) hr
  refine htail.transport ?_ (fun w hw => ?_)
  · rw [sixWide_height hh hh']
    have hhr : (h : ℝ) ≤ 6 := by exact_mod_cast hh'
    have hcoeff : (h : ℝ) / 6 - ((h / 2 : ℕ) : ℝ) * (20 / 11) ≤ 0 := by
      linarith only [hk, hhr]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hcoeff (sub_nonneg.mpr ha₀)]
  · rw [one_mul]
    apply hv.mul_left_cancel
    rwa [hvr]

/-- **The pure-six gate on the 420 class.** On multiples of `420`, at scales
`1/55 ≤ a ≤ 11/49`, if `P(43/140) > 591/12320`, every window through `t ≥ 0` with
`6 t ≤ 1 + a` has mass at most `2a/11`. -/
theorem pureSixGate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 1 / 55 ≤ a) (ha₁ : a ≤ 11 / 49)
    (hex : 591 / 12320 < P (43 / 140)) {t : ℝ} (ht : 0 ≤ t) (hbudget : 6 * t ≤ 1 + a) :
    windowMass P a t ≤ (2 / 11 : ℝ) * a := by
  by_contra! hviol
  have ha : 0 < a := by linarith only [ha₀]
  let x := fun n => leastPositive (S n)
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  obtain ⟨e, T, he, hT, hz, hact⟩ := exists_actualSixfold_of_excess hP ha hclass ht hbudget hviol
  obtain ⟨v, Q, r, s, hv, hQcard, hr, hrs, hs, hcore, hlabels, hforms⟩ :=
    exists_sixteen_sixfold_support he hclass hact
  have hfixed := hforms.mono fun _ hn => hn.2
  have htails (h : ℕ) (hh : 2 ≤ h) (hh' : h ≤ 6) (j : ℕ) (hj : j ∈ power 16 [0, r, s] h) :
      ProfileTail U S (v : ZMod 16) (j : ZMod 16) (height sixWide h).val := by
    obtain ⟨p, hp, hpj⟩ := power_list_lifts hlabels h j hj
    exact sixWide_profile_tail hx hP.le_atTop hT hz hfixed hQcard hviol hbudget ha₀ ha₁ hh hh' hv
      hpj hp
  have hcut : (0 : ℝ) ≤ sixWide.cutoff.val := by exact_mod_cast NQ.val_nonneg sixWide.cutoff
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hcut (by decide : 0 < 16) hv
  have hlo : (sixWide.scaleLo.val : ℝ) ≤ a := by simpa [sixWide, NQ.val_ofFrac] using ha₀
  have htarget : ∀ᶠ n : ℕ in U, (v : ZMod 16) * (n : ZMod 16) = 8 :=
    hforms.mono fun _ hn => hn.1
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows sixWide [0, r, s] w :=
    pure_widthRows_of_tails D hP hv hlo (by norm_num [sixWide, NQ.val_ofFrac])
      (by decide) (by decide) htarget htails
  have hsub : insert 0 E ⊆ Finset.range 16 := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_range.mpr (by decide)
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hj)).2
  have hsum : ((List.range 16).map w).sum = 16 * P sixWide.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ j ∈ insert 0 E, w j := (Finset.sum_subset hsub fun j _ hj =>
        ite_eq_right (fun h => hj (Finset.mem_insert.mpr h))).symm
      _ = ∑ j ∈ insert 0 E, D.mass j := Finset.sum_congr rfl fun j hj =>
        ite_eq_left (Finset.mem_insert.mp hj)
      _ = _ := D.total.symm
  have h : ((List.range 16).map w).sum ≤ (sixWide.total.val : ℝ) :=
    certificateOK_sound sixWideRows_ok hr hrs hs hcore hw
  rw [hsum] at h
  norm_num [sixWide, NQ.val_ofFrac] at h
  linarith only [hex, h]

end Erdos361.T5b
