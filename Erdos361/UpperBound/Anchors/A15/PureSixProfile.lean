module

public import Erdos361.UpperBound.Anchors.A15.PureSixSupport
public import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The ordinary all-420 pure-six cap at the geometric anchor -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)

namespace Erdos361.A15

open Shared T6 Certificates Certificates.A15Powers

private theorem sixAnchor_height {h : ℕ} (hh : 2 ≤ h) (hh' : h ≤ 6) :
    ((height sixAnchor h).val : ℝ) =
      (h : ℝ) * (1 + 1 / 135) / 6 - ((h / 2 : ℕ) : ℝ) * (20 / 11) * (1 / 135) := by
  have hq : (height sixAnchor h).val =
      (h : ℚ) * (1 + 1 / 135) / 6 - ((h / 2 : ℕ) : ℚ) * (20 / 11) * (1 / 135) := by
    interval_cases h <;> decide +kernel
  have hr := congrArg (Rat.cast : ℚ → ℝ) hq
  push_cast at hr
  exact hr

private theorem sixfold_profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z : ℝ} {Q : Finset (ZMod 16)}
    (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ 16 ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod 16) = Q)
    (hrank : Q.card = 3) (hviol : (2 / 11 : ℝ) * a < z) (hbudget : 6 * t ≤ 1 + a)
    (ha₀ : 1 / 135 ≤ a) (ha₁ : a ≤ 11 / 49)
    {h : ℕ} (hh : 2 ≤ h) (hh' : h ≤ 6) {v r : ZMod 16} {j : ℕ}
    (hv : IsUnit v) (hvr : v * r = (j : ZMod 16)) (hr : r ∈ sumFinset (fun _ : Fin h => Q)) :
    ProfileTail U S v (j : ZMod 16) (height sixAnchor h).val := by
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
  · rw [sixAnchor_height hh hh']
    have hhr : (h : ℝ) ≤ 6 := by exact_mod_cast hh'
    have hcoeff : (h : ℝ) / 6 - ((h / 2 : ℕ) : ℝ) * (20 / 11) ≤ 0 := by
      linarith only [hk, hhr]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hcoeff (sub_nonneg.mpr ha₀)]
  · rw [one_mul]
    apply hv.mul_left_cancel
    rwa [hvr]

/-- On multiples of `420`, the ordinary pure-six cap holds at the geometric
anchor down to scale `1/135`. The upper scale `11/49` ensures the enlarged
shortened pair height is nonnegative. -/
theorem ordinary420_pureSix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 1 / 135 ≤ a) (ha₁ : a ≤ 11 / 49)
    (hex : 3 / 56 < P (921 / 3080)) {t : ℝ} (ht : 0 ≤ t) (hbudget : 6 * t ≤ 1 + a) :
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
      ProfileTail U S (v : ZMod 16) (j : ZMod 16) (height sixAnchor h).val := by
    obtain ⟨p, hp, hpj⟩ := power_list_lifts hlabels h j hj
    exact sixfold_profile_tail hx hP.le_atTop hT hz hfixed hQcard hviol hbudget ha₀ ha₁ hh hh' hv hpj hp
  have hcut : (0 : ℝ) ≤ sixAnchor.cutoff.val := by exact_mod_cast NQ.val_nonneg sixAnchor.cutoff
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hcut (by decide : 0 < 16) hv
  have hlo : (sixAnchor.scaleLo.val : ℝ) ≤ a := by simpa [sixAnchor, NQ.val_ofFrac] using ha₀
  have htarget : ∀ᶠ n : ℕ in U, (v : ZMod 16) * (n : ZMod 16) = 8 :=
    hforms.mono fun _ hn => hn.1
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows sixAnchor [0, r, s] w :=
    pure_widthRows_of_tails D hP hv hlo (by norm_num [sixAnchor, NQ.val_ofFrac])
      (by decide) (by decide) htarget htails
  have hsub : insert 0 E ⊆ Finset.range 16 := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_range.mpr (by decide)
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hj)).2
  have hsum : ((List.range 16).map w).sum = 16 * P sixAnchor.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ j ∈ insert 0 E, w j := (Finset.sum_subset hsub fun j _ hj =>
        ite_eq_right (fun h => hj (Finset.mem_insert.mpr h))).symm
      _ = ∑ j ∈ insert 0 E, D.mass j := Finset.sum_congr rfl fun j hj =>
        ite_eq_left (Finset.mem_insert.mp hj)
      _ = _ := D.total.symm
  have h := sixAnchor_score hr hrs hs hcore hw
  rw [hsum] at h
  norm_num [sixAnchor, NQ.val_ofFrac] at h
  linarith only [hex, h]

end Erdos361.A15
