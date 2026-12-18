module

public import Erdos361.Exact.TwoBandTerminal
public import Erdos361.UpperBound.Rows.Row20.Small
import Erdos361.Exact.TwoBandSmallCountMesh
import all Erdos361.UpperBound.Anchors.A15.PureSixProfile
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import all Erdos361.UpperBound.Rows.Row20.Tiny
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counting small windows at the two plateaus above two sevenths

The first range uses two integer reversals and the sparse prefix
at one third minus the anchor. In the second range the unpaired
window has a sixfold bound, and the mesh leaves a strict saving.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open A15 Row20 Shared T6 Certificates Certificates.A15Powers

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a B : ℝ}

private theorem two_band_anchor_mass (D : TwoBandTerminal U S P a B) :
    3 / 56 ≤ P (921 / 3080) := by
  rw [← D.hm]
  apply profile_monotone D.hP.toIsProfile
  rcases D.hB with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith only [h]

/-- The finite reversals bound the part above the sparse prefix. -/
theorem two_band_tiny (D : TwoBandTerminal U S P a B) (ha₁ : a ≤ 1 / 135)
    (hsparse : ∀ t, 1 / 30 ≤ t → t ≤ B → P t ≤ sparseScore t)
    (hgate : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ u v : ℕ,
      u ≤ ⌊anchor * n⌋₊ → v ≤ ⌊anchor * n⌋₊ →
      3 * (u + v) + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) v).card : ℝ) ≤
        (13 / 34 + η) * leastPositive (S n)) : False := by
  have hprefix := hsparse (1 / 3 - anchor) (by norm_num [anchor])
    (by rcases D.hB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num [anchor])
  have hanchor : benchmark ≤ P anchor := two_band_anchor_mass D
  have hP := D.hP
  have hS := D.hS
  suffices P anchor - P (1 / 3 - anchor) ≤
      (13 / 34) * (2 * anchor - 1 / 3 + (5 / 3 - 13 / 34) / 135) / 2 by
    linarith only [this, tiny_score_lt, hprefix, hanchor]
  let y (n : ℕ) := leastPositive (S n)
  let T (n : ℕ) := ⌊anchor * n⌋₊
  let N (n : ℕ) := n / 3
  have hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 a) := hP.scale
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 anchor) :=
    tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (by norm_num [anchor])))
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (1 / 3)) := by
    apply tendsto_div_of_abs_sub_le (K := 1) hP.le_atTop
    filter_upwards with n
    have h₁ : (N n : ℝ) * 3 + (n % 3 : ℕ) = n := by
      exact_mod_cast (show N n * 3 + n % 3 = n by simpa [N, mul_comm] using Nat.div_add_mod n 3)
    have h₂ : ((n % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show n % 3 ≤ 2 by omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (n % 3)]
  obtain ⟨-, hq⟩ := Row2.sub_cutoff_limit hP.le_atTop hN hT (by norm_num [anchor])
  have hqP := profileAlongCutoffs U S P hP.toIsProfile (fun n => N n - T n) _ hq
  have hTP := profileAlongCutoffs U S P hP.toIsProfile T _ hT
  have hsmall := hy.eventually (gt_mem_nhds (show a < 1 / 100 by linarith))
  have htwo : Tendsto (fun n : ℕ => (2 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mono_left hP.le_atTop
  apply le_of_forall_pos_le_add
  intro ε hε
  have hfinite := hgate ε hε
  have hb := (((hT.const_mul 2).sub (tendsto_const_nhds (x := (1 / 3 : ℝ)))).add
    (hy.const_mul (5 / 3 - 13 / 34))).const_mul (13 / 34 / 2)
  have hlimit := ((hqP.add hb).add (hT.const_mul (ε / 2))).add htwo
  have hcount := le_of_tendsto_of_tendsto hTP hlimit (by
    filter_upwards [hS, hfinite, hsmall, hP.le_atTop (eventually_ge_atTop 1000)] with n hSn hn hsmallN hn₀
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hyN : (y n : ℝ) < n / 100 := ((div_lt_iff₀ hn').mp hsmallN).trans_eq (by ring)
    have hnum : (1000 : ℝ) ≤ n := by exact_mod_cast hn₀
    have hTlo := (abs_le.mp (abs_floor_sub_le (show 0 ≤ anchor by norm_num [anchor]) n)).1
    have hThi := Nat.floor_le (mul_nonneg (show 0 ≤ anchor by norm_num [anchor]) (Nat.cast_nonneg n))
    change -(2 : ℝ) ≤ (T n : ℝ) - anchor * n at hTlo
    change (T n : ℝ) ≤ anchor * n at hThi
    have hspan : (n + y n - 1) / 3 ≤ 2 * T n := by
      have h : n + y n ≤ 6 * T n := by
        exact_mod_cast (show (n : ℝ) + y n ≤ 6 * T n by norm_num [anchor] at hTlo; linarith)
      omega
    have hfit : T n + 2 * y n ≤ (n + y n - 1) / 3 := by
      have h : 3 * T n + 6 * y n + 1 ≤ n := by
        exact_mod_cast (show 3 * (T n : ℝ) + 6 * y n + 1 ≤ n by norm_num [anchor] at hThi; linarith)
      omega
    have hc := finite_remainder (Row2.leastPositive_mem hSn.2) hSn.2 hε.le hspan hfit hn
    refine (div_le_div_of_nonneg_right hc hn'.le).trans_eq ?_
    dsimp [N]
    field_simp
    ring)
  norm_num [anchor] at hcount ⊢
  linarith

/-- A sixfold violation would force an order-sixteen support whose
checked width is strictly below the plateau mass. -/
private theorem two_band_sixfold (D : TwoBandTerminal U S P a B)
    (ha₀ : 1 / 135 ≤ a) (hb : a ≤ shortStart) {t : ℝ} (ht : 0 ≤ t) (hbudget : 6 * t ≤ 1 + a) :
    windowMass P a t ≤ (2 / 11 : ℝ) * a := by
  have hP := D.hP
  have hclass := D.hS
  have hl := two_band_anchor_mass D
  have ha₁ : a ≤ 11 / 49 := by unfold shortStart at hb; linarith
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
  linarith only [hl, h]

/-- Pair the descending windows in the chosen cell and charge the
residual prefix at one thirtieth. -/
theorem two_band_small_mesh (D : TwoBandTerminal U S P a B)
    (ha : 1 / 135 ≤ a) (hb : a ≤ shortStart)
    (hsparse : ∀ t, 1 / 30 ≤ t → t ≤ B → P t ≤ sparseScore t)
    (hgate : ∀ u v : ℝ, 0 ≤ u → u ≤ anchor → 0 ≤ v → v ≤ anchor → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 3 * a / 8) : False := by
  obtain ⟨k, d, price, hk, hd₀, hd₁, hbud, hprice, hq, hscore⟩ := two_band_mesh_cover ha hb
  have hres := (profile_monotone D.hP.toIsProfile hq).trans
    (hsparse (1 / 30) le_rfl (by rcases D.hB with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith only [h]))
  have h := smallMeshCell_profile_le D.hP (by linarith) hk hd₀ hd₁ hbud hprice hres hgate
    (fun _ ht _ hbudget => by linarith only [two_band_sixfold D ha hb ht hbudget])
  have hanchor : benchmark ≤ P anchor := two_band_anchor_mass D
  linarith only [h, hscore, hanchor]

end Erdos361.Reciprocal
