module

public import Erdos361.UpperBound.Anchors.A15.PureSupport
public import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Certificates.A15Powers.Cover
import Erdos361.Certificates.A15Powers.Order11
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The all-420 pure-eight profile bound -/

@[expose] public section

open Filter Topology

namespace Erdos361.A15

open Shared T6 Certificates Certificates.A15Powers

private theorem rankTwoCore {R : Finset ℕ} (hzero : 0 ∈ R) (hcard : R.card = 2) :
    ∃ x : ℕ, 0 < x ∧ [0, x, x].toFinset = R := by
  have h := Finset.card_erase_of_mem hzero
  rw [hcard] at h
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hx₀ := (Finset.mem_erase.mp (hx.symm ▸ Finset.mem_singleton_self x)).1
  refine ⟨x, Nat.pos_of_ne_zero hx₀, ?_⟩
  rw [← Finset.insert_erase hzero, hx]
  simp

private theorem rankThreeCore {R : Finset ℕ} (hzero : 0 ∈ R) (hcard : R.card = 3) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ [0, x, y].toFinset = R := by
  have h := Finset.card_erase_of_mem hzero
  rw [hcard] at h
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp h
  have hx₀ := (Finset.mem_erase.mp (hpair.symm ▸ Finset.mem_insert_self x {y})).1
  have hy : y ∈ R.erase 0 := by rw [hpair]; simp
  have hy₀ := (Finset.mem_erase.mp hy).1
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · refine ⟨x, y, Nat.pos_of_ne_zero hx₀, hlt, ?_⟩
    rw [← Finset.insert_erase hzero, hpair]
    simp
  · refine ⟨y, x, Nat.pos_of_ne_zero hy₀, hgt, ?_⟩
    rw [← Finset.insert_erase hzero, hpair]
    simp [Finset.pair_comm]

private theorem eightNineteen_check : ∀ x y : Fin 19, 0 < x.val → x.val < y.val →
    1 ∉ power 19 [0, x.val, y.val] 8 → coreOK eight x.val y.val = true := by decide +kernel

private theorem pure_eight_gate_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t c rate : ℝ} {T x : ℕ → ℕ} {g : Gate} [Fact g.order.Prime] {rank : ℕ}
    (hP : StandingProfile U S P a) (hx : IsActualPeriod U S x a)
    (hx₀ : ∀ᶠ n in U, 0 < x n)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hquot : ∀ᶠ n in U, ActualEightfoldQuotient (S n) n (x n) g.order (T n))
    (hrank : ∀ᶠ n in U, ((rowResidues (S n) (x n) (T n)).image
      (ZMod.cast : ZMod (x n) → ZMod g.order)).card = rank)
    (hviol : rate * a < windowMass P a t + windowMass P a t) (hbudget : 8 * t ≤ 1 + a)
    (hlo : (g.scaleLo.val : ℝ) ≤ a) (hlos : (g.scaleLo.val : ℝ) ≤ g.cutoff.val)
    (hhi : a ≤ (g.scaleHi.val : ℝ)) (hhi' : (g.scaleHi.val : ℝ) ≤ 1 / 7)
    (harity : g.arity = 8) (hbudgetOnly : g.fixedSample = none) (htarget : g.target = 1)
    (hpair : (g.pair.val : ℝ) = 2 - (2 * (rank : ℝ) - rate * g.order))
    (hp₁ : 1 ≤ (g.pair.val : ℝ)) (hp₂ : (g.pair.val : ℝ) ≤ 2)
    (hscore : ∀ R : Finset ℕ, R.card = rank → 0 ∈ R → R ⊆ Finset.range g.order →
      (∀ core : List ℕ, core.toFinset ⊆ R → 1 ∉ power g.order core 8) →
      ∃ core : List ℕ, core.toFinset ⊆ R ∧ ∀ w : ℕ → ℝ, WidthRows g core w →
        ((List.range g.order).map w).sum / (g.order : ℝ) ≤ c) :
    P g.cutoff.val ≤ c := by
  have hprime : g.order.Prime := Fact.out
  have hd := hprime.pos
  have hs : (0 : ℝ) ≤ g.cutoff.val := by exact_mod_cast NQ.val_nonneg g.cutoff
  obtain ⟨v, Q, R, hv, hQcard, hRcard, hR₀, hR, hlabels, hmiss, hnormal⟩ :=
    exists_normalized_eight_support hx₀ hquot hrank
  obtain ⟨core, hcore, hwscore⟩ := hscore R hRcard hR₀ hR hmiss
  have hPfixed := hnormal.mono fun _ hn => hn.2
  have hrow (h : ℕ) (hh : 2 ≤ h) (_ : h ≤ g.tailLimit) (j : ℕ)
      (hj : j ∈ power g.order core h) :
      ProfileTail U S (v : ZMod g.order) (j : ZMod g.order) (height g h).val :=
    eight_gate_profile_tails hd hv hx hP.le_atTop hT hz hPfixed
      (fun j hj => hlabels j (hcore (List.mem_toFinset.mpr hj))) hviol hbudget
      hlo hhi hhi' harity hbudgetOnly (by rw [hQcard]; exact hpair) hp₁ hp₂ h hh j hj
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs hd hv
  have hb : ∀ᶠ n : ℕ in U, (v : ZMod g.order) * (n : ZMod g.order) = g.target := by
    filter_upwards [hnormal] with n hn
    simpa only [htarget, Nat.cast_one] using hn.1
  let w (r : ℕ) := if r = 0 ∨ r ∈ E then D.mass r else 0
  have hw : WidthRows g core w :=
    pure_widthRows_of_tails D hP hv hlo hlos (by omega) (by have := hprime.two_le; omega) hb hrow
  have hsub : insert 0 E ⊆ Finset.range g.order := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_range.mpr hd
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hr)).2
  have hsum : ((List.range g.order).map w).sum = (g.order : ℝ) * P g.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ r ∈ insert 0 E, w r := (Finset.sum_subset hsub fun r _ hr =>
        ite_eq_right (fun h => hr (Finset.mem_insert.mpr h))).symm
      _ = ∑ r ∈ insert 0 E, D.mass r := Finset.sum_congr rfl fun r hr =>
        ite_eq_left (Finset.mem_insert.mp hr)
      _ = _ := D.total.symm
  have h := hwscore w hw
  rwa [hsum, mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne')] at h

private theorem score_eleven
    (R : Finset ℕ) (hcard : R.card = 2) (hzero : 0 ∈ R) (hR : R ⊆ Finset.range eightEleven.order)
    (hmiss : ∀ core : List ℕ, core.toFinset ⊆ R → 1 ∉ power eightEleven.order core 8) :
    ∃ core : List ℕ, core.toFinset ⊆ R ∧ ∀ w : ℕ → ℝ, WidthRows eightEleven core w →
      ((List.range eightEleven.order).map w).sum / (eightEleven.order : ℝ) ≤ 282871 / 5293750 := by
  obtain ⟨x, hx, hcore⟩ := rankTwoCore hzero hcard
  have hsub := hcore.le
  have hxR : x ∈ R := hcore ▸ (List.mem_toFinset.mpr (by simp))
  have hx' : x < 11 := Finset.mem_range.mp (hR hxR)
  exact ⟨[0, x, x], hsub, fun w hw =>
    eightEleven_score ⟨x, hx'⟩ hx (hmiss _ hsub) hw⟩

private theorem score_nineteen
    (R : Finset ℕ) (hcard : R.card = 3) (hzero : 0 ∈ R) (hR : R ⊆ Finset.range eight.order)
    (hmiss : ∀ core : List ℕ, core.toFinset ⊆ R → 1 ∉ power eight.order core 8) :
    ∃ core : List ℕ, core.toFinset ⊆ R ∧ ∀ w : ℕ → ℝ, WidthRows eight core w →
      ((List.range eight.order).map w).sum / (eight.order : ℝ) ≤ 45747 / 936320 := by
  obtain ⟨x, y, hx, hxy, hcore⟩ := rankThreeCore hzero hcard
  have hsub := hcore.le
  have hyR : y ∈ R := hcore ▸ (List.mem_toFinset.mpr (by simp))
  have hy : y < 19 := Finset.mem_range.mp (hR hyR)
  have hOK := eightNineteen_check ⟨x, hxy.trans hy⟩ ⟨y, hy⟩ hx hxy (hmiss _ hsub)
  exact ⟨[0, x, y], hsub, fun _ hw => eight_score hx hxy hy hOK hw⟩

/-- The order-nineteen physical score at the sharper pure-eight rate `1/7`. -/
theorem orderNineteen_pureEight_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {x T : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hx : IsActualPeriod U S x a) (hx₀ : ∀ᶠ n in U, 0 < x n)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hact : ∀ᶠ n in U, ActualEightfoldQuotient (S n) n (x n) 19 (T n))
    (hlo : 1 / 40 ≤ a) (hhi : a ≤ 1223 / 29260) (hbudget : 8 * t ≤ 1 + a)
    (hstrict : a / 7 < windowMass P a t) : P (921 / 3080) ≤ 45747 / 936320 := by
  have : Fact eight.order.Prime := ⟨by decide⟩
  have hrank : ∀ᶠ n in U, ((rowResidues (S n) (x n) (T n)).image
      (ZMod.cast : ZMod (x n) → ZMod eight.order)).card = 3 :=
    hact.mono fun _ hn => by
      obtain ⟨_, _, _, _, _, hr⟩ := hn
      exact hr.elim (fun h => by omega) And.right
  have h := pure_eight_gate_score (g := eight) (rate := 2 / 7)
    hP hx hx₀ hT hz hact hrank (by linarith only [hstrict]) hbudget
    (by simpa [eight, NQ.val_ofFrac] using hlo)
    (by norm_num [eight, NQ.val_ofFrac])
    (by simpa [eight, NQ.val_ofFrac] using hhi)
    (by norm_num [eight, NQ.val_ofFrac]) rfl rfl rfl
    (by norm_num [eight, NQ.val_ofFrac])
    (by norm_num [eight, NQ.val_ofFrac])
    (by norm_num [eight, NQ.val_ofFrac]) score_nineteen
  simpa [eight, NQ.val_ofFrac] using h

/-- The eighth-power budget forces the pure-eight cap on the all-420 geometric
scale range when the profile lies above the anchor benchmark. -/
theorem all420_pureEight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 27 / 1000 ≤ a) (hhi : a ≤ 1223 / 29260)
    (hex : 3 / 56 < P (921 / 3080)) {t : ℝ} (ht : 0 ≤ t) (hbudget : 8 * t ≤ 1 + a) :
    windowMass P a t ≤ 31 / 200 * a := by
  by_contra! hviol
  have ha : 0 < a := by linarith only [hlo]
  let x := fun n => leastPositive (S n)
  have hx₀ : ∀ᶠ n in U, 0 < x n := hclass.mono fun _ hn => hn.2
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP hx₀ ha
  obtain ⟨e, T, he, hT, hz, hquot⟩ := exists_actualEightfold_of_excess hP ha hclass ht hbudget hviol
  have hact : ∀ᶠ n in U, ActualEightfoldQuotient (S n) n (x n) e (T n) :=
    hquot.mono fun _ hn => hn.2.2
  rcases he with rfl | rfl
  · have : Fact eightEleven.order.Prime := ⟨by decide⟩
    have hrank : ∀ᶠ n in U, ((rowResidues (S n) (x n) (T n)).image
        (ZMod.cast : ZMod (x n) → ZMod eightEleven.order)).card = 2 :=
      hact.mono fun _ hn => by
        obtain ⟨_, _, _, _, _, hr⟩ := hn
        exact hr.elim And.right (fun h => by omega)
    have h := pure_eight_gate_score (g := eightEleven) (rate := 31 / 100)
      hP hx hx₀ hT hz hact hrank (by linarith only [hviol]) hbudget
      (by simpa [eightEleven, NQ.val_ofFrac] using hlo)
      (by norm_num [eightEleven, NQ.val_ofFrac])
      (by simpa [eightEleven, NQ.val_ofFrac] using hhi)
      (by norm_num [eightEleven, NQ.val_ofFrac]) rfl rfl rfl
      (by norm_num [eightEleven, NQ.val_ofFrac])
      (by norm_num [eightEleven, NQ.val_ofFrac])
      (by norm_num [eightEleven, NQ.val_ofFrac]) score_eleven
    norm_num [eightEleven, NQ.val_ofFrac] at h
    linarith only [hex, h]
  · have h := orderNineteen_pureEight_profile hP hx hx₀ hT hz hact
      (by linarith only [hlo]) hhi hbudget (by linarith only [ha, hviol])
    linarith only [hex, h]

end Erdos361.A15
