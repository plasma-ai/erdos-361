module

public import Erdos361.UpperBound.Rows.Row10.WindowConductor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Window
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local caps for the ordinary reverse windows -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row10

open Certificates.T1Windows

/-- A reverse pair has cap `(d+1)/(2d)` periods if each exceptional smaller odd
order is excluded at the height of its shorter zero fiber. -/
theorem window_pair_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u v : ℝ} {d : ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + a)
    (hd5 : 5 ≤ d) (hd15 : d ≤ 15)
    (hno : ∀ e : ℕ, Odd e → 5 ≤ e → e < d →
      ¬ HasConductor U S e ((copies e d : ℝ) * (u - (d + (e : ℝ)) / (2*d) * a))) :
    windowMass P a u + windowMass P a v ≤ (((d : ℝ)+1)/(2*d))*a := by
  by_contra! hbad
  let x (n : ℕ) := leastPositive (S n)
  let δ := windowMass P a u + windowMass P a v - a/2
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hpos : 0 < 2*(d : ℝ) := by positivity
  have hbad' : ((d : ℝ)+1)*a < 2*d*(windowMass P a u + windowMass P a v) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos] at hbad
    linarith
  have hδ : 0 < δ := by
    by_contra! h
    have hmul := mul_nonpos_of_nonneg_of_nonpos hpos.le h
    dsimp [δ] at hmul
    nlinarith only [hbad', hmul, ha]
  have hEq : windowMass P a u + windowMass P a v = a/2 + δ := by dsimp [δ]; ring
  have heven : ∀ᶠ n : ℕ in U, Even n :=
    hS.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans hn.1)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  obtain ⟨e,b,A,B,T,V,θ,_,he,heOdd,heBound,_,_,_,_,_,_,hT,hV,_,hab⟩ :=
    saturatedWindowPair_profile hP heven hx hu huv hbudget hEq hδ
  have he5 : 5 ≤ e := by
    obtain ⟨n, hn, _, hs, _⟩ := (hS.and hab).exists
    have h1 : e ≠ 1 := fun h => hs.targetNotDvd (h ▸ one_dvd n)
    have h3 : e ≠ 3 := fun h => hs.targetNotDvd (h ▸ (by decide : 3 ∣ 6).trans hn.1)
    obtain ⟨k,hk⟩ := heOdd
    omega
  have hed : e < d := by
    rw [le_div_iff₀ (by positivity)] at heBound
    by_contra! h
    have h' : (d : ℝ) ≤ e := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*δ by positivity)
    dsimp only [δ] at heBound hmul
    nlinarith only [heBound, hmul, hbad']
  apply hno e heOdd he5 hed
  let q := ((d : ℝ)+e)/(2*d)
  have hshort := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T u hT
  have hlong := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx V v hV
  have hmany := (hx.tendsto.const_mul ((d : ℝ)+1)).eventually_lt
    ((hshort.add hlong).const_mul (2*(d : ℝ))) hbad'
  have hround := (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  have hheight := ((hT.sub (hx.tendsto.const_mul q)).add hround).const_mul (copies e d : ℝ)
  have hzlim : Tendsto (fun n : ℕ => (copies e d : ℝ) * ((T n : ℝ)-q*x n+e) / n)
      U (𝓝 ((copies e d : ℝ)*(u-q*a))) := by
    convert hheight using 1
    · funext n
      ring
    · ring
  intro c hc
  filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hS, hx.mem, hab, hmany,
    hzlim.eventually (gt_mem_nhds hc)] with n hn hxn hxs hab hmany hceil
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨_, hs, _⟩ := hab
  have hex : ((d : ℝ)+1)*x n < 2*d*((rowResidues (S n) (x n) (T n)).card +
      (rowResidues (S n) (x n) (V n)).card : ℝ) := by
    change ((d : ℝ)+1)*((x n : ℝ)/n) <
      2*d*((rowResidues (S n) (x n) (T n)).card / (n : ℝ) +
        (rowResidues (S n) (x n) (V n)).card / (n : ℝ)) at hmany
    rwa [← add_div, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at hmany
  intro z hz hzc
  apply window_conductor_finite hs hxn.2 hxs he5 hed hd15 hex z hz
  exact ((div_lt_iff₀ hn').mp hceil).le.trans hzc

/-- A repeated slot costs at most two sevenths of the period. At the only smaller
possible order, the nested shorter support has at most one of the five labels. -/
theorem window_self_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u : ℝ} (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hu : 0 ≤ u) (hbudget : 4*u ≤ 1+a) : windowMass P a u ≤ 2*a/7 := by
  by_contra! hbad
  let x (n : ℕ) := leastPositive (S n)
  let δ := 2*windowMass P a u-a/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hEq : windowMass P a u + windowMass P a u = a/2+δ := by dsimp [δ]; ring
  have heven : ∀ᶠ n : ℕ in U, Even n :=
    hS.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 6).trans hn.1)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  obtain ⟨e,b,A,B,T,V,θ,_,he,heOdd,heBound,_,_,hab,_,hrank,_,hT,_,_,hsat⟩ :=
    saturatedWindowPair_profile hP heven hx hu le_rfl (by linarith) hEq hδ
  obtain ⟨n, hn, _, hs, _⟩ := (hS.and hsat).exists
  have h1 : e ≠ 1 := fun h => hs.targetNotDvd (h ▸ one_dvd n)
  have h3 : e ≠ 3 := fun h => hs.targetNotDvd (h ▸ (by decide : 3 ∣ 6).trans hn.1)
  have he7 : e < 7 := by
    rw [le_div_iff₀ (by positivity)] at heBound
    by_contra! h
    have he' : (7 : ℝ) ≤ e := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right he' (show 0 ≤ 2*δ by positivity)
    dsimp only [δ] at heBound hmul
    nlinarith only [heBound, hmul, hbad]
  have he5 : e = 5 := by obtain ⟨k,hk⟩ := heOdd; omega
  subst e
  have hAB := Finset.card_le_card hab
  have hA : A.card ≤ 1 := by omega
  have hm := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T u hT
  have hcap : ∀ᶠ n in U, 5*((rowResidues (S n) (x n) (T n)).card / (n : ℝ)) ≤ (x n : ℝ)/n := by
    filter_upwards [hsat, hS, hx.mem] with n hsat hS hxn
    have hh := Shared.sum_windowHoles (T := T n) hxn hS.2 (by decide : 0 < 5) hsat.2.1.orderDvd
    rw [hsat.2.1.shortProjection] at hh
    have hnon : 0 ≤ ∑ i ∈ A, (windowHoles (S n) (x n) 5 (T n) i : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have hφ : (5 : ℝ)*(x n/5 : ℕ) = x n := by
      exact_mod_cast (Nat.mul_div_cancel' hsat.2.1.orderDvd)
    have hA' : (A.card : ℝ) ≤ 1 := by exact_mod_cast hA
    have hh' := mul_le_mul_of_nonneg_right hA' (Nat.cast_nonneg (α := ℝ) (x n/5))
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith only [hh, hnon, hφ, hh']
  have := le_of_tendsto_of_tendsto (hm.const_mul 5) hx.tendsto hcap
  linarith

end Erdos361.Row10
