module

public import Erdos361.UpperBound.General.HalfWord
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.OccupiedFiberCost
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Saturated pairs in the stabilizer quotient -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

/-- A label has a representative among the first `e` integers of the signed window. -/
private theorem exists_windowLabelBase {y e T : ℕ} (he : 0 < e) (c : ZMod e) :
    ∃ w : ℤ, (w : ZMod e) = c ∧ (T : ℤ) - y < w ∧ w ≤ (T : ℤ) - y + e := by
  let θ : ℤ := (T : ℤ) - y + 1
  let r := ((c.cast : ℤ) - θ) % (e : ℤ)
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hr0 : 0 ≤ r := Int.emod_nonneg _ he'.ne'
  have hr1 : r < e := Int.emod_lt_of_pos _ he'
  refine ⟨θ + r, ?_, ?_, ?_⟩
  · dsimp only [r]
    rw [Int.cast_add, ZMod.intCast_mod, Int.cast_sub, ZMod.intCast_zmod_cast, add_comm,
      sub_add_cancel]
  · dsimp only [θ]
    omega
  · dsimp only [θ]
    omega

/-- Any label fiber in the natural last window has at most `y / e` members. -/
private theorem windowFiber_card_le_period {S : AddSubmonoid ℕ} {y e T : ℕ}
    (he : 0 < e) (hey : e ∣ y) (c : ZMod e) : (windowFiber S y e T c).card ≤ y / e := by
  obtain ⟨w, hw⟩ := exists_windowLabelBase (y := y) (T := T) he c
  simpa only [Finset.card_range] using Shared.card_windowFiber_le (S := S) he hey hw
    (G := Finset.range (y / e)) (fun g hg _ => Finset.mem_range.mpr hg)

/-- The quotient fibers partition the last window. -/
private theorem card_rowResidues_eq_sum_windowFiber {S : AddSubmonoid ℕ} {y e T : ℕ}
    (hyS : y ∈ S) (hy : 0 < y) (hey : e ∣ y) :
    (rowResidues S y T).card = ∑ c ∈ (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e),
      (windowFiber S y e T c).card := by
  classical
  let F := (lastWindow y T).filter (· ∈ S)
  let A := (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)
  have hmaps : (F : Set ℕ).MapsTo (fun z : ℕ => (z : ZMod e)) A := by
    intro z hz
    obtain ⟨hzW, hzS⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_image.mpr ⟨(z : ZMod y),
      natCast_mem_rowResidues hzS (Shared.mem_lastWindow.mp hzW).1, ZMod.cast_natCast hey z⟩
  rw [(Shared.projectedPrefixCard S y T hyS hy).1]
  refine (Finset.card_eq_sum_card_fiberwise hmaps).trans (Finset.sum_congr rfl fun c _ => ?_)
  congr 1
  ext z
  simp only [F, windowFiber, Finset.mem_filter]
  tauto

/-- The holes in the occupied fibers are the difference between their total capacity
and the row size. -/
private theorem sum_windowHoles {S : AddSubmonoid ℕ} {y e T : ℕ}
    (hyS : y ∈ S) (hy : 0 < y) (he : 0 < e) (hey : e ∣ y) :
    let A := (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)
    (∑ c ∈ A, windowHoles S y e T c) = A.card * (y / e) - (rowResidues S y T).card := by
  intro A
  simp only [windowHoles, Finset.sum_tsub_distrib _ (fun c _ => windowFiber_card_le_period he hey c),
    Finset.sum_const, Nat.nsmul_eq_mul]
  have hcount : (rowResidues S y T).card = ∑ c ∈ A, (windowFiber S y e T c).card :=
    card_rowResidues_eq_sum_windowFiber hyS hy hey
  rw [← hcount]

/-- Two occupied fibers with fewer than half a label period of holes fill their sum
label by the sum of their cutoffs minus three halves of the physical period, with a
rounding allowance of `2 * e`. -/
private theorem mem_of_windowFiberPair_fewHoles {S : AddSubmonoid ℕ} {y e U V z : ℕ}
    (hyS : y ∈ S) (he : 0 < e) (hey : e ∣ y) (a b : ZMod e)
    (hholes : 2 * (windowHoles S y e U a + windowHoles S y e V b) < y / e)
    (hlabel : (z : ZMod e) = a + b)
    (hz : (U : ℝ) + V - 3 * (y : ℝ) / 2 + 2 * (e : ℝ) ≤ z) : z ∈ S := by
  obtain ⟨p, hp⟩ := exists_windowLabelBase (y := y) (T := U) he a
  obtain ⟨q, hq⟩ := exists_windowLabelBase (y := y) (T := V) he b
  have hphi : e * (y / e) = y := by rw [Nat.mul_comm, Nat.div_mul_cancel hey]
  have hh := Nat.mul_le_mul_left e (Nat.le_of_lt hholes)
  rw [hphi, show e * (2 * (windowHoles S y e U a + windowHoles S y e V b)) =
    2 * (e * (windowHoles S y e U a + windowHoles S y e V b)) by ring] at hh
  have hholes' : 2 * ((e : ℝ) * ((windowHoles S y e U a : ℝ) + windowHoles S y e V b)) ≤ y := by
    exact_mod_cast hh
  have hp' : (p : ℝ) ≤ (U : ℝ) - y + e := by exact_mod_cast hp.2.2
  have hq' : (q : ℝ) ≤ (V : ℝ) - y + e := by exact_mod_cast hq.2.2
  have hz' : (p : ℤ) + q + e * ((windowHoles S y e U a : ℤ) + windowHoles S y e V b) ≤ z := by
    exact_mod_cast (show (p : ℝ) + q + e * ((windowHoles S y e U a : ℝ) +
      windowHoles S y e V b) ≤ z by linarith)
  refine Shared.filledTails S y e 2 ![U, V] ![a, b] ![p, q] hyS he hey (Or.inl rfl)
    (fun i => ?_) ?_ z ?_ ?_
  · fin_cases i
    · exact hp
    · exact hq
  · simpa [Fin.sum_univ_two] using hholes
  · simpa [Fin.sum_univ_two] using hlabel
  · simpa [Fin.sum_univ_two] using hz'

/-- The supports of a saturated pair in the quotient of the period. -/
structure SaturatedWindowPair (S : AddSubmonoid ℕ) (n y U V e : ℕ)
    (A B : Finset (ZMod e)) : Prop where
  orderPos : 0 < e
  orderOdd : Odd e
  orderDvd : e ∣ y
  targetNotDvd : ¬ e ∣ n
  shortProjection : (rowResidues S y U).image (ZMod.cast : ZMod y → ZMod e) = A
  longProjection : (rowResidues S y V).image (ZMod.cast : ZMod y → ZMod e) = B
  zero : 0 ∈ A
  nested : A ⊆ B
  omits : (n : ZMod e) ∉ (A + B) + (A + B)
  rank : 2 * (A.card + B.card) = e + 1
  halfRank : 2 * (A + B).card + 1 = e
  capacity : (rowResidues S y U).card + (rowResidues S y V).card ≤ (A.card + B.card) * (y / e)
  holes : 2 * ((∑ c ∈ A, windowHoles S y e U c) + ∑ c ∈ B, windowHoles S y e V c) < y / e
  tail : ∀ z : ℕ, (z : ZMod e) ∈ A + B → (U : ℝ) + V - 3 * (y : ℝ) / 2 + 2 * (e : ℝ) ≤ z →
    z ∈ S

/-- **Finite saturation.** An even omitted target and a pair of windows exceeding half a period
force an odd saturated quotient. The occupied fibers have fewer than half a label period of
holes in total and fill the indicated tails. -/
theorem halfWordSaturatedWindow {S : AddSubmonoid ℕ} {n y U V : ℕ}
    (hyS : y ∈ S) (hy : 0 < y) (hn : n ∉ S) (hnEven : Even n) (hUV : U ≤ V)
    (hbudget : 2 * (U + V) + 1 ≤ n + y)
    (hexcess : y < 2 * ((rowResidues S y U).card + (rowResidues S y V).card)) :
    ∃ e : ℕ, ∃ A B : Finset (ZMod e), SaturatedWindowPair S n y U V e A B := by
  classical
  obtain ⟨e, he, hey, hen, hzero, hsub, hmiss, hlower, hupper, -, hUcap, hVcap⟩ :=
    halfWordWindowCap hyS hy hn (by omega : 0 < (1 : ℕ)) hUV (by simpa using hbudget)
  let U' := (rowResidues S y U).image (ZMod.cast : ZMod y → ZMod e)
  let V' := (rowResidues S y V).image (ZMod.cast : ZMod y → ZMod e)
  change 0 ∈ U' at hzero
  change U' ⊆ V' at hsub
  change (rowResidues S y U).card ≤ U'.card * (y / e) at hUcap
  change (rowResidues S y V).card ≤ V'.card * (y / e) at hVcap
  simp only [Fin.sum_univ_one, one_mul] at hmiss hlower hupper
  change 1 + (U'.card + V'.card - 2) ≤ (U' + V').card at hlower
  change 2 * (U' + V').card + halfWordFixedPointCorrection e n ≤ e at hupper
  have hcard : (rowResidues S y U).card + (rowResidues S y V).card ≤
      (U'.card + V'.card) * (y / e) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hUcap hVcap
  have hphi : e * (y / e) = y := by rw [Nat.mul_comm, Nat.div_mul_cancel hey]
  have hlarge : e < 2 * (U'.card + V'.card) := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (y / e) h
    rw [hphi, Nat.mul_assoc] at h'
    exact (not_lt_of_ge ((Nat.mul_le_mul_left 2 hcard).trans h')) hexcess
  have hodd : Odd e := by
    by_contra h
    rw [halfWordFixedPointCorrection, ite_eq_right h, ite_eq_left hnEven] at hupper
    omega
  rw [halfWordFixedPointCorrection, ite_eq_left hodd] at hupper
  have hrank : 2 * (U'.card + V'.card) = e + 1 := by omega
  have hsumrank : 2 * (U' + V').card + 1 = e := by omega
  have hholes : 2 * ((∑ c ∈ U', windowHoles S y e U c) +
      ∑ c ∈ V', windowHoles S y e V c) < y / e := by
    have hU := sum_windowHoles (T := U) hyS hy he hey
    have hV := sum_windowHoles (T := V) hyS hy he hey
    change (∑ c ∈ U', windowHoles S y e U c) = U'.card * (y / e) -
      (rowResidues S y U).card at hU
    change (∑ c ∈ V', windowHoles S y e V c) = V'.card * (y / e) -
      (rowResidues S y V).card at hV
    have hcap : 2 * (U'.card * (y / e) + V'.card * (y / e)) = y + y / e := by
      rw [← Nat.add_mul, ← Nat.mul_assoc, hrank, Nat.add_mul, hphi, one_mul]
    rw [hU, hV]
    omega
  refine ⟨e, U', V', he, hodd, hey, hen, rfl, rfl, hzero, hsub, hmiss, hrank, hsumrank, hcard,
    hholes, ?_⟩
  intro z hz hzheight
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.mem_add.mp hz
  have hc' : windowHoles S y e U c ≤ ∑ c ∈ U', windowHoles S y e U c :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc
  have hd' : windowHoles S y e V d ≤ ∑ d ∈ V', windowHoles S y e V d :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd
  exact mem_of_windowFiberPair_fewHoles hyS he hey c d (by omega) hcd.symm hzheight

/-- Normalize the exact capacity of a saturated pair. -/
private theorem SaturatedWindowPair.mass_bound {S : AddSubmonoid ℕ} {n y U V e : ℕ}
    {A B : Finset (ZMod e)} (h : SaturatedWindowPair S n y U V e A B) :
    2 * (e : ℝ) * (((rowResidues S y U).card : ℝ) / n + ((rowResidues S y V).card : ℝ) / n) ≤
      ((e : ℝ) + 1) * ((y : ℝ) / n) := by
  have hcard' : 2 * (((rowResidues S y U).card + (rowResidues S y V).card) * e) ≤ (e + 1) * y := by
    calc
      _ ≤ 2 * (((A.card + B.card) * (y / e)) * e) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right e h.capacity)
      _ = (e + 1) * y := by
        rw [Nat.mul_assoc (A.card + B.card), Nat.div_mul_cancel h.orderDvd, ← Nat.mul_assoc, h.rank]
  have hcard : 2 * ((((rowResidues S y U).card : ℝ) + (rowResidues S y V).card) * e) ≤
      ((e : ℝ) + 1) * y := by exact_mod_cast hcard'
  calc
    _ = 2 * ((((rowResidues S y U).card : ℝ) + (rowResidues S y V).card) * e) / n := by
      rw [← add_div, ← mul_div_assoc]
      ring
    _ ≤ (((e : ℝ) + 1) * y) / n := div_le_div_of_nonneg_right hcard (Nat.cast_nonneg n)
    _ = _ := by rw [mul_div_assoc]

/-- An excess over half a period stabilizes the quotient order, target label and pair of
supports. The half-word support fills its labels at the stated physical height, up to a common
sublinear error. -/
theorem saturatedWindowPair_profile {l : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y u v δ : ℝ} {y : ℕ → ℕ} (hP : StandingProfile l S P a)
    (hEven : ∀ᶠ n : ℕ in l, Even n) (hy : IsActualPeriod l S y Y) (hu : 0 ≤ u) (huv : u ≤ v)
    (hbudget : 2 * (u + v) ≤ 1 + Y)
    (hexcess : windowMass P Y u + windowMass P Y v = Y / 2 + δ) (hδ : 0 < δ) :
    ∃ (e : ℕ) (b : ZMod e) (A B : Finset (ZMod e)) (U V : ℕ → ℕ) (θ : ℕ → ℝ),
      a < u ∧ 0 < e ∧ Odd e ∧ (e : ℝ) ≤ Y / (2 * δ) ∧ b ≠ 0 ∧ 0 ∈ A ∧ A ⊆ B ∧
      b ∉ (A + B) + (A + B) ∧ 2 * (A.card + B.card) = e + 1 ∧ 2 * (A + B).card + 1 = e ∧
      Tendsto (fun n => (U n : ℝ) / n) l (𝓝 u) ∧ Tendsto (fun n => (V n : ℝ) / n) l (𝓝 v) ∧
      Tendsto (fun n => θ n / n) l (𝓝 0) ∧
      ∀ᶠ n : ℕ in l, (n : ZMod e) = b ∧ SaturatedWindowPair (S n) n (y n) (U n) (V n) e A B ∧
        ∀ z : ℕ, (z : ZMod e) ∈ A + B → (u + v - 3 * Y / 2) * n + θ n ≤ z → z ∈ S n := by
  classical
  have hua : a < u := by
    by_contra! hau
    have hw : windowMass P Y u = 0 := by
      unfold windowMass
      rw [Shared.profileZeroBelowScale l S P a hP.toIsProfile hP.scale u hau,
        Shared.profileZeroBelowScale l S P a hP.toIsProfile hP.scale (u - Y) (by linarith [hy.pos]),
        sub_self]
    have htwo := Shared.twoSlots l S P a y Y hP hy v v (hu.trans huv) (hu.trans huv) (by linarith)
    rw [hw, zero_add] at hexcess
    linarith
  let t : Fin 4 → ℝ := ![u, v, u, v]
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, hscale, htrim, hmono, hmass⟩ := Shared.inwardTrim l S P y Y (fun n => n) 1 4 t
    hP.toIsProfile hy hone (add_pos zero_lt_one hy.pos)
    (fun i => by fin_cases i <;> first | exact hu | exact hu.trans huv)
    (by rw [Fin.sum_univ_four]; change u + v + u + v ≤ _; linarith)
  let U := T 0
  let V := T 1
  have hU : Tendsto (fun n => (U n : ℝ) / n) l (𝓝 u) := hscale 0
  have hV : Tendsto (fun n => (V n : ℝ) / n) l (𝓝 v) := hscale 1
  have hUV : ∀ n, U n ≤ V n := hmono 0 1 huv
  have htrim' : ∀ᶠ n in l, 2 * (U n + V n) + 1 ≤ n + y n := by
    filter_upwards [htrim] with n htn
    rw [Fin.sum_univ_four] at htn
    have h02 := le_antisymm (hmono 0 2 le_rfl n) (hmono 2 0 le_rfl n)
    have h13 := le_antisymm (hmono 1 3 le_rfl n) (hmono 3 1 le_rfl n)
    change 2 * (T 0 n + T 1 n) + 1 ≤ _
    omega
  let M := fun n => ((rowResidues (S n) (y n) (U n)).card : ℝ) / n +
    ((rowResidues (S n) (y n) (V n)).card : ℝ) / n
  have hM : Tendsto M l (𝓝 (Y / 2 + δ)) := by
    rw [← hexcess]
    exact (hmass 0).add (hmass 1)
  have hstrict : ∀ᶠ n in l, (y n : ℝ) / n / 2 + δ / 2 < M n :=
    ((hy.tendsto.div_const 2).add tendsto_const_nhds).eventually_lt hM (by linarith)
  obtain ⟨J, hJ⟩ := exists_nat_gt ((Y + 1) / δ)
  let Q := fun e n => ∃ A B : Finset (ZMod e), SaturatedWindowPair (S n) n (y n) (U n) (V n) e A B
  have hQ : ∀ᶠ n in l, ∃ e ∈ Set.Iic J, Q e n := by
    filter_upwards [hstrict, htrim', hP.omits, hEven, hy.mem,
      hy.tendsto.eventually (lt_mem_nhds hy.pos),
      hy.tendsto.eventually (gt_mem_nhds (show Y < Y + 1 by linarith)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hsn htn hno hne hyn hynpos hynmax hn
    have hy0 : 0 < y n := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_div] at hynpos
      exact lt_irrefl _ hynpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : y n < 2 * ((rowResidues (S n) (y n) (U n)).card +
        (rowResidues (S n) (y n) (V n)).card) := by
      have hs : (y n : ℝ) / n < 2 * M n := by linarith
      dsimp only [M] at hs
      rw [← add_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at hs
      exact_mod_cast hs
    obtain ⟨e, A, B, hsat⟩ := halfWordSaturatedWindow hyn hy0 hno hne (hUV n) htn hx
    have he' : (0 : ℝ) < e := by exact_mod_cast hsat.orderPos
    have hmul := mul_lt_mul_of_pos_left hsn (show 0 < 2 * (e : ℝ) by positivity)
    have hbound : 2 * (e : ℝ) * M n ≤ ((e : ℝ) + 1) * ((y n : ℝ) / n) := hsat.mass_bound
    have hsmall : δ * (e : ℝ) < (y n : ℝ) / n := by nlinarith only [hmul, hbound]
    have hej : (e : ℝ) < J :=
      ((lt_div_iff₀ hδ).mpr (by rw [mul_comm]; exact hsmall.trans hynmax)).trans hJ
    exact ⟨e, (Nat.cast_lt.mp hej).le, A, B, hsat⟩
  obtain ⟨e, _, hevent⟩ := (Ultrafilter.eventually_exists_mem_iff (f := l) (Set.finite_Iic J)).mp hQ
  obtain ⟨n₀, A₀, B₀, h₀⟩ := hevent.exists
  let _ : NeZero e := ⟨h₀.orderPos.ne'⟩
  obtain ⟨A, hA⟩ := (Ultrafilter.eventually_exists_iff (f := l)).mp hevent
  obtain ⟨B, hAB⟩ := (Ultrafilter.eventually_exists_iff (f := l)).mp hA
  obtain ⟨b, hb⟩ := eventually_targetLabel l e
  obtain ⟨n₁, hbn, hsat⟩ := (hb.and hAB).exists
  have hb0 : b ≠ 0 := by
    intro h
    exact hsat.targetNotDvd ((ZMod.natCast_eq_zero_iff n₁ e).mp (hbn.trans h))
  have hlimit := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hM)
    (tendsto_const_nhds.mul hy.tendsto)
    (hAB.mono fun n h => (h.mass_bound : 2 * (e : ℝ) * M n ≤ ((e : ℝ) + 1) * ((y n : ℝ) / n)))
  have heBound : (e : ℝ) ≤ Y / (2 * δ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
    nlinarith only [hlimit]
  let C := u + v - 3 * Y / 2
  let θ := fun n => (U n : ℝ) + V n - 3 * (y n : ℝ) / 2 + 2 * (e : ℝ) - C * n
  have hconstant := (tendsto_const_div_atTop_nhds_zero_nat (2 * (e : ℝ))).mono_left hP.le_atTop
  have hθ : Tendsto (fun n => θ n / n) l (𝓝 0) := by
    have h' := ((((hU.add hV).sub (tendsto_const_nhds (x := (3 : ℝ) / 2) |>.mul hy.tendsto)).add
      hconstant).sub (tendsto_const_nhds (x := C) |>.mul hone))
    convert h' using 1
    · funext n
      dsimp [θ]
      ring
    · dsimp [C]
      ring_nf
  refine ⟨e, b, A, B, U, V, θ, hua, hsat.orderPos, hsat.orderOdd, heBound, hb0, hsat.zero,
    hsat.nested, hbn ▸ hsat.omits, hsat.rank, hsat.halfRank, hU, hV, hθ, ?_⟩
  filter_upwards [hb, hAB] with n hbn hsat
  refine ⟨hbn, hsat, fun z hz h => hsat.tail z hz ?_⟩
  change C * n + θ n ≤ z at h
  dsimp only [θ] at h
  linarith

/-- **Saturation and tails.** The stabilized pair fills its half-word labels by the uniform
height `1 / 2 - Y`, with a common sublinear error. -/
theorem pairSaturation : Shared.PairSaturation := by
  intro l S P a y Y u v δ hP hEven hy hu hv hbudget hexcess hδ
  let lo := min u v
  let hi := max u v
  have hsum : lo + hi = u + v := by
    rcases le_total u v with h | h
    · simp [lo, hi, min_eq_left h, max_eq_right h]
    · simp [lo, hi, min_eq_right h, max_eq_left h, add_comm]
  have hmass : windowMass P Y lo + windowMass P Y hi = Y / 2 + δ := by
    rcases le_total u v with h | h
    · simpa only [lo, hi, min_eq_left h, max_eq_right h] using hexcess
    · simpa only [lo, hi, min_eq_right h, max_eq_left h, add_comm] using hexcess
  have hbudget' : 2 * (lo + hi) ≤ 1 + Y := by rwa [hsum]
  obtain ⟨e, b, A, B, _, _, θ, _, _, hodd, he, hb, hzero, hsub, hmiss, _, hcard, _, _, hθ,
    htail⟩ := saturatedWindowPair_profile hP (hEven.mono fun _ h => even_iff_two_dvd.mpr h)
      hy (le_min hu hv) ((min_le_left _ _).trans (le_max_left _ _)) hbudget' hmass hδ
  refine ⟨e, b, A + B, θ, hodd, he, hb, ?_, hcard, hmiss, hθ, htail.mono (fun _ h => h.1), ?_⟩
  · simpa using Finset.add_mem_add hzero (hsub hzero)
  · filter_upwards [htail] with n hn
    intro z hz hZ
    have hle : (lo + hi - 3 * Y / 2) * n ≤ (1 / 2 - Y) * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    exact hn.2.2 z hz ((add_le_add hle le_rfl).trans hZ)

/-- A label with a tail starting below `1 - s` rules out the complementary target label through
cutoff `s`. -/
theorem labelMass_zero_of_complementTail {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {e : ℕ} {b c : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile l S P a) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hC : C < 1 - s)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod e) = b) (hprofile : LabelProfile l S s e μ lam)
    (htail : LabelTail l S e c C) : μ (b - c) = 0 := by
  let ε := (1 - s - C) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hCe : C + ε ≤ 1 - s := by dsimp [ε]; linarith
  have hevent : ∀ᶠ n : ℕ in l, labelMembers (S n) ⌊s * n⌋₊ e (b - c) = ∅ := by
    filter_upwards [hP.omits, hb, htail ε hε] with n hn hbn htn
    refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨_, hzcut, hzS, hzlabel⟩ := mem_labelMembers.mp hz
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hzle : (z : ℝ) ≤ s * n :=
      (Nat.cast_le.mpr hzcut).trans (Nat.floor_le (mul_nonneg hs hn0))
    have hzn : z ≤ n := by
      exact_mod_cast (show (z : ℝ) ≤ n from hzle.trans
        (by simpa using mul_le_mul_of_nonneg_right hs₁ hn0))
    have hlabel : ((n - z : ℕ) : ZMod e) = c := by
      rw [Nat.cast_sub hzn, hbn, hzlabel, sub_sub_cancel]
    have hbound : (C + ε) * n ≤ (n - z : ℕ) := by
      rw [Nat.cast_sub hzn]
      have hmul := mul_le_mul_of_nonneg_right hCe hn0
      linarith
    have hmiss := (Shared.reflection (S n) n hn).1 [z] (by simpa using hzS) (by simpa using hzn)
    exact hmiss (by simpa using htn _ hlabel hbound)
  have hzero : Tendsto (fun n => (e * (labelMembers (S n) ⌊s * n⌋₊ e (b - c)).card : ℝ) / n)
      l (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hevent] with n hn
    simp [hn]
  exact tendsto_nhds_unique (hprofile.mass (b - c)) hzero

/-- A finite tail with a convergent normalized threshold gives a label tail at the limit. -/
private theorem labelTail_of_normalizedThreshold {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {e : ℕ} {c : ZMod e} {H : ℕ → ℝ} {C : ℝ} (hl : l ≤ atTop)
    (hH : Tendsto (fun n : ℕ => H n / n) l (𝓝 C))
    (htail : ∀ᶠ n in l, ∀ z : ℕ, (z : ZMod e) = c → H n < z → z ∈ S n) :
    LabelTail l S e c C := by
  intro ε hε
  filter_upwards [hH.eventually (gt_mem_nhds (lt_add_of_pos_right C hε)), htail,
    hl (eventually_gt_atTop 0)] with n hcut htn hn
  intro z hz hzheight
  exact htn z hz (((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hcut).trans_le hzheight)

/-- **One type.** A half-full fiber at cutoff `t` gives a tail of the doubled label at height
`2 * t - Y`. -/
theorem labelTail_of_halfFullWindow {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {y T : ℕ → ℕ}
    {Y t : ℝ} {e : ℕ} {c : ZMod e} (hl : l ≤ atTop) (he : 0 < e)
    (hy : IsActualPeriod l S y Y) (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hhalf : ∀ᶠ n in l, e ∣ y n ∧ y n / e < 2 * (windowFiber (S n) (y n) e (T n) c).card) :
    LabelTail l S e (c + c) (2 * t - Y) := by
  let H := fun n => (T n : ℝ) + T n - y n
  have hH : Tendsto (fun n : ℕ => H n / n) l (𝓝 (2 * t - Y)) := by
    simpa only [H, sub_div, add_div, two_mul] using (hT.add hT).sub hy.tendsto
  refine labelTail_of_normalizedThreshold hl hH ?_
  filter_upwards [hhalf, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn hyn hynpos
  have hy0 : 0 < y n := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero, zero_div] at hynpos
    exact lt_irrefl _ hynpos
  intro z hz hzcut
  have hwidth : T n + T n < z + y n := by
    exact_mod_cast (show (T n : ℝ) + T n < z + y n by dsimp [H] at hzcut; linarith)
  exact mem_of_halfFull_windowFiber hyn hy0 he hn.1 hn.2 hz hwidth

/-- A fiber of label `c` below cutoff `T` has at most one point per label step. -/
private theorem windowFiber_card_mul_le_cutoff {S : AddSubmonoid ℕ} {y e T : ℕ}
    {c : ZMod e} (he : 0 < e) : e * (windowFiber S y e T c).card ≤ T + e := by
  classical
  simpa only [Nat.sub_zero] using card_mul_le_of_same_label he (windowFiber S y e T c)
    (lo := 0) (hi := T) c (fun z hz => by
      obtain ⟨hzW, hzlabel, -⟩ := Finset.mem_filter.mp hz
      exact ⟨Nat.zero_le z, (Shared.mem_lastWindow.mp hzW).1, hzlabel⟩)

/-- Two fibers with fewer than half a label period of holes have a nonnegative
finite tail threshold after the lattice rounding allowance. -/
private theorem windowFiberPair_threshold_nonneg {S : AddSubmonoid ℕ} {y e U V : ℕ}
    {a b : ZMod e} (he : 0 < e) (hey : e ∣ y)
    (hh : 2 * (windowHoles S y e U a + windowHoles S y e V b) < y / e) :
    0 ≤ (U : ℝ) + V - 3 * (y : ℝ) / 2 + 2 * (e : ℝ) := by
  let A := (windowFiber S y e U a).card
  let B := (windowFiber S y e V b).card
  change 2 * (y / e - A + (y / e - B)) < y / e at hh
  have hcount : 3 * (y / e) < 2 * (A + B) := by omega
  have hφ : e * (y / e) = y := by rw [Nat.mul_comm, Nat.div_mul_cancel hey]
  have hcard : 3 * y < 2 * (e * A + e * B) := calc
    _ = 3 * (e * (y / e)) := congrArg (3 * ·) hφ.symm
    _ = e * (3 * (y / e)) := by ring
    _ < e * (2 * (A + B)) := Nat.mul_lt_mul_of_pos_left hcount he
    _ = _ := by ring
  have hcard' : 3 * (y : ℝ) < 2 * ((e : ℝ) * A + (e : ℝ) * B) := by exact_mod_cast hcard
  have hA : (e : ℝ) * A ≤ U + e :=
    by exact_mod_cast windowFiber_card_mul_le_cutoff (S := S) (y := y) (T := U) (c := a) he
  have hB : (e : ℝ) * B ≤ V + e :=
    by exact_mod_cast windowFiber_card_mul_le_cutoff (S := S) (y := y) (T := V) (c := b) he
  linarith

/-- **Two distinct types.** Two fibers whose combined holes are fewer than half a label period
give the sharper tail for the sum label. -/
theorem windowFiberPair_tail_of_fewHoles {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {y U V : ℕ → ℕ} {Y u v : ℝ} {e : ℕ} {a b : ZMod e} (hl : l ≤ atTop) (he : 0 < e)
    (hy : IsActualPeriod l S y Y)
    (hU : Tendsto (fun n => (U n : ℝ) / n) l (𝓝 u)) (hV : Tendsto (fun n => (V n : ℝ) / n) l (𝓝 v))
    (hholes : ∀ᶠ n in l, e ∣ y n ∧
      2 * (windowHoles (S n) (y n) e (U n) a + windowHoles (S n) (y n) e (V n) b) < y n / e) :
    0 ≤ u + v - 3 * Y / 2 ∧ LabelTail l S e (a + b) (u + v - 3 * Y / 2) := by
  let H := fun n => (U n : ℝ) + V n - 3 * (y n : ℝ) / 2 + 2 * (e : ℝ)
  have herr : Tendsto (fun n : ℕ => (2 * (e : ℝ)) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (e : ℝ))).mono_left hl
  have hH : Tendsto (fun n : ℕ => H n / n) l (𝓝 (u + v - 3 * Y / 2)) := by
    have hlim := ((hU.add hV).sub ((tendsto_const_nhds (x := (3 : ℝ) / 2)).mul hy.tendsto)).add herr
    convert hlim using 1
    · funext n
      dsimp [H]
      ring
    · ring_nf
  constructor
  · apply ge_of_tendsto hH
    filter_upwards [hholes] with n hn
    exact div_nonneg (windowFiberPair_threshold_nonneg he hn.1 hn.2) (Nat.cast_nonneg n)
  · refine labelTail_of_normalizedThreshold hl hH ?_
    filter_upwards [hholes, hy.mem] with n hn hyn
    intro z hz hzcut
    exact mem_of_windowFiberPair_fewHoles hyn he hn.1 a b hn.2 hz hzcut.le

/-- A label cost along targets tending to infinity is nonnegative. -/
private theorem labelCost_nonneg {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {e : ℕ} {c : ZMod e} {κ : ℝ} (hl : l ≤ atTop) (h : LabelCost l S e c κ) : 0 ≤ κ := by
  by_contra! hκ
  obtain ⟨m, -, hm⟩ := h
  have hfalse : ∀ᶠ n in l, False := by
    filter_upwards [hm (-κ / 2) (by linarith), hl (eventually_gt_atTop 0)] with n hn hn0
    have hneg : (κ + -κ / 2) * n < 0 := mul_neg_of_neg_of_pos (by linarith) (Nat.cast_pos.mpr hn0)
    exact (not_lt_of_ge (Nat.cast_nonneg (m n))) (hn.trans_lt hneg)
  obtain ⟨_, hcontra⟩ := hfalse.exists
  exact hcontra

/-- A doubled half-full fiber can be extended by any word with certified label costs. -/
theorem labelTail_of_halfFullWindow_add_word {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {y T : ℕ → ℕ} {Y t : ℝ} {e h : ℕ} {c : ZMod e} {r : Fin h → ZMod e} {κ : Fin h → ℝ}
    (hl : l ≤ atTop) (he : 0 < e) (hy : IsActualPeriod l S y Y)
    (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hhalf : ∀ᶠ n in l, e ∣ y n ∧ y n / e < 2 * (windowFiber (S n) (y n) e (T n) c).card)
    (hcost : ∀ i, LabelCost l S e (r i) (κ i)) :
    LabelTail l S e (c + c + ∑ i, r i) (2 * t - Y + ∑ i, κ i) := by
  have hpos := labelCost_nonneg hl (labelCost_of_halfFullWindow hl he hy.tendsto hT hhalf)
  exact labelTail_add_labelCost (by linarith) (labelTail_of_halfFullWindow hl he hy hT hhalf)
    (labelCost_sum hcost)

/-- Two distinct fibers with the aggregate hole bound can start a word tail, with the
other entries contributing only their individual label costs. -/
theorem labelTail_of_windowFiberPair_add_word {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {y U V : ℕ → ℕ} {Y u v : ℝ} {e h : ℕ} {a b : ZMod e} {r : Fin h → ZMod e} {κ : Fin h → ℝ}
    (hl : l ≤ atTop) (he : 0 < e) (hy : IsActualPeriod l S y Y)
    (hU : Tendsto (fun n => (U n : ℝ) / n) l (𝓝 u)) (hV : Tendsto (fun n => (V n : ℝ) / n) l (𝓝 v))
    (hholes : ∀ᶠ n in l, e ∣ y n ∧
      2 * (windowHoles (S n) (y n) e (U n) a + windowHoles (S n) (y n) e (V n) b) < y n / e)
    (hcost : ∀ i, LabelCost l S e (r i) (κ i)) :
    LabelTail l S e (a + b + ∑ i, r i) (u + v - 3 * Y / 2 + ∑ i, κ i) := by
  obtain ⟨hpos, htail⟩ := windowFiberPair_tail_of_fewHoles hl he hy hU hV hholes
  exact labelTail_add_labelCost hpos htail (labelCost_sum hcost)

end Erdos361
