module

public import Erdos361.UpperBound.Outer.LowBands.Band5PhaseMass
public import Erdos361.UpperBound.Outer.LowBands.Band5PrimeCertificate
public import Erdos361.Certificates.LowBandsDense.Band5Onset.Checker
public import Erdos361.Certificates.LowBandsDense.Band5ShiftedScan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Coarse residue classes after normalization at the Band 5 join -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates.Band5Onset
open Certificates.LowBandsDense.Band5ShiftedScan

/-- The preliminary coarse cap takes the smaller of the individual sum and the strip bound in
every projected label. -/
theorem band5_coarseUpper_sound {d e : ℕ} {A : List ℕ} {m : ℕ → ℝ} {upper : ℕ → ℕ}
    (he : 0 < e) (hA : A.Nodup) (hu : ∀ i ∈ A, m i ≤ upper i)
    (hcoarse : ∀ q < e, ((fiber A e q).map m).sum ≤
      (if A.any (fun i => i % e == (2 * q) % e) then (d / e) * (units / 2)
        else (d / e) * (13 * units / 32) : ℕ)) :
    (A.map m).sum ≤ (coarseUpper d e A upper : ℝ) := by
  classical
  let budget (q : ℕ) := if A.any (fun i => i % e == (2 * q) % e) then
    (d / e) * (units / 2) else (d / e) * (13 * units / 32)
  let cap (q : ℕ) := min ((fiber A e q).map upper).sum (budget q)
  have hfold (L : List ℕ) (v : ℕ) : L.foldl (fun v q => v + cap q) v = v + (L.map cap).sum := by
    induction L generalizing v with
    | nil => simp
    | cons i L ih => simp [List.foldl_cons, ih, Nat.add_assoc]
  have hcap : coarseUpper d e A upper = ((List.range e).map cap).sum := by
    change (List.range e).foldl (fun v q => v + cap q) 0 = _
    rw [hfold, zero_add]
  have hfiber (q : ℕ) : (fiber A e q).toFinset = A.toFinset.filter (fun i => i % e = q) := by
    ext i
    simp [fiber, and_comm]
  rw [hcap, Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, ← List.sum_toFinset _ hA]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (List.range e).toFinset)
    (g := fun i : ℕ => i % e) (fun i _ => List.mem_toFinset.mpr (List.mem_range.mpr (Nat.mod_lt i he))) m]
  apply Finset.sum_le_sum
  intro q hq
  have hnd : (fiber A e q).Nodup := hA.filter _
  rw [← hfiber, List.sum_toFinset m hnd]
  change ((fiber A e q).map m).sum ≤ (cap q : ℝ)
  rw [show cap q = min ((fiber A e q).map upper).sum (budget q) from rfl, Nat.cast_min]
  refine le_min ?_ (hcoarse q (List.mem_range.mp (List.mem_toFinset.mp hq)))
  have hfin : (∑ i ∈ (fiber A e q).toFinset, m i) ≤
      ∑ i ∈ (fiber A e q).toFinset, (upper i : ℝ) :=
    Finset.sum_le_sum fun i hi => hu i (List.mem_of_mem_filter (List.mem_toFinset.mp hi))
  rw [List.sum_toFinset m hnd, List.sum_toFinset _ hnd] at hfin
  rw [Nat.cast_list_sum, List.map_map]
  exact hfin

/-- A missing divisor of the normalized target also misses the original target. -/
theorem band5_not_dvd_of_normalized_target {d e n b : ℕ} [NeZero d]
    (hed : e ∣ d) (σ : ZMod d ≃+ ZMod d) (hb : σ (n : ZMod d) = b) (hmod : b % e ≠ 0) :
    ¬ e ∣ n := by
  intro hen
  have hproj : (ZMod.cast (n : ZMod d) : ZMod e) = ZMod.cast (0 : ZMod d) := by
    rw [ZMod.cast_natCast hed, ZMod.cast_zero, (ZMod.natCast_eq_zero_iff n e).mpr hen]
  have hnorm := (band5_cast_addEquiv_eq_iff hed σ).mpr hproj
  rw [hb, map_zero, ZMod.cast_natCast hed, ZMod.cast_zero] at hnorm
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff b e).mp hnorm))

/-- The normalized fine labels over one coarse label carry at most its full projected mass. -/
theorem band5_normalized_coarse_mass_le {d e q : ℕ} [NeZero d] {A : Finset (ZMod d)}
    (hed : e ∣ d) (σ : ZMod d ≃+ ZMod d) {μ : ZMod d → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    ((fiber (band5Labels A σ) e q).map fun j : ℕ => μ (σ.symm (j : ZMod d))).sum ≤
      ∑ j ∈ (Finset.univ : Finset (ZMod d)).filter
        (fun j => ZMod.cast j = (ZMod.cast (σ.symm (q : ZMod d)) : ZMod e)), μ j := by
  classical
  let B := fiber (band5Labels A σ) e q
  let f (j : ℕ) := σ.symm (j : ZMod d)
  have hB : B.Nodup := (Finset.sort_nodup _ _).filter _
  change ((B.map (μ ∘ f)).sum) ≤ _
  rw [← List.sum_toFinset _ hB]
  have hft : Set.InjOn f (↑B.toFinset : Set ℕ) := by
    intro i hi j hj hij
    have hi' := (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    have hj' := (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
    have hcast := congrArg ZMod.val (σ.symm.injective hij)
    rwa [ZMod.val_natCast_of_lt (mem_band5Labels.mp hi').1,
      ZMod.val_natCast_of_lt (mem_band5Labels.mp hj').1] at hcast
  have hproj : B.toFinset.image f ⊆ (Finset.univ : Finset (ZMod d)).filter
      (fun j => ZMod.cast j = (ZMod.cast (f q) : ZMod e)) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hmod := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (band5_cast_addEquiv_eq_iff hed σ.symm).mpr ?_⟩
    rw [ZMod.cast_natCast hed, ZMod.cast_natCast hed, ← ZMod.natCast_mod i e]
    rw [beq_iff_eq.mp hmod]
  calc
    _ = ∑ j ∈ B.toFinset.image f, μ j := (Finset.sum_image hft).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hproj fun j _ _ => hμ j

/-- An absent normalized double is also absent from the physical projected support. -/
theorem band5_normalized_absent_double {d e q : ℕ} [NeZero d] {A : Finset (ZMod d)}
    (hed : e ∣ d) (σ : ZMod d ≃+ ZMod d)
    (habs : ∀ i ∈ band5Labels A σ, i % e ≠ (2 * q) % e) :
    (ZMod.cast (σ.symm (q : ZMod d)) : ZMod e) +
      (ZMod.cast (σ.symm (q : ZMod d)) : ZMod e) ∉ A.image (ZMod.cast : ZMod d → ZMod e) := by
  intro hhit
  obtain ⟨x, hx, hproj⟩ := Finset.mem_image.mp hhit
  have hi : (σ x).val ∈ band5Labels A σ :=
    mem_band5Labels.mpr ⟨ZMod.val_lt _, by simpa using hx⟩
  apply habs _ hi
  have hcast : (ZMod.cast (σ x) : ZMod e) = ZMod.cast ((2 * q : ℕ) : ZMod d) := by
    rw [← σ.apply_symm_apply ((2 * q : ℕ) : ZMod d)]
    apply (band5_cast_addEquiv_eq_iff hed σ).mpr
    rw [Nat.cast_mul, Nat.cast_two, two_mul, map_add, ZMod.cast_add hed]
    exact hproj
  rw [← ZMod.natCast_zmod_val (σ x), ZMod.cast_natCast hed, ZMod.cast_natCast hed] at hcast
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast

/-- Fine labels above a half-full coarse label fit in the strip above the least member. -/
theorem band5_normalized_coarse_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d e q : ℕ} [NeZero d] [NeZero e] {A : Finset (ZMod d)}
    {μ z : ZMod d → ℝ} (hP : StandingProfile U S P a) (hs : 0 ≤ s)
    (hed : e ∣ d) (σ : ZMod d ≃+ ZMod d) (hL : LabelProfile U S s d μ z)
    (hxE : ∀ᶠ n : ℕ in U, leastPositive (S n) ≤ ⌊s * n⌋₊)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
      2 * (windowFiber (S n) (leastPositive (S n)) e ⌊s * n⌋₊
        (ZMod.cast (σ.symm (q : ZMod d)) : ZMod e)).card ≤ leastPositive (S n) / e) :
    ((fiber (band5Labels A σ) e q).map fun j : ℕ => μ (σ.symm (j : ZMod d))).sum ≤
      ((d / e : ℕ) : ℝ) * (s / 2 - a / 4) := by
  let F := (Finset.univ : Finset (ZMod d)).filter
    (fun j => ZMod.cast j = (ZMod.cast (σ.symm (q : ZMod d)) : ZMod e))
  have hF : ∀ r ∈ F, ZMod.cast r = (ZMod.cast (σ.symm (q : ZMod d)) : ZMod e) :=
    fun r hr => (Finset.mem_filter.mp hr).2
  have hlo := hxE.mono fun n hn => show leastPositive (S n) ≤ ⌊s * n⌋₊ ∧
      ∀ y ∈ labelMembers (S n) ⌊s * n⌋₊ e (ZMod.cast (σ.symm (q : ZMod d))), leastPositive (S n) ≤ y from
    ⟨hn, fun y hy => Nat.sInf_le ⟨(mem_labelMembers.mp hy).1, (mem_labelMembers.mp hy).2.2.1⟩⟩
  have hbound := band5_labelGroup_le_halfStrip hP hs hed hL hF hP.scale hlo hfib
  have hmass := (band5_normalized_coarse_mass_le (A := A) (q := q) hed σ (labelMass_nonneg hL)).trans hbound
  nlinarith

/-- An absent coarse double gives the stronger strip bound above half the cutoff. -/
theorem band5_normalized_coarse_absent_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d e q : ℕ} [NeZero d] [NeZero e] {A : Finset (ZMod d)}
    {μ z : ZMod d → ℝ} (hP : StandingProfile U S P a) (hs : 0 ≤ s)
    (hed : e ∣ d) (σ : ZMod d ≃+ ZMod d) (hL : LabelProfile U S s d μ z)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊s * n⌋₊ = A)
    (habs : ∀ i ∈ band5Labels A σ, i % e ≠ (2 * q) % e)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
      2 * (windowFiber (S n) (leastPositive (S n)) e ⌊s * n⌋₊
        (ZMod.cast (σ.symm (q : ZMod d)) : ZMod e)).card ≤ leastPositive (S n) / e) :
    ((fiber (band5Labels A σ) e q).map fun j : ℕ => μ (σ.symm (j : ZMod d))).sum ≤
      ((d / e : ℕ) : ℝ) * (s / 4 + a / 4) := by
  let c := (ZMod.cast (σ.symm (q : ZMod d)) : ZMod e)
  have hout : ∀ᶠ n : ℕ in U, c + c ∉ rowResidues (S n) e ⌊s * n⌋₊ := hA.mono fun n hAn => by
    rw [← image_cast_rowResidues hed, hAn]
    exact band5_normalized_absent_double hed σ habs
  obtain ⟨ν, w, hK⟩ := exists_labelProfile (S := S) U hs e
  have hcap := band5_labelMass_le_absent_double hP hs (Nat.pos_of_ne_zero (NeZero.ne e)) hK hout hfib
  have hmass := band5_normalized_coarse_mass_le (A := A) (q := q) hed σ (labelMass_nonneg hL)
  rw [band5_sum_labelMass_cast hed hL hK] at hmass
  rw [Nat.cast_div hed (Nat.cast_ne_zero.mpr (NeZero.ne e))]
  exact hmass.trans (mul_le_mul_of_nonneg_left hcap (by positivity))

end Erdos361
