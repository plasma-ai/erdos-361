module

public import Erdos361.Certificates.Row3Triples.Cover
public import Erdos361.UpperBound.Anchors.A15.Tripled
public import Erdos361.UpperBound.Rows.Row3.SmallGate
public import Erdos361.UpperBound.Rows.Row3.TripledRanks
public import Erdos361.UpperBound.Rows.Row20.ShortTripledSearch
public import Erdos361.UpperBound.Rows.T6.PrimeCoverage

import Erdos361.Certificates.Row3Supports.Sound
import Erdos361.Certificates.T6TripledWidths.Coverage19
import Erdos361.Certificates.T6TripledWidths.Search32
import Erdos361.Certificates.T6TripledWidths.Search36
import Erdos361.Certificates.T6TripledWidths.Search38
import Erdos361.Certificates.T6TripledWidths.SearchSmall
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row3.TripledFacts
import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeOrbit
import Erdos361.UpperBound.Rows.Row20.SmallTripledFinite
import Erdos361.UpperBound.Rows.T6.Order50Cover
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the tripled pair at the saturated orders

A violation of the rate `24/67` at a saturated order `e` gives a core `C ∋ 0` of `(e + 1)/3`
labels whose `k`-fold sums have tails from `k H₁`, `H₁ = (1 + 19/440)/3 = 153/440`
(`Row20.finiteSmallTripled_of_core`). A unit carries the core, the target and the tails to a key
of the tripled width tables: by a searched representative (`covered_key`), by Vosper at the prime
orders, by the order-19 census, or by the order-50 census. The facts of the key then bound
`e P(c)` by `μ e` (`key_false`), against excess at `c = 67/220`. Order 8 is not saturated and
enters as `EightGate`; with it the finite tripled gate of range A holds (`finiteTripledGate`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row3

open Shared A15 Row20.TripledPrime
open Certificates.Row3Triples (Facts mask masksOf tableOrders known_sound known_support
  core50_sound core50_support)
open Certificates.Row3Supports (powerFrom maskIn_power)
open Certificates.T6TripledWidths (CoreKey knownKeys coreSearch coverSearch levelCovered)

/-- The tail heights `k H₁`, `H₁ = (1 + 19/440)/3 = 153/440`. -/
def tailHeight (k : ℕ) : ℚ := k * (153 / 440)

theorem tailHeight_cast (k : ℕ) : (tailHeight k : ℝ) = k * ((1 + 19 / 440) / 3) := by
  rw [tailHeight]
  push_cast
  ring

/-- The recorded mask of the `k`-fold sums of a core lies in their classes. -/
theorem mask_masksOf {e : ℕ} {l : List ℕ} (hl : ∀ r ∈ l, r < e) (k i : ℕ) (hk : 0 < k)
    (h : (mask (masksOf e l) k).testBit i = true) : (i : ZMod e) ∈ k • coreSet e l := by
  rcases Nat.lt_or_ge 4 k with hk4 | hk4
  · have h0 : mask (masksOf e l) k = 0 := by
      rw [mask, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        simp only [masksOf, List.length_map, List.length_range]
        change 4 ≤ k - 1
        omega)]
      rfl
    rw [h0, Nat.zero_testBit] at h
    exact absurd h Bool.false_ne_true
  · have hpow : mask (masksOf e l) k = powerFrom e 1 l k := by
      interval_cases k <;> rfl
    rw [hpow] at h
    exact maskIn_power (fun r hr => ⟨(hl r hr).le,
      Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hr)⟩) k i h

/-- A checked core whose classes of `k`-fold sums have tails from `k H₁`, under a unit carrying
the target to the core's target, contradicts excess at `c = 67/220`. -/
theorem key_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {e t v : ℕ} {l : List ℕ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hexcess : 3 / 55 < P (67 / 220)) (he : 0 < e) (hl : ∀ r ∈ l, r < e)
    (hsound : ∀ {E : Finset ℕ} {m height : ℕ → ℝ}, Facts e t (masksOf e l) E m height →
      ∑ r ∈ insert 0 E, m r ≤ e * (3 / 55))
    (h0 : 0 ∈ coreSet e l) (hv : IsUnit (v : ZMod e))
    (hnorm : ∀ᶠ n : ℕ in U, (v : ZMod e) * (n : ZMod e) = t)
    (hTail : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => coreSet e l),
      ProfileTail U S (v : ZMod e) r (tailHeight j : ℝ)) : False := by
  obtain ⟨E, hE, ⟨D⟩⟩ := T6.exists_massData (s := 67 / 220) hP (by norm_num) he hv
  have hsum := hsound (tripled_facts D hP ha he hE hv hnorm h0 (mask_masksOf hl) fun k hk r hr => by
    rw [← A1.sumFinset_const] at hr
    have h := hTail k hk r hr
    rwa [tailHeight, Rat.cast_mul, Rat.cast_natCast, show ((153 / 440 : ℚ) : ℝ) = 153 / 440 by
      norm_num] at h)
  rw [← D.total] at hsum
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  nlinarith

/-- A key of the tripled width tables at an order of row 3, reached with its tails, contradicts
excess at `c`. -/
theorem table_key_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {e t v : ℕ} {l : List ℕ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hexcess : 3 / 55 < P (67 / 220)) (he : e ∈ tableOrders)
    (hkey : (⟨e, t, l⟩ : CoreKey) ∈ knownKeys) (h0 : 0 ∈ coreSet e l) (hv : IsUnit (v : ZMod e))
    (hnorm : ∀ᶠ n : ℕ in U, (v : ZMod e) * (n : ZMod e) = t)
    (hTail : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => coreSet e l),
      ProfileTail U S (v : ZMod e) r (tailHeight j : ℝ)) : False := by
  have hpos : ∀ e ∈ tableOrders, 0 < e := by decide
  exact key_false hP ha hexcess (hpos e he) (known_support he hkey) (known_sound he hkey) h0 hv
    hnorm hTail

private theorem aperiodic_image_unit {d : ℕ} {u : ZMod d} (hu : IsUnit u) {X : Finset (ZMod d)}
    (hX : Aperiodic X) : Aperiodic (X.image (u * ·)) := by
  intro g hg
  obtain ⟨v, hv⟩ : ∃ v : ZMod d, v * u = 1 := ⟨↑hu.unit⁻¹, hu.unit.inv_mul⟩
  have hinj : Function.Injective (u * ·) := fun _ _ h => hu.mul_left_cancel h
  have hshift : (v * g) +ᵥ X = X := by
    apply Finset.image_injective hinj
    change ((v * g) +ᵥ X).image (u * ·) = X.image (u * ·)
    conv_rhs => rw [← hg]
    simp only [← Finset.image_vadd, Finset.image_image]
    apply congrArg (fun f : ZMod d → ZMod d => X.image f)
    funext x
    simp only [Function.comp_apply, vadd_eq_add]
    rw [mul_add, ← mul_assoc, mul_comm u v, hv, one_mul]
  calc
    g = (u * v) * g := by rw [mul_comm u v, hv, one_mul]
    _ = 0 := by rw [mul_assoc, hX _ hshift, mul_zero]

/-- A unit carrying the target to a searched representative, and then the search, carry a core
and its tails to a known key. -/
theorem searched_key {d k t w₀ : ℕ} [NeZero d] {H : ℕ → ℚ} {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} (hsearch : coreSearch d t k = true) (ht : t < d)
    (hw₀ : IsUnit (w₀ : ZMod d)) {C : Finset (ZMod d)} {b : ZMod d} (hcard : C.card = k + 1)
    (hzero : 0 ∈ C) (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C))
    (hwb : (w₀ : ZMod d) * b = t) (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    (hraw : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod d) r (H j : ℝ)) :
    ∃ (t' : ℕ) (l : List ℕ) (v : ℕ), ⟨d, t', l⟩ ∈ knownKeys ∧ 0 ∈ coreSet d l ∧
      IsUnit (v : ZMod d) ∧ (∀ᶠ n : ℕ in U, (v : ZMod d) * (n : ZMod d) = t') ∧
      ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => coreSet d l),
        ProfileTail U S (v : ZMod d) r (H j : ℝ) := by
  classical
  let ψ : ZMod d →+ ZMod d := AddMonoidHom.mulLeft (w₀ : ZMod d)
  have hinj : Function.Injective ψ := fun _ _ h => hw₀.mul_left_cancel h
  let C₁ := C.image ψ
  have hcard₁ : C₁.card = k + 1 := (Finset.card_image_of_injective _ hinj).trans hcard
  have hzero₁ : 0 ∈ C₁ := Finset.mem_image.mpr ⟨0, hzero, map_zero ψ⟩
  have htriple : C₁ + C₁ + C₁ = (C + C + C).image ψ := by
    rw [Finset.image_add, Finset.image_add]
  have hmiss₁ : (t : ZMod d) ∉ C₁ + C₁ + C₁ := by
    rw [htriple, ← hwb]
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    exact hmiss (hinj he ▸ hx)
  have haper₁ : ∀ g : ZMod d, g +ᵥ (C₁ + C₁ + C₁) = C₁ + C₁ + C₁ → g = 0 := by
    rw [htriple]
    exact aperiodic_image_unit hw₀ haper
  obtain ⟨c, hc, w, ho, hw, htgt, hsupp⟩ := coverSearch hsearch ht hcard₁ hzero₁ hmiss₁ haper₁
  have hU : IsUnit ((w : ZMod d) * w₀) := hw.mul hw₀
  let φ : ZMod d →+ ZMod d := AddMonoidHom.mulLeft ((w : ZMod d) * w₀)
  let v := ((w : ZMod d) * w₀).val
  have hv : (v : ZMod d) = (w : ZMod d) * w₀ := ZMod.natCast_zmod_val _
  have hC : coreSet d c.support = C.image φ := by
    rw [coreSet, hsupp, Finset.image_image]
    apply congrArg (fun f : ZMod d → ZMod d => C.image f)
    funext z
    change (w : ZMod d) * ((w₀ : ZMod d) * z) = (w : ZMod d) * w₀ * z
    rw [mul_assoc]
  have hkey : (⟨d, c.target, c.support⟩ : CoreKey) ∈ knownKeys := by
    rw [← ho]
    exact hc
  have hC₀ : 0 ∈ coreSet d c.support := by
    rw [hC]
    exact Finset.mem_image.mpr ⟨0, hzero, map_zero φ⟩
  have hnorm : ∀ᶠ n : ℕ in U, (v : ZMod d) * (n : ZMod d) = c.target :=
    hbEvent.mono fun _ hn => by rw [hv, hn, htgt, ← hwb, mul_assoc]
  refine ⟨c.target, c.support, v, hkey, hC₀, hv ▸ hU, hnorm, fun j hj r hr => ?_⟩
  have hImage : (sumFinset (fun _ : Fin j => C)).image φ =
      sumFinset (fun _ : Fin j => coreSet d c.support) := by
    rw [OpenMathAgents.image_sumFinset φ, hC]
  obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp (hImage.symm ▸ hr)
  apply (hraw j hj q hq).transport le_rfl
  intro z hz
  rw [one_mul]
  apply hU.mul_left_cancel
  rw [hv] at hz
  exact hz.trans hqr.symm

private theorem exists_unit_rep {m e : ℕ} [NeZero e] {reps : List ℕ}
    (hcheck : targetsCovered m e reps = true) {n : ℕ} (hn : m ∣ n) {b : ZMod e} (hb : b ≠ 0)
    (hnb : (n : ZMod e) = b) :
    ∃ w t : ℕ, t ∈ reps ∧ IsUnit (w : ZMod e) ∧ (w : ZMod e) * b = t := by
  have hs : b.val < e := ZMod.val_lt b
  have hbs : ((b.val : ℕ) : ZMod e) = b := ZMod.natCast_zmod_val b
  have hdvd : Nat.gcd m e ∣ b.val := by
    rw [← hnb, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right m e)).mpr ((Nat.gcd_dvd_left m e).trans hn)
  have hs₀ : b.val ≠ 0 := fun h => hb (by rw [← hbs, h, Nat.cast_zero])
  have h := List.all_eq_true.mp hcheck b.val (List.mem_range.mpr hs)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | ⟨w, -, hw, ht⟩
  · exact (h (Nat.mod_eq_zero_of_dvd hdvd)).elim
  · exact (hs₀ h).elim
  · refine ⟨w, w * b.val % e, ht, (ZMod.isUnit_iff_coprime w e).mpr hw, ?_⟩
    rw [ZMod.natCast_mod, Nat.cast_mul, hbs]

/-- A core on a class of multiples whose targets the searched representatives cover is carried
with its tails to a known key. -/
theorem covered_key {m e k : ℕ} [NeZero e] {H : ℕ → ℚ} {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {reps : List ℕ} (hcovered : targetsCovered m e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    {C : Finset (ZMod e)} {b : ZMod e} (hcard : C.card = k + 1) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C)) (hclass : ∀ᶠ n : ℕ in U, m ∣ n)
    (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hraw : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod e) r (H j : ℝ)) :
    ∃ (t' : ℕ) (l : List ℕ) (v : ℕ), ⟨e, t', l⟩ ∈ knownKeys ∧ 0 ∈ coreSet e l ∧
      IsUnit (v : ZMod e) ∧ (∀ᶠ n : ℕ in U, (v : ZMod e) * (n : ZMod e) = t') ∧
      ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => coreSet e l),
        ProfileTail U S (v : ZMod e) r (H j : ℝ) := by
  have hz : (0 : ZMod e) ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
  have hb : b ≠ 0 := by
    rintro rfl
    exact hmiss (Finset.mem_add.mpr ⟨0, hz, 0, hzero, zero_add _⟩)
  obtain ⟨n, hn, hnb⟩ := (hclass.and hbEvent).exists
  obtain ⟨w₀, t₀, ht₀, hw₀, hwb⟩ := exists_unit_rep hcovered hn hb hnb
  obtain ⟨hlt, hcore⟩ := hsearch t₀ ht₀
  exact searched_key hcore hlt hw₀ hcard hzero hmiss haper hwb hbEvent hraw

/-- The rate `24/67` at the actual saturated tripled quotients of order `e` at the target `n`. -/
def SaturatedRate (S : AddSubmonoid ℕ) (n e : ℕ) : Prop :=
  ∀ T V : ℕ, 3 * (T + V) + 1 ≤ n + leastPositive S →
    ActualTripledQuotient S n (leastPositive S) e T V →
    let X := (rowResidues S (leastPositive S) T).image (ZMod.cast : ZMod (leastPositive S) → ZMod e)
    let Y := (rowResidues S (leastPositive S) V).image (ZMod.cast : ZMod (leastPositive S) → ZMod e)
    (X + Y).card = (e + 1) / 3 → X.card + Y.card = (X + Y).card + 1 →
    ((rowResidues S (leastPositive S) T).card : ℝ) + (rowResidues S (leastPositive S) V).card ≤
      24 / 67 * leastPositive S

/-- The rate holds at a saturated order whenever every core of that order with tails from
`k H₁` contradicts excess. -/
theorem rate_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {e : ℕ}
    (he : 0 < e) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (ha : a ≤ 19 / 440)
    (hrank : (((e + 1) / 3 : ℕ) : ℝ) ≤ 24 / 67 * e)
    (hcore : ∀ {C : Finset (ZMod e)} {b : ZMod e}, C.card = (e + 1) / 3 → 0 ∈ C →
      b ∉ C + C + C → Aperiodic (C + C + C) → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
      (∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
        ProfileTail U S (1 : ZMod e) r (tailHeight k : ℝ)) → False) :
    ∀ᶠ n : ℕ in U, SaturatedRate (S n) n e :=
  Row20.finiteSmallTripled_of_core he hP
    (hclass.mono fun _ h => ⟨(by norm_num : 420 ∣ 60060).trans h.1, h.2⟩) ha hrank
    fun hcard hzero hmiss haper hb htails => hcore hcard hzero hmiss haper (hb.mono fun _ h => h.1)
      fun k hk r hr => by rw [tailHeight_cast]; exact htails k hk r hr

/-- The common hypotheses of the rates at each order. -/
structure TripledSetting (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) :
    Prop where
  profile : StandingProfile U S P a
  class_min : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)
  nonneg : 0 ≤ a
  le : a ≤ 19 / 440
  excess : 3 / 55 < P (67 / 220)

/-- At an order of the tables whose targets the searched representatives cover, the rate
holds. -/
theorem searched_rate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {e k : ℕ} [NeZero e] (G : TripledSetting U S P a) (he : e ∈ tableOrders)
    (hk : (e + 1) / 3 = k + 1) {reps : List ℕ} (hcovered : targetsCovered 60060 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    (hrank : (((e + 1) / 3 : ℕ) : ℝ) ≤ 24 / 67 * e) : ∀ᶠ n : ℕ in U, SaturatedRate (S n) n e :=
  rate_of_core (NeZero.pos e) G.profile G.class_min G.le hrank fun hcard hzero hmiss haper hb htails => by
    obtain ⟨t, l, v, hkey, h0, hv, hnorm, hTail⟩ := covered_key hcovered hsearch (hcard.trans hk)
      hzero hmiss haper (G.class_min.mono fun _ h => h.1) hb htails
    exact table_key_false G.profile G.nonneg G.excess he hkey h0 hv hnorm hTail

/-- At the prime orders of the progressions, the rate holds by Vosper. -/
theorem prime_rate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {p : ℕ}
    [Fact p.Prime] (G : TripledSetting U S P a) (hp : p ∈ T6.primeProgressionOrders)
    (he : p ∈ tableOrders) (hrank : (((p + 1) / 3 : ℕ) : ℝ) ≤ 24 / 67 * p) :
    ∀ᶠ n : ℕ in U, SaturatedRate (S n) n p :=
  rate_of_core (Fact.out : p.Prime).pos G.profile G.class_min G.le hrank
    fun hcard hzero hmiss _ hb htails => by
      obtain ⟨t, l, v, hkey, -, h0, hv, hnorm, hTail⟩ :=
        normalize_progression_tails hp hcard hzero hmiss hb htails
      exact table_key_false G.profile G.nonneg G.excess he hkey h0 hv hnorm hTail

/-- At order 19 the rate holds by the census of its cores. -/
theorem rate19 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (G : TripledSetting U S P a) : ∀ᶠ n : ℕ in U, SaturatedRate (S n) n 19 :=
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rate_of_core (by norm_num) G.profile G.class_min G.le (by norm_num)
    fun hcard hzero hmiss _ hb htails => by
      obtain ⟨l, v, hkey, h0, hv, hnorm, hTail⟩ :=
        normalize_tails (q := 5) Certificates.T6TripledWidths.level19_covered hcard hzero hmiss hb
          htails
      exact table_key_false G.profile G.nonneg G.excess (by decide) hkey h0 hv hnorm hTail

/-- At order 50 the rate holds by the census of its cores, with target `10`. -/
theorem rate50 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (G : TripledSetting U S P a) : ∀ᶠ n : ℕ in U, SaturatedRate (S n) n 50 := by
  refine rate_of_core (by norm_num) G.profile G.class_min G.le (by norm_num) ?_
  intro C b hcard hzero hmiss _ hb htails
  obtain ⟨n, hn, hnb⟩ := (G.class_min.and hb).exists
  have hmissₙ : (n : ZMod 50) ∉ C + C + C := by rw [hnb]; exact hmiss
  obtain ⟨u, core, hu, hun, hc, hcore⟩ :=
    T6.order50_cover_actual ((by norm_num : 4620 ∣ 60060).trans hn.1) hzero hcard hmissₙ
  let ψ : ZMod 50 →+ ZMod 50 := AddMonoidHom.mulLeft u
  let v := u.val
  have hv : (v : ZMod 50) = u := ZMod.natCast_zmod_val u
  have hC : coreSet 50 core = C.image ψ := by
    rw [coreSet, hcore, Finset.image_image]
    exact congrArg (fun g : ZMod 50 → ZMod 50 => C.image g)
      (funext fun x => ZMod.natCast_zmod_val (u * x))
  have h0 : 0 ∈ coreSet 50 core := by
    rw [hC]
    exact Finset.mem_image.mpr ⟨0, hzero, map_zero ψ⟩
  have hnorm : ∀ᶠ m : ℕ in U, (v : ZMod 50) * (m : ZMod 50) = ((10 : ℕ) : ZMod 50) := by
    filter_upwards [hb] with m hm
    rw [hv, hm, ← hnb, hun, Nat.cast_ofNat]
  refine key_false G.profile G.nonneg G.excess (by norm_num) (core50_support hc) (core50_sound hc)
    h0 (by rw [hv]; exact hu) hnorm fun j hj r hr => ?_
  have hImage : (sumFinset (fun _ : Fin j => C)).image ψ =
      sumFinset (fun _ : Fin j => coreSet 50 core) := by
    rw [OpenMathAgents.image_sumFinset ψ, hC]
  obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp (hImage.symm ▸ hr)
  apply (htails j hj q hq).transport le_rfl
  intro z hz
  rw [one_mul]
  apply hu.mul_left_cancel
  rw [hv] at hz
  exact hz.trans hqr.symm

/-- The rate holds at every saturated order of row 3 but `8`. -/
theorem saturated_rates {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (G : TripledSetting U S P a) :
    ∀ e ∈ tripledOrders, ∀ᶠ n : ℕ in U, SaturatedRate (S n) n e := by
  have hsearch (e t k : ℕ) (ht : t < e) (h : coreSearch e t k = true) :
      ∀ t' ∈ [t], t' < e ∧ coreSearch e t' k = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ⟨ht, h⟩
  intro e he
  simp only [tripledOrders, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · refine searched_rate (k := 4) (reps := [4, 8]) G (by decide) rfl (by decide +kernel) ?_
      (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by norm_num, Certificates.T6TripledWidths.coreSearch16_4⟩,
      ⟨by norm_num, Certificates.T6TripledWidths.coreSearch16_8⟩⟩
  · have : Fact (Nat.Prime 17) := ⟨by decide⟩
    exact prime_rate G (by decide) (by decide) (by norm_num)
  · exact searched_rate (k := 5) G (by decide) rfl (by decide +kernel)
      (hsearch 18 6 5 (by norm_num) Certificates.T6TripledWidths.coreSearch18_6) (by norm_num)
  · exact rate19 G
  · have : Fact (Nat.Prime 23) := ⟨by decide⟩
    exact prime_rate G (by decide) (by decide) (by norm_num)
  · exact searched_rate (k := 7) G (by decide) rfl (by decide +kernel)
      (hsearch 24 12 7 (by norm_num) Certificates.T6TripledWidths.coreSearch24_12) (by norm_num)
  · exact searched_rate (k := 7) G (by decide) rfl (by decide +kernel)
      (hsearch 25 5 7 (by norm_num) Certificates.T6TripledWidths.coreSearch25_5) (by norm_num)
  · have : Fact (Nat.Prime 29) := ⟨by decide⟩
    exact prime_rate G (by decide) (by decide) (by norm_num)
  · refine searched_rate (k := 10) (reps := [4, 8, 16]) G (by decide) rfl (by decide +kernel) ?_
      (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by norm_num, Certificates.T6TripledWidths.coreSearch32_4⟩,
      ⟨by norm_num, Certificates.T6TripledWidths.coreSearch32_8⟩,
      ⟨by norm_num, Certificates.T6TripledWidths.coreSearch32_16⟩⟩
  · exact searched_rate (k := 11) G (by decide) rfl (by decide +kernel)
      (hsearch 36 12 11 (by norm_num) Certificates.T6TripledWidths.coreSearch36_12) (by norm_num)
  · exact searched_rate (k := 12) G (by decide) rfl (by decide +kernel)
      (hsearch 38 2 12 (by norm_num) Certificates.T6TripledWidths.coreSearch38_2) (by norm_num)
  · have : Fact (Nat.Prime 41) := ⟨by decide⟩
    exact prime_rate G (by decide) (by decide) (by norm_num)
  · have : Fact (Nat.Prime 47) := ⟨by decide⟩
    exact prime_rate G (by decide) (by decide) (by norm_num)
  · exact rate50 G
  · have : Fact (Nat.Prime 53) := ⟨by decide⟩
    exact prime_rate G (by decide) (by decide) (by norm_num)

/-- The order-eight case of the finite tripled gate: the rate `24/67 + η` at the actual tripled
quotients of order `8` within the budget. -/
def EightGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → a ≤ 19 / 440 → 3 / 55 < P (67 / 220) →
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ T V : ℕ, T ≤ ⌊67 / 220 * (n : ℝ)⌋₊ →
      V ≤ ⌊67 / 220 * (n : ℝ)⌋₊ → 3 * (T + V) + 1 ≤ n + leastPositive (S n) →
      ActualTripledQuotient (S n) n (leastPositive (S n)) 8 T V →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) V).card : ℝ) ≤
        (24 / 67 + η) * leastPositive (S n)

/-- The finite tripled gate of range A, given its order-eight case. -/
theorem finiteTripledGate (h8 : EightGate) : FiniteTripledGate := by
  intro U S P a hP hclass ha₀ ha hexcess η hη
  have G : TripledSetting U S P a := ⟨hP, hclass, ha₀, ha, hexcess⟩
  have hall : ∀ᶠ n : ℕ in U, ∀ e ∈ tripledOrders.toFinset, SaturatedRate (S n) n e :=
    (eventually_all_finset _).mpr fun e he => saturated_rates G e (List.mem_toFinset.mp he)
  filter_upwards [hall, h8 U S P a hP hclass ha₀ ha hexcess η hη, hP.omits, hclass] with n hallₙ
    h8ₙ hnS hclassₙ
  intro T V hT hV hbud
  have hx : (0 : ℝ) ≤ leastPositive (S n) := Nat.cast_nonneg _
  by_contra hlt
  push Not at hlt
  have hviol : 24 * leastPositive (S n) <
      67 * ((rowResidues (S n) (leastPositive (S n)) T).card +
        (rowResidues (S n) (leastPositive (S n)) V).card) := by
    have h : (24 : ℝ) * leastPositive (S n) <
        67 * (((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) +
          (rowResidues (S n) (leastPositive (S n)) V).card) := by nlinarith
    exact_mod_cast h
  obtain ⟨e, hQ, h | ⟨he, hc, hr⟩⟩ :=
    exists_tripledQuotient hnS hclassₙ.1 (Row2.leastPositive_mem hclassₙ.2) hclassₙ.2 hbud hviol
  · subst h
    exact hlt.not_ge (h8ₙ T V hT hV hbud hQ)
  · have h := hallₙ e (List.mem_toFinset.mpr he) T V hbud hQ hc hr
    nlinarith

/-- Range A of row 3, given the order-eight case of its finite tripled gate. -/
theorem small_of_eight (h8 : EightGate) :
    ScaledPrefixBound 60060 (67 / 220) (3 / 55) 0 (11 / 500) :=
  small_of_gate (finiteTripledGate h8)

end Erdos361.Row3
