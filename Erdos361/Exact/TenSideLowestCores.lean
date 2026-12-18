module

public import Erdos361.Exact.TenSideLowestData
public import Erdos361.UpperBound.Rows.Row3.TripledCores
import Erdos361.Exact.TenSideLowestRanks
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

/-! # Saturated quotient orders at equality

The rank-saturated list and the normalizations at each order are the
same as in Row 3. Strict bounds at the normalized keys exclude these
orders even when the profile attains the limiting mass exactly. -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal.TenSideLowest

open Shared A15 Row20.TripledPrime
open Row3 (tripledOrders tailHeight tailHeight_cast mask_masksOf tripled_facts covered_key)
open Certificates.Row3Triples (Facts masksOf tableOrders known_support core50_support)
open Certificates.T6TripledWidths (CoreKey knownKeys coreSearch)

/-- The two lists of normalized cores need strict mass bounds at the endpoint. -/
structure CoreBounds : Prop where
  known : ∀ {e t : ℕ} {l : List ℕ}, e ∈ tableOrders →
    (⟨e, t, l⟩ : CoreKey) ∈ knownKeys → ∀ {E : Finset ℕ} {m height : ℕ → ℝ},
      Facts e t (masksOf e l) E m height → ∑ r ∈ insert 0 E, m r < e * (3 / 55)
  fifty : ∀ {l : List ℕ}, l ∈ Certificates.T6Order50.cores →
    ∀ {E : Finset ℕ} {m height : ℕ → ℝ}, Facts 50 10 (masksOf 50 l) E m height →
      ∑ r ∈ insert 0 E, m r < 50 * (3 / 55)

/-- A checked core whose classes of `k`-fold sums have tails from `k H₁`, under a unit carrying
the target to the core's target, contradicts equality at `c = 67/220`. -/
theorem key_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {e t v : ℕ} {l : List ℕ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hm : P (67 / 220) = 3 / 55) (he : 0 < e) (hl : ∀ r ∈ l, r < e)
    (hsound : ∀ {E : Finset ℕ} {m height : ℕ → ℝ}, Facts e t (masksOf e l) E m height →
      ∑ r ∈ insert 0 E, m r < e * (3 / 55))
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
  rw [← D.total, hm] at hsum
  exact lt_irrefl _ hsum

/-- A key of the tripled width tables at an order of row 3, reached with its tails, contradicts
equality at `c`. -/
theorem table_key_false (hc : CoreBounds) {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ}
    {e t v : ℕ} {l : List ℕ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hm : P (67 / 220) = 3 / 55) (he : e ∈ tableOrders)
    (hkey : (⟨e, t, l⟩ : CoreKey) ∈ knownKeys) (h0 : 0 ∈ coreSet e l) (hv : IsUnit (v : ZMod e))
    (hnorm : ∀ᶠ n : ℕ in U, (v : ZMod e) * (n : ZMod e) = t)
    (hTail : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => coreSet e l),
      ProfileTail U S (v : ZMod e) r (tailHeight j : ℝ)) : False := by
  have hpos : ∀ e ∈ tableOrders, 0 < e := by decide
  exact key_false hP ha hm (hpos e he) (known_support he hkey) (hc.known he hkey) h0 hv
    hnorm hTail

/-- The rate `1791/5000` at the actual saturated tripled quotients of order `e` at the target `n`. -/
def SaturatedRate (S : AddSubmonoid ℕ) (n e : ℕ) : Prop :=
  ∀ T V : ℕ, 3 * (T + V) + 1 ≤ n + leastPositive S →
    ActualTripledQuotient S n (leastPositive S) e T V →
    let X := (rowResidues S (leastPositive S) T).image (ZMod.cast : ZMod (leastPositive S) → ZMod e)
    let Y := (rowResidues S (leastPositive S) V).image (ZMod.cast : ZMod (leastPositive S) → ZMod e)
    (X + Y).card = (e + 1) / 3 → X.card + Y.card = (X + Y).card + 1 →
    ((rowResidues S (leastPositive S) T).card : ℝ) + (rowResidues S (leastPositive S) V).card ≤
      1791 / 5000 * leastPositive S

/-- The rate holds at a saturated order whenever every core of that order with tails from
`k H₁` contradicts equality. -/
theorem rate_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {e : ℕ}
    (he : 0 < e) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (ha : a ≤ 19 / 440)
    (hrank : (((e + 1) / 3 : ℕ) : ℝ) ≤ 1791 / 5000 * e)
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
  bounds : CoreBounds
  mass : P (67 / 220) = 3 / 55

/-- At an order of the tables whose targets the searched representatives cover, the rate
holds. -/
theorem searched_rate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {e k : ℕ} [NeZero e] (G : TripledSetting U S P a) (he : e ∈ tableOrders)
    (hk : (e + 1) / 3 = k + 1) {reps : List ℕ} (hcovered : targetsCovered 60060 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    (hrank : (((e + 1) / 3 : ℕ) : ℝ) ≤ 1791 / 5000 * e) : ∀ᶠ n : ℕ in U, SaturatedRate (S n) n e :=
  rate_of_core (NeZero.pos e) G.profile G.class_min G.le hrank fun hcard hzero hmiss haper hb htails => by
    obtain ⟨t, l, v, hkey, h0, hv, hnorm, hTail⟩ := covered_key hcovered hsearch (hcard.trans hk)
      hzero hmiss haper (G.class_min.mono fun _ h => h.1) hb htails
    exact table_key_false G.bounds G.profile G.nonneg G.mass he hkey h0 hv hnorm hTail

/-- At the prime orders of the progressions, the rate holds by Vosper. -/
theorem prime_rate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {p : ℕ}
    [Fact p.Prime] (G : TripledSetting U S P a) (hp : p ∈ T6.primeProgressionOrders)
    (he : p ∈ tableOrders) (hrank : (((p + 1) / 3 : ℕ) : ℝ) ≤ 1791 / 5000 * p) :
    ∀ᶠ n : ℕ in U, SaturatedRate (S n) n p :=
  rate_of_core (Fact.out : p.Prime).pos G.profile G.class_min G.le hrank
    fun hcard hzero hmiss _ hb htails => by
      obtain ⟨t, l, v, hkey, -, h0, hv, hnorm, hTail⟩ :=
        normalize_progression_tails hp hcard hzero hmiss hb htails
      exact table_key_false G.bounds G.profile G.nonneg G.mass he hkey h0 hv hnorm hTail

/-- At order 19 the rate holds by the census of its cores. -/
theorem rate19 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (G : TripledSetting U S P a) : ∀ᶠ n : ℕ in U, SaturatedRate (S n) n 19 :=
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rate_of_core (by norm_num) G.profile G.class_min G.le (by norm_num)
    fun hcard hzero hmiss _ hb htails => by
      obtain ⟨l, v, hkey, h0, hv, hnorm, hTail⟩ :=
        normalize_tails (q := 5) Certificates.T6TripledWidths.level19_covered hcard hzero hmiss hb
          htails
      exact table_key_false G.bounds G.profile G.nonneg G.mass (by decide) hkey h0 hv hnorm hTail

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
  refine key_false G.profile G.nonneg G.mass (by norm_num) (core50_support hc) (G.bounds.fifty hc)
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

/-- The finite tripled gate of range A, given its order-eight case. -/
theorem finiteTripledGate (hc : CoreBounds) (h8 : EightGate) : FiniteTripledGate := by
  intro U S P a hP hclass ha₀ ha hm η hη
  have G : TripledSetting U S P a := ⟨hP, hclass, ha₀, ha, hc, hm⟩
  have hall : ∀ᶠ n : ℕ in U, ∀ e ∈ tripledOrders.toFinset, SaturatedRate (S n) n e :=
    (eventually_all_finset _).mpr fun e he => saturated_rates G e (List.mem_toFinset.mp he)
  filter_upwards [hall, h8 U S P a hP hclass ha₀ ha hm η hη, hP.omits, hclass] with n hallₙ
    h8ₙ hnS hclassₙ
  intro T V hT hV hbud
  have hx : (0 : ℝ) ≤ leastPositive (S n) := Nat.cast_nonneg _
  by_contra hlt
  push Not at hlt
  have hviol : 1791 * leastPositive (S n) <
      5000 * ((rowResidues (S n) (leastPositive (S n)) T).card +
        (rowResidues (S n) (leastPositive (S n)) V).card) := by
    have h : (1791 : ℝ) * leastPositive (S n) <
        5000 * (((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) +
          (rowResidues (S n) (leastPositive (S n)) V).card) := by nlinarith
    exact_mod_cast h
  obtain ⟨e, hQ, h | ⟨he, hc, hr⟩⟩ :=
    exists_tripledQuotient hnS hclassₙ.1 (Row2.leastPositive_mem hclassₙ.2) hclassₙ.2 hbud hviol
  · subst h
    exact hlt.not_ge (h8ₙ T V hT hV hbud hQ)
  · have h := hallₙ e (List.mem_toFinset.mpr he) T V hbud hQ hc hr
    nlinarith

end Erdos361.Reciprocal.TenSideLowest
