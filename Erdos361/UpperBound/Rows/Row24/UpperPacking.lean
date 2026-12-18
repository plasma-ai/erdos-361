module

public import Erdos361.UpperBound.Rows.Row24.UpperPackingDeficit
public import Erdos361.UpperBound.Rows.Row24.UpperPackingFive
public import Erdos361.UpperBound.Rows.Row24.UpperPackingTrim
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Rows.Row18.Main
import Erdos361.UpperBound.Rows.Row24.Receiver
public import Erdos361.UpperBound.Rows.Row24.Triple
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The four-window inequality for Row 24's upper packing cells -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a v s : ℝ}

/-- The order-four anchor bounds the physical shell independently of its short donor type. -/
theorem upperPacking_fourNinths (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 ≤ a) (ha' : a ≤ 4 / 9) :
    P (4 / 9) ≤ 1 / 9 := by
  have h := row18_holds (4 / 9) (by norm_num) (by norm_num)
  have h' : MiddleThreshold 210 (4 / 9) (1 / 9) := by norm_num at h ⊢; exact h
  have hclass' : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n) :=
    hclass.mono fun _ h => ⟨(by norm_num : 210 ∣ 420).trans h.1, h.2⟩
  exact (h'.scaledPrefixBound 0 (4 / 9)).profile_le hP hclass' ha ha'

/-- The ancillary geometric gates of an upper packing cell. -/
structure UpperPackingGates (s a B β : ℝ) : Prop where
  short : s ≤ 1
  four : 4 * a ≤ s
  five : s < 5 * a
  positive : 0 < a
  two : 2 * s < 1 + a
  least : a ≤ β
  gap : β ≤ B
  trim : packingTrim s a < a
  budget : 5 * s - 11 * a ≤ 1 + a
  donor_floor : (s - 4 * a) / 8 ≤ B - a
  large : 3 * a * (s - 4 * a) / 32 ≤ (B - a) * (a - (s - 4 * a))
  diameter : ∀ t, t = s - packingTrim s a ∨ t = s - packingTrim s a / 2 →
    t - a ≤ max (4 * t - 1) (1 - 4 * a)
  order_eight : ∀ t, t = s - packingTrim s a ∨ t = s - packingTrim s a / 2 →
    (t - a) / 8 + 2 * (max (t - 1 / 4) (1 / 4 - a) / 8) + s - t ≤ B

/-- The actual donor data consumed by the branch selection. -/
structure UpperPackingDonor (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a v : ℝ) where
  top : ℝ
  seq : ℕ → ℕ
  period : IsActualPeriod U S seq top
  step : ℕ
  parameter : ℕ
  label : ZMod step
  least_le : a ≤ top
  top_le : top ≤ v - 3 * a
  mass : P top = P (v - 3 * a)
  step_pos : 1 ≤ step
  parameter_pos : 1 ≤ parameter
  span_lower : (step : ℝ) * parameter * P (v - 3 * a) ≤ top - a
  span_upper : top - a ≤ (step : ℝ) * (parameter + 1) * P (v - 3 * a)
  prefix_class : ∀ᶠ n in U, (leastPositive (S n) : ZMod step) = label ∧
    ∀ z ∈ S n, 0 < z → z ≤ ⌊(v - 3 * a) * n⌋₊ → (z : ZMod step) = label
  blocks : ∀ h : ℕ, 2 * parameter ≤ h → ∃ A Z : ℕ → ℝ,
    Tendsto (fun n => A n / n) U
      (𝓝 (h * a + 2 * parameter * (top - a) - parameter * (parameter + 1) * step * P (v - 3 * a))) ∧
    Tendsto (fun n => Z n / n) U
      (𝓝 (h * a + (h - 2 * (parameter : ℝ)) * (top - a) + parameter * (parameter + 1) * step * P (v - 3 * a))) ∧
    ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod step) = h * label → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n

/-- A positive short prefix supplies an actual donor for upper packing. -/
theorem upperPacking_donor (hP : StandingProfile U S P a) (ha : 0 < a) (hv : 4 * a ≤ v)
    (hp : 0 < P (v - 3 * a)) : Nonempty (UpperPackingDonor U S P a v) := by
  obtain ⟨y, b, d, k, r, hab, hb, hmass, hd, hk, hlo, hhi, hlim, hmem, hclass, -, hblock⟩ :=
    A5.prefixLevBlock (t := v - 3 * a) hP (by linarith) hp
  exact ⟨⟨b, y, ⟨hmem, hlim, ha.trans_le hab⟩, d, k, r, hab, hb, hmass, hd, hk, hlo, hhi, hclass, hblock⟩⟩

/-- The two repeated triples and five-slot word retain their short supports for branch selection. -/
structure UpperPackingReports (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (a s B β : ℝ) where
  d₁ : ℝ
  d₂ : ℝ
  upper : ℝ
  deficit₁ : UpperPackingDeficit s a (P (s - 3 * a)) d₁
  deficit₂ : UpperPackingDeficit s a (P (s - 3 * a)) d₂
  arm : UpperPackingArm s a (P (s - 3 * a)) β B upper
  support₁ : d₁ = 0 ∨ ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k
  support₂ : d₂ = 0 ∨ ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k
  supportUpper : upper = a ∨ ∃ e k : ℕ, 9 ≤ e ∧ 5 * k ≤ e + 3 ∧ ShortUpperPackingSupport U S a s e k
  unsaturated : d₁ = 0 → d₂ = 0 → upper = a →
    P s ≤ 13 * P (s - 3 * a) / 16 + 15 * a / 16 + 3 * packingTrim s a / 4

/-- The physical packing estimate with projected supports available to the donor selector. -/
theorem profile_le_upperPacking_with_reports (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) {B β : ℝ} (G : UpperPackingGates s a B β)
    (htriple : B < P s → leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 ≤ a)
    (hhole : B < P s → ∀ᶠ n in U, ∀ z ∈ S n, ¬ (β * n ≤ z ∧ (z : ℝ) ≤ B * n))
    {branch : UpperPackingReports U S P a s B β → ℝ → Prop}
    (hbranch : B < P s → B - a < P (s - 3 * a) →
      ∀ (D : UpperPackingDonor U S P a s) (R : UpperPackingReports U S P a s B β),
        ∃ b₀ ≤ D.top, branch R b₀)
    (hscore : ∀ {R : UpperPackingReports U S P a s B β} {b₀ : ℝ}, B - a < P (s - 3 * a) →
      branch R b₀ →
      (13 * P (s - 3 * a) / 16 + 3 * (a + R.d₁) / 4 + 3 * R.upper / 16 + packingTrimCost s a b₀ ≤ B) ∧
      (13 * P (s - 3 * a) / 16 + 3 * (a + R.d₂) / 4 + 3 * R.upper / 16 + packingTrimCost s a b₀ ≤ B)) :
    P s ≤ B := by
  by_contra! hex
  have ha := G.positive
  let ε := packingTrim s a
  have hε : 0 ≤ ε := le_max_left _ _
  have heA : ε < a := G.trim
  have hv₄ := G.four
  have h4 := fourLeastWindows hP G.five.le
  let u := P (s - 3 * a)
  let z₀ := leastWindow P s a 0
  let z₁ := leastWindow P s a 1
  let z₂ := leastWindow P s a 2
  have h3 : leastWindow P s a 3 = u := by
    rw [h4.2, leastWindowTop]
    norm_num [u]
  have hsum : P s = z₀ + z₁ + z₂ + u := by simpa only [h3] using h4.1
  have hu : B - a < u := by linarith [htriple hex]
  have hu8 : (s - 4 * a) / 8 < u := G.donor_floor.trans_lt hu
  obtain ⟨D⟩ := upperPacking_donor hP ha hv₄ (by linarith)
  have hb : 3 * s - 2 * a - ε ≤ 1 + a := by
    have hm : 3 * s - 1 - 3 * a ≤ ε := le_max_right _ _
    linarith
  have hfloor : s - 4 * a < 9 * u := by linarith
  have hδ (t : Fin 3 → ℝ)
      (ht : t = ![s - ε, s - a, s - a] ∨ t = ![s - ε / 2, s - ε / 2, s - 2 * a]) :
      ∃ d, UpperPackingDeficit s a u d ∧ ∑ i, windowMass P a (t i) ≤ a + d ∧
        (d = 0 ∨ ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k) := by
    have ht₀ : t 0 = s - ε ∨ t 0 = s - ε / 2 := by
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    apply packing_trimmed_deficit hP h420 ha ht hε heA hv₄ G.short hb G.two hfloor
      (G.diameter _ ht₀) (G.order_eight _ ht₀) hex
  obtain ⟨d₁, hd₁, hU, hUs⟩ := hδ ![s - ε, s - a, s - a] (Or.inl rfl)
  obtain ⟨d₂, hd₂, hV, hVs⟩ := hδ ![s - ε / 2, s - ε / 2, s - 2 * a] (Or.inr rfl)
  have hU' : windowMass P a (s - ε) + 2 * z₁ ≤ a + d₁ := by
    simp only [Fin.sum_univ_three, z₁, leastWindow, leastWindowTop, Nat.cast_one, one_mul] at hU ⊢
    norm_num at hU ⊢
    linarith
  have hV' : 2 * windowMass P a (s - ε / 2) + z₂ ≤ a + d₂ := by
    simp only [Fin.sum_univ_three, z₂, leastWindow, leastWindowTop] at hV ⊢
    norm_num at hV ⊢
    linarith
  have hz₀ : z₀ = windowMass P a s := by simp [z₀, leastWindow, leastWindowTop]
  have hF := packing_five_slot hP h420 ha hv₄ G.least G.gap G.budget (by linarith [G.five])
    hu hu8 G.large (hhole hex)
  have hupper : ∃ f, UpperPackingArm s a u β B f ∧ 4 * z₂ + u ≤ f ∧
      (f = a ∨ ∃ e k : ℕ, 9 ≤ e ∧ 5 * k ≤ e + 3 ∧ ShortUpperPackingSupport U S a s e k) := by
    rcases hF with h | ⟨e, he, k, hk, hf, hj, hu', ⟨j, hjrank, hsupport⟩, h⟩
    · exact ⟨a, Or.inl rfl, h, Or.inl rfl⟩
    · have he₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      exact ⟨_, Or.inr ⟨e, he, k, hk, hf, hj, hu', rfl⟩, h, Or.inr ⟨e, j, he₀, hjrank, hsupport⟩⟩
  obtain ⟨f, hf, hF, hFs⟩ := hupper
  have hmass : P s = 13 * u / 16 + (z₀ + 2 * z₁) / 2 + (2 * z₀ + z₂) / 4 + 3 * (4 * z₂ + u) / 16 := by
    rw [hsum]
    ring
  have hplain (h₁ : d₁ = 0) (h₂ : d₂ = 0) (h₃ : f = a) :
      P s ≤ 13 * u / 16 + 15 * a / 16 + 3 * ε / 4 := by
    have htrim := packing_trim_unconditional (s := s) hP hε
    linarith only [hmass, hU', hV', hF, htrim, hz₀, h₁, h₂, h₃]
  let R : UpperPackingReports U S P a s B β :=
    ⟨d₁, d₂, f, hd₁, hd₂, hf, hUs, hVs, hFs, hplain⟩
  obtain ⟨b₀, hb₀, hbranch₀⟩ := hbranch hex hu D R
  have hcost := packing_trim_reflected hP D.period D.top_le hb₀ (by linarith)
  obtain ⟨hscore₁, hscore₂⟩ := hscore hu hbranch₀
  change 13 * u / 16 + 3 * (a + d₁) / 4 + 3 * f / 16 + packingTrimCost s a b₀ ≤ B at hscore₁
  change 13 * u / 16 + 3 * (a + d₂) / 4 + 3 * f / 16 + packingTrimCost s a b₀ ≤ B at hscore₂
  change (windowMass P a s - windowMass P a (s - ε)) / 2 +
    (windowMass P a s - windowMass P a (s - ε / 2)) / 2 ≤ packingTrimCost s a b₀ at hcost
  rcases le_total d₁ d₂ with h | h
  · linarith only [hex, hmass, hU', hV', hF, hcost, hz₀, h, hscore₂]
  · linarith only [hex, hmass, hU', hV', hF, hcost, hz₀, h, hscore₁]

/-- A packing score closes the profile after its geometry supplies a donor branch. -/
theorem profile_le_upperPacking (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {B β : ℝ} (G : UpperPackingGates s a B β)
    (htriple : B < P s → leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 ≤ a)
    (hhole : B < P s → ∀ᶠ n in U, ∀ z ∈ S n, ¬ (β * n ≤ z ∧ (z : ℝ) ≤ B * n))
    {branch : ℝ → ℝ → Prop}
    (hbranch : B < P s → B - a < P (s - 3 * a) →
      ∀ D : UpperPackingDonor U S P a s, ∃ b₀ ≤ D.top, branch (P (s - 3 * a)) b₀)
    (hscore : ∀ u b₀ d f : ℝ, B - a < u → branch u b₀ →
      UpperPackingDeficit s a u d → UpperPackingArm s a u β B f →
      13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b₀ ≤ B) :
    P s ≤ B :=
  profile_le_upperPacking_with_reports hP h420 G htriple hhole
    (branch := fun _ b₀ => branch (P (s - 3 * a)) b₀)
    (fun hex hu D _ => hbranch hex hu D) fun {R} {b₀} hu hb =>
      ⟨hscore _ b₀ R.d₁ R.upper hu hb R.deficit₁ R.arm,
        hscore _ b₀ R.d₂ R.upper hu hb R.deficit₂ R.arm⟩

/-- Upper packing on the ramp, with the consecutive triple and forbidden
generator interval discharged from their physical gates. -/
theorem profile_le_upperPacking_ramp (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : 1 / 60 ≤ a)
    (G : UpperPackingGates s a ((5 * s - 1) / 11) ((24 * s - 7) / 33))
    {m : ℕ} (hm : 0 < m) (horder : W26OrderBound U S s a m)
    (h₃ : 3 * s - 3 * a ≤ 1 + a) (h₄ : 4 * s ≤ 1 + 8 * a)
    (hW26 : a + (max 0 (4 * s - 1 - 7 * a) / 2 + (s - 4 * a)) / m ≤ (5 * s - 1) / 11)
    (hperiod : (5 * s - 1) / 11 < P s → ∀ (y : ℕ → ℕ) (Y : ℝ),
      IsActualPeriod U S y Y → (24 * s - 7) / 33 ≤ Y → Y ≤ (5 * s - 1) / 11 →
      WindowPairCapUpTo P Y s)
    {branch : ℝ → ℝ → Prop}
    (hbranch : (5 * s - 1) / 11 < P s → (5 * s - 1) / 11 - a < P (s - 3 * a) →
      ∀ D : UpperPackingDonor U S P a s, ∃ b₀ ≤ D.top, branch (P (s - 3 * a)) b₀)
    (hscore : ∀ u b₀ d f : ℝ, (5 * s - 1) / 11 - a < u → branch u b₀ →
      UpperPackingDeficit s a u d → UpperPackingArm s a u ((24 * s - 7) / 33) ((5 * s - 1) / 11) f →
      13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b₀ ≤ (5 * s - 1) / 11) :
    P s ≤ (5 * s - 1) / 11 :=
  profile_le_upperPacking hP h420 G
    (consecutiveTriple_W26_of_order_bound hP h420 G.positive G.four G.two h₃ h₄ hm horder hW26)
    (fun hex => eventually_notMem_hole_of_interval hP hs₀ hs₁ ha₀ hex (hperiod hex)) hbranch hscore

end Erdos361.Row24
