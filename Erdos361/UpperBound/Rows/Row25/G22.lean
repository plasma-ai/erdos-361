module

public import Erdos361.UpperBound.Rows.Row25.G22Guards
public import Erdos361.UpperBound.Rows.Row25.G22Receivers
import Erdos361.UpperBound.Rows.Row19.PairedOrders
import Erdos361.UpperBound.Rows.Row19.PairedSmall
import Erdos361.UpperBound.Rows.Row19.Small
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Rows.Row19.TopFeeLimit
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 25 at minimum scales `1/200` to `1/40`

Six scale bands carry constant paired caps `8/27`, `117/400`, `2/7`, `11/39`, `7/25` and
`3/11`. An allowed pair above the cap leaves less than one fiber of holes at the orders of
`E`, whose zero fibers give a whole-phase tail from `(1 + a)/4 - a`, or at most the deficit
`D_e < 1/2` at the orders of `F`, whose zero fibers fill a tail from
`(1 + a)/4 - (2 - D_e) a`. On the two highest bands the receiver orders 39 and 51 exceed the
cap within the A14 receiver deficit. The guards of `G22Guards.lean` exclude every tail, the
initial strip carries at most `1/16`, and the fourfold fee `7a/32` completes the comparison
with the row bound. -/

@[expose] public section

open Filter Set

namespace Erdos361.Row25

open Row19 (HalfWordPair quarterBudget)

/-- The largest rank `(e + 5)/4` of an allowed pair with two copies of each cutoff on even
targets, `(e + 4)/4` at even orders. -/
def g22Rank (e : ℕ) : ℕ := (e + 4 + e % 2) / 4

/-- An allowed pair on multiples of `4620` sits at an order not dividing `4620`, with rank from
two to `(e + 5)/4`; at orders 16, 24, 32, 36 and 40 the literal exclusions leave at most
`e/4`. -/
private theorem halfWordPair_rank {e k : ℕ} (h : HalfWordPair e 2 4620 k) :
    ¬ e ∣ 4620 ∧ 2 ≤ k ∧ 4 * k ≤ e + 5 ∧
      (e ∈ ({16, 24, 32, 36, 40} : Finset ℕ) → 4 * k ≤ e) := by
  obtain ⟨n, hd, hen, rest⟩ := h
  have h420 : HalfWordPair e 2 420 k := ⟨n, (by norm_num : 420 ∣ 4620).trans hd, hen, rest⟩
  obtain ⟨n', hd', -, hk2, hb⟩ := h420.bound
  have hf := Row19.one_le_fixedPointCorrection (e := e) hd'
  refine ⟨fun h' => hen (h'.trans hd), hk2, by omega, fun he => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  by_contra hk
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact Row19.not_halfWordPair_sixteen (by rwa [show k = 5 by omega] at h420)
  · exact Row19.not_halfWordPair_twentyFour (by rwa [show k = 7 by omega] at h420)
  · exact Row19.not_halfWordPair_thirtyTwo (by rwa [show k = 9 by omega] at h420)
  · exact Row19.not_halfWordPair_thirtySix (by rwa [show k = 10 by omega] at h420)
  · exact Row19.not_halfWordPair_forty (by rwa [show k = 11 by omega] at h420)

/-- The rank bounds of `halfWordPair_rank`. -/
def BandAllowed (e k : ℕ) : Prop :=
  ¬ e ∣ 4620 ∧ 2 ≤ k ∧ 4 * k ≤ e + 5 ∧ (e ∈ ({16, 24, 32, 36, 40} : Finset ℕ) → 4 * k ≤ e)

/-- The rank bounds are decidable. -/
instance (e k : ℕ) : Decidable (BandAllowed e k) := by
  unfold BandAllowed
  infer_instance

/-- One case of the paired cap `c/d`: the rank `k` at order `e` fits the cap, leaves less than
one fiber of holes at an order of `E`, at most `p e / d` fibers at an order of `F`, or is the
receiver rank at an order of `R` within the receiver deficit. -/
def BandCase (c d : ℕ) (E F R : Finset ℕ) (p : ℕ → ℕ) (e k : ℕ) : Prop :=
  d * k ≤ c * e ∨ (d * k ≤ c * e + d ∧ e ∈ E) ∨ (e ∈ F ∧ d * k ≤ c * e + p e) ∨
    (e ∈ R ∧ k = Anchors.receiverRank e ∧
      11 * (d * k) ≤ 11 * (c * e) + d * Anchors.receiverDeficitNumerator e)

/-- One band case is decidable. -/
instance (c d : ℕ) (E F R : Finset ℕ) (p : ℕ → ℕ) (e k : ℕ) :
    Decidable (BandCase c d E F R p e k) := by
  unfold BandCase
  infer_instance

/-- The finite cases of the paired cap `c/d` on multiples of `4620` below order 64. -/
def BandCases (c d : ℕ) (E F R : Finset ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ e < 64, ∀ k < 18, BandAllowed e k → BandCase c d E F R p e k

/-- **Paired orders.** Checked band cases below order 64 cover every allowed pair when the cap
`c/d` exceeds `69/256`. -/
private theorem pairCases_of_band {c d : ℕ} {E F R : Finset ℕ} {p : ℕ → ℕ} (hd : 0 < d)
    (hc : 69 * d ≤ 256 * c) (h : BandCases c d E F R p) {e k : ℕ}
    (hpair : HalfWordPair e 2 4620 k) :
    (k : ℝ) ≤ c / d * e ∨ ((k : ℝ) - 1 ≤ c / d * e ∧ e ∈ E) ∨
      (e ∈ F ∧ (d : ℝ) * ((k : ℝ) - c / d * e) ≤ p e) ∨
      (e ∈ R ∧ k = Anchors.receiverRank e ∧
        11 * ((k : ℝ) - c / d * e) ≤ Anchors.receiverDeficitNumerator e) := by
  obtain ⟨hdiv, hk2, hk, hexc⟩ := halfWordPair_rank hpair
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hθ : (d : ℝ) * (c / d * e) = c * e := by field_simp
  have hfit (h₁ : d * k ≤ c * e) : (k : ℝ) ≤ c / d * e :=
    le_of_mul_le_mul_left (by rw [hθ]; exact_mod_cast h₁) hdR
  by_cases he : e < 64
  · rcases h e he k (by omega) ⟨hdiv, hk2, hk, hexc⟩ with h₁ | ⟨h₁, hE⟩ | ⟨hF, h₁⟩ |
      ⟨hR, hkR, h₁⟩
    · exact Or.inl (hfit h₁)
    · refine Or.inr (Or.inl ⟨le_of_mul_le_mul_left ?_ hdR, hE⟩)
      have : (d : ℝ) * k ≤ c * e + d := by exact_mod_cast h₁
      rw [hθ, mul_sub, mul_one]
      linarith
    · refine Or.inr (Or.inr (Or.inl ⟨hF, ?_⟩))
      have : (d : ℝ) * k ≤ c * e + p e := by exact_mod_cast h₁
      rw [mul_sub, hθ]
      linarith
    · refine Or.inr (Or.inr (Or.inr ⟨hR, hkR, le_of_mul_le_mul_left ?_ hdR⟩))
      have : 11 * ((d : ℝ) * k) ≤ 11 * (c * e) + d * Anchors.receiverDeficitNumerator e := by
        exact_mod_cast h₁
      have hdist : (d : ℝ) * (11 * ((k : ℝ) - c / d * e)) = 11 * ((d : ℝ) * k) - 11 * (c * e) := by
        rw [← hθ]
        ring
      rw [hdist]
      linarith
  · refine Or.inl (hfit ?_)
    have h₁ := Nat.mul_le_mul_left d hk
    have h₂ := Nat.mul_le_mul_right e hc
    have h₃ := Nat.mul_le_mul_left (5 * d) (show 64 ≤ e by omega)
    nlinarith

/-- A guarded height bounds every lower height. -/
theorem G22Guarded.mono {e : ℕ} {C C' : ℝ} (h : G22Guarded e C') (hC : C ≤ C') :
    G22Guarded e C := by
  rcases h with ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩
  · exact Or.inl ⟨he, hC.trans h⟩
  · exact Or.inr (Or.inl ⟨he, hC.trans h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨he, hC.trans h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨he, hC.trans h⟩))

/-- A filled tail of deficit `p/d < 1/2` starts lower at a larger scale. -/
private theorem filledHeight_le {p d : ℕ} {a₀ a : ℝ} (hd : 0 < d) (hpd : 2 * p < d)
    (ha : a₀ ≤ a) :
    quarterBudget a - (2 - (p : ℝ) / d) * a ≤ 1 / 4 - (7 / 4 - (p : ℝ) / d) * a₀ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (p : ℝ) / d ≤ 7 / 4 := by
    rw [div_le_iff₀ hdR]
    have : (2 * p : ℝ) < d := by exact_mod_cast hpd
    linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr)
  unfold quarterBudget
  linarith

/-- **Paired cap without receivers.** Checked band cases at the cap `c/d`, with guarded
whole-phase tails at the orders of `E` and guarded filled tails at the orders of `F`, bound
the paired window masses on `[η, (1 + a)/8]`. -/
private theorem windowMass_le_filledBand {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a₀ a t : ℝ} {c d : ℕ} {E F : Finset ℕ} {p : ℕ → ℕ}
    (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n) (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (ht : 0 ≤ t) (htH : t ≤ quarterBudget a / 2) (hd : 0 < d) (hc : 69 * d ≤ 256 * c)
    (hband : BandCases c d E F ∅ p) (hpq : ∀ e ∈ F, 2 * p e < d)
    (hE : ∀ e ∈ E, G22Guarded e (1 / 4 - 3 * a₀ / 4))
    (hF : ∀ e ∈ F, G22Guarded e (1 / 4 - (7 / 4 - p e / d) * a₀))
    (hguard : G22Guards U S) :
    windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * (c / d) :=
  Row19.windowMass_pair_le_of_filled (m := 2) (q := fun _ => d) hP (by linarith) h4620
    (by norm_num) ht (by linarith) (by unfold quarterBudget at htH ⊢; push_cast; linarith) hpq
    (fun e k _ hpair _ => by
      rcases pairCases_of_band hd hc hband hpair with h | h | h | ⟨hR, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd hR (Finset.notMem_empty e))
    (fun e he htail => hguard e (quarterBudget a - a)
      ((hE e he).mono (by unfold quarterBudget; linarith))
      (Row19.labelTail_mono htail (by ring_nf; rfl)))
    (fun e he htail => hguard e (quarterBudget a - (2 - p e / d) * a)
      ((hF e he).mono (filledHeight_le hd (hpq e he) ha))
      (Row19.labelTail_mono htail (by ring_nf; rfl)))

/-- **Paired cap with receivers.** As `windowMass_le_filledBand`, with receiver orders 39 and
51 under an excess, on minimum scales `1/50` to `1/40`. -/
private theorem windowMass_le_receiverBand {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a₀ a s t : ℝ} {c d : ℕ} {E F R : Finset ℕ} {p : ℕ → ℕ}
    (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n) (ha₀ : 1 / 50 ≤ a₀)
    (ha : a₀ ≤ a) (ha' : a ≤ 1 / 40) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (htη : quarterBudget a - s ≤ t) (htH : t ≤ quarterBudget a / 2) (hd : 0 < d)
    (hc : 69 * d ≤ 256 * c) (hband : BandCases c d E F R p) (hR : R ⊆ {39, 51})
    (hpq : ∀ e ∈ F, 2 * p e < d) (hE : ∀ e ∈ E, G22Guarded e (1 / 4 - 3 * a₀ / 4))
    (hF : ∀ e ∈ F, G22Guarded e (1 / 4 - (7 / 4 - p e / d) * a₀))
    (hguard : G22Guards U S) (hexcess : bound s < P s) :
    windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * (c / d) :=
  windowMass_pair_le_of_receivers (q := fun _ => d) hP h4620 (by linarith) ha' hs hs' htη htH hpq
    (fun e k hpair => by
      rcases pairCases_of_band hd hc hband hpair with h | h | h | ⟨he, hk, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · refine Or.inr (Or.inr (Or.inr ⟨?_, hk, h⟩))
        simpa using hR he)
    (fun e he htail => hguard e (quarterBudget a - a)
      ((hE e he).mono (by unfold quarterBudget; linarith)) htail)
    (fun e he htail => hguard e (quarterBudget a - (2 - p e / d) * a)
      ((hF e he).mono (filledHeight_le hd (hpq e he) ha)) htail)
    hexcess

/-- **The strip.** Under the guards, the window mass is at most `a/16` up to
`η = (1 + a)/4 - s`. -/
private theorem windowMass_le_g22Strip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 200 ≤ a) (ha' : a ≤ 1 / 40) (hs : 41 / 180 ≤ s) (ht : 0 ≤ t)
    (htη : t ≤ quarterBudget a - s) (hguard : G22Guards U S) : windowMass P a t ≤ a / 16 := by
  unfold quarterBudget at htη
  have h := Row19.windowMass_pair_le_of_guards (m := 7) (C := 1 / 8) (E := {8, 9, 13, 31}) hP
    (by linarith) h4620 (by norm_num) ht le_rfl (by push_cast; linarith)
    (fun e k _ hpair heven => by
      obtain ⟨n, hd, hen, rest⟩ := hpair
      have hpair' : HalfWordPair e 7 420 k :=
        ⟨n, (by norm_num : 420 ∣ 4620).trans hd, hen, rest⟩
      rcases Row19.stripPair_cases hpair' (heven rfl) with h | ⟨h, hE⟩
      · left
        have : (8 * k : ℝ) ≤ e := by exact_mod_cast h
        linarith
      · right
        have : (8 * k : ℝ) ≤ e + 8 := by exact_mod_cast h
        refine ⟨by linarith, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hE ⊢
        rcases hE with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd ((by norm_num : 11 ∣ 4620).trans hd) hen
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl)))
    (fun e he htail => hguard e _ (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨by decide, by linarith⟩
      · exact Or.inl ⟨by decide, by linarith⟩
      · exact Or.inl ⟨by decide, by linarith⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by decide, by linarith⟩))) htail)
  linarith

/-- **Envelope.** Under the guards, the strip and a paired cap `θ` on `[η, (1 + a)/8]` bound
the profile by the phase integral envelope and the fourfold fee. -/
private theorem profile_le_envelope {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s θ : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 200 ≤ a) (ha' : a ≤ 1 / 40) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hguard : G22Guards U S)
    (hpair : ∀ t ∈ Icc (quarterBudget a - s) (quarterBudget a / 2),
      windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * θ) :
    P s ≤ max 0 (quarterBudget a - s - a) / 16 + θ * (s - quarterBudget a / 2) + 7 * a / 32 := by
  have ha₀ : 0 < a := by linarith
  have h420 : ∀ᶠ n in U, 420 ∣ n := h4620.mono fun _ h => (by norm_num : 420 ∣ 4620).trans h
  have hfee := Row19.standingProfile_fourfoldPhaseFee hP ha₀ (by linarith) h420 (by linarith)
  have hint := Row19.integral_le_envelope hP ha₀ (by linarith) (by linarith) (by linarith)
    (fun t ht => windowMass_le_g22Strip hP h4620 ha ha' hs (ha₀.le.trans ht.1) ht.2 hguard)
    hpair
  linarith

/-- **Band 1.** On minimum scales `1/200` to `203/20000` under the guards, the paired
cap `8/27` bounds the profile by the row bound. -/
private theorem profile_le_band₁ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 200 ≤ a) (ha' : a ≤ 203 / 20000) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hguard : G22Guards U S) : P s ≤ bound s := by
  have h := profile_le_envelope (θ := 8 / 27) hP h4620 (by linarith) (by linarith) hs hs' hguard
    fun t ht => by
      have h := windowMass_le_filledBand (c := 8) (d := 27) (E := {8}) (F := {9, 13, 19, 23})
        (p := fun e => 27 * g22Rank e - 8 * e) hP h4620 (by norm_num : (0 : ℝ) < 1 / 200) ha
        (by unfold quarterBudget at ht; linarith [ht.1]) ht.2 (by norm_num) (by norm_num)
        (by unfold BandCases; decide +kernel) (by decide)
        (fun e he => by fin_cases he; norm_num [G22Guarded])
        (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard
      push_cast at h
      exact h
  unfold bound
  unfold quarterBudget at h
  rcases le_total 0 ((1 + a) / 4 - s - a) with hm | hm
  · rw [max_eq_right hm] at h
    linarith
  · rw [max_eq_left hm] at h
    linarith

/-- **Band 2.** On minimum scales `203/20000` to `3/250` under the guards, the paired
cap `117/400` bounds the profile by the row bound. -/
private theorem profile_le_band₂ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 203 / 20000 ≤ a) (ha' : a ≤ 3 / 250) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hguard : G22Guards U S) : P s ≤ bound s := by
  have h := profile_le_envelope (θ := 117 / 400) hP h4620 (by linarith) (by linarith) hs hs' hguard
    fun t ht => by
      have h := windowMass_le_filledBand (c := 117) (d := 400) (E := {8})
        (F := {9, 13, 17, 19, 23, 27})
        (p := fun e => 400 * g22Rank e - 117 * e) hP h4620 (by norm_num : (0 : ℝ) < 203 / 20000) ha
        (by unfold quarterBudget at ht; linarith [ht.1]) ht.2 (by norm_num) (by norm_num)
        (by unfold BandCases; decide +kernel) (by decide)
        (fun e he => by fin_cases he; norm_num [G22Guarded])
        (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard
      push_cast at h
      exact h
  unfold bound
  unfold quarterBudget at h
  rcases le_total 0 ((1 + a) / 4 - s - a) with hm | hm
  · rw [max_eq_right hm] at h
    linarith
  · rw [max_eq_left hm] at h
    linarith

/-- **Band 3.** On minimum scales `3/250` to `7/400` under the guards, the paired
cap `2/7` bounds the profile by the row bound. -/
private theorem profile_le_band₃ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 3 / 250 ≤ a) (ha' : a ≤ 7 / 400) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hguard : G22Guards U S) : P s ≤ bound s := by
  have h := profile_le_envelope (θ := 2 / 7) hP h4620 (by linarith) (by linarith) hs hs' hguard
    fun t ht => by
      have h := windowMass_le_filledBand (c := 2) (d := 7) (E := {8, 19})
        (F := {9, 13, 17, 23, 27, 31})
        (p := fun e => 7 * g22Rank e - 2 * e) hP h4620 (by norm_num : (0 : ℝ) < 3 / 250) ha
        (by unfold quarterBudget at ht; linarith [ht.1]) ht.2 (by norm_num) (by norm_num)
        (by unfold BandCases; decide +kernel) (by decide)
        (fun e he => by fin_cases he <;> norm_num [G22Guarded])
        (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard
      push_cast at h
      exact h
  unfold bound
  unfold quarterBudget at h
  rcases le_total 0 ((1 + a) / 4 - s - a) with hm | hm
  · rw [max_eq_right hm] at h
    linarith
  · rw [max_eq_left hm] at h
    linarith

/-- **Band 4.** On minimum scales `7/400` to `1/50` under the guards, the paired
cap `11/39` bounds the profile by the row bound. -/
private theorem profile_le_band₄ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 7 / 400 ≤ a) (ha' : a ≤ 1 / 50) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hguard : G22Guards U S) : P s ≤ bound s := by
  have h := profile_le_envelope (θ := 11 / 39) hP h4620 (by linarith) (by linarith) hs hs' hguard
    fun t ht => by
      have h := windowMass_le_filledBand (c := 11) (d := 39) (E := {8, 19, 23})
        (F := {9, 13, 17, 27, 31})
        (p := fun e => 39 * g22Rank e - 11 * e) hP h4620 (by norm_num : (0 : ℝ) < 7 / 400) ha
        (by unfold quarterBudget at ht; linarith [ht.1]) ht.2 (by norm_num) (by norm_num)
        (by unfold BandCases; decide +kernel) (by decide)
        (fun e he => by fin_cases he <;> norm_num [G22Guarded])
        (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard
      push_cast at h
      exact h
  unfold bound
  unfold quarterBudget at h
  rcases le_total 0 ((1 + a) / 4 - s - a) with hm | hm
  · rw [max_eq_right hm] at h
    linarith
  · rw [max_eq_left hm] at h
    linarith

/-- **Band 5.** On minimum scales `1/50` to `1/45` under the guards, the paired
cap `7/25` with receivers at orders 39 excludes an excess over the row bound. -/
private theorem profile_le_band₅ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 50 ≤ a) (ha' : a ≤ 1 / 45) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hguard : G22Guards U S) (hexcess : bound s < P s) : False := by
  have h := profile_le_envelope (θ := 7 / 25) hP h4620 (by linarith) (by linarith) hs hs' hguard
    fun t ht => by
      have h := windowMass_le_receiverBand (c := 7) (d := 25) (E := {8, 19, 23})
        (F := {9, 13, 17, 27, 31}) (R := {39}) (p := fun e => 25 * g22Rank e - 7 * e) hP h4620
        (by norm_num : (1 : ℝ) / 50 ≤ 1 / 50) ha (by linarith) hs hs' ht.1 ht.2 (by norm_num)
        (by norm_num) (by unfold BandCases; decide +kernel) (by decide) (by decide)
        (fun e he => by fin_cases he <;> norm_num [G22Guarded])
        (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard hexcess
      push_cast at h
      exact h
  unfold bound at hexcess
  unfold quarterBudget at h
  rcases le_total 0 ((1 + a) / 4 - s - a) with hm | hm
  · rw [max_eq_right hm] at h
    linarith
  · rw [max_eq_left hm] at h
    linarith

/-- **Band 6.** On minimum scales `1/45` to `1/40` under the guards, the paired
cap `3/11` with receivers at orders 39 and 51 excludes an excess over the row bound. -/
private theorem profile_le_band₆ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 45 ≤ a) (ha' : a ≤ 1 / 40) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hguard : G22Guards U S) (hexcess : bound s < P s) : False := by
  have h := profile_le_envelope (θ := 3 / 11) hP h4620 (by linarith) (by linarith) hs hs' hguard
    fun t ht => by
      have h := windowMass_le_receiverBand (c := 3) (d := 11) (E := {8, 9, 19, 23, 27, 31})
        (F := {13, 17, 18, 25, 29, 43, 47}) (R := {39, 51})
        (p := fun e => 11 * g22Rank e - 3 * e) hP h4620
        (by norm_num : (1 : ℝ) / 50 ≤ 1 / 45) ha (by linarith) hs hs' ht.1 ht.2 (by norm_num)
        (by norm_num) (by unfold BandCases; decide +kernel) (by decide) (by decide)
        (fun e he => by fin_cases he <;> norm_num [G22Guarded])
        (fun e he => by fin_cases he <;> norm_num [G22Guarded, g22Rank]) hguard hexcess
      push_cast at h
      exact h
  unfold bound at hexcess
  unfold quarterBudget at h
  rcases le_total 0 ((1 + a) / 4 - s - a) with hm | hm
  · rw [max_eq_right hm] at h
    linarith
  · rw [max_eq_left hm] at h
    linarith

/-- **Row 25 on minima from `1/200` to `1/40`** (`G22`), the field `g22E` of
`Row25.Inputs`: on multiples of `4620`. -/
theorem scaled_g22E {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    ScaledPrefixBound 4620 s (bound s) (1 / 200) (1 / 40) := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hS _ ha ha' hexcess => ?_
  have h4620 : ∀ᶠ n in U, 4620 ∣ n := hS.mono fun _ h => h.1
  have hguard : G22Guards U S := fun e C he htail =>
    (not_le.mpr hexcess) (profile_le_bound_of_g22Tail hP h4620 ha ha' hs hs' he htail)
  rcases le_total a (203 / 20000) with h₁ | h₁
  · exact (not_le.mpr hexcess) (profile_le_band₁ hP h4620 ha h₁ hs hs' hguard)
  rcases le_total a (3 / 250) with h₂ | h₂
  · exact (not_le.mpr hexcess) (profile_le_band₂ hP h4620 h₁ h₂ hs hs' hguard)
  rcases le_total a (7 / 400) with h₃ | h₃
  · exact (not_le.mpr hexcess) (profile_le_band₃ hP h4620 h₂ h₃ hs hs' hguard)
  rcases le_total a (1 / 50) with h₄ | h₄
  · exact (not_le.mpr hexcess) (profile_le_band₄ hP h4620 h₃ h₄ hs hs' hguard)
  rcases le_total a (1 / 45) with h₅ | h₅
  · exact profile_le_band₅ hP h4620 h₄ h₅ hs hs' hguard hexcess
  · exact profile_le_band₆ hP h4620 h₅ ha' hs hs' hguard hexcess

end Erdos361.Row25
