module

public import Erdos361.UpperBound.Rows.Row25.Assembly
public import Erdos361.UpperBound.Rows.Row25.ShallowPairs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Erdos361.Certificates.Row25Conductor.Data
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.Deletion
import Erdos361.UpperBound.Rows.Row19.PrimeRanks
import Erdos361.UpperBound.Rows.Row19.Small
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Rows.Row19.TopFeeLimit
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 25 at minimum scales through `1/200`

Apply the row-19 estimates on multiples of `4620`. The phase integral splits at
`η = (1 + a)/4 - s`. The initial strip carries at most `1/16` beyond the scale, and reflection
pairs the rest under the caps `8/27` on `[η, 19/200]`, `7/23` on `[19/200, 1/10]` and `6/19`
on `[1/10, (1 + a)/8]`. Exceptional quotient orders are guarded by conductor comparisons: 8, 9
and 13 through tail height `1/4`, and 19, 23 and 31 through `1/5`. Orders 19 and 23 of the
paired caps use the half-full shorter fiber, whose tail starts at `2t - a ≤ 1/5`. With the
fourfold fee `7a/32` the row bound has room `1/4000`; at scale zero, deletion passes to a
positive scale below it. -/

@[expose] public section

open Filter MeasureTheory Set

namespace Erdos361.Row25

/-- **Guard corners.** At a guarded order with a checked corner list for heights through
`d₁`, the conductor bound lies below `e` times the row bound on `[41/180, 47/200]`. -/
private theorem conductor_le_bound {e k : ℕ} {D₁ : Certificates.NQ} {d₁ : ℚ}
    (hD₁ : D₁.val = d₁) (he : e ∈ Row19.lowGuards)
    (hcheck : Certificates.Row25Conductor.cornersOK e ⟨41, 179⟩ ⟨47, 199⟩ D₁ = true)
    (hk : k ≤ Row19.conductorTop e) {s D : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hD : 0 ≤ D) (hD' : D ≤ d₁) :
    max (s - D / 2) (D / 2) + k * s - (1 - D) * Row19.conductorRank e k ≤ e * bound s := by
  have hcases := he
  simp only [Row19.lowGuards, Finset.mem_insert, Finset.mem_singleton] at hcases
  have htop : Certificates.T4Conductor.top e = Row19.conductorTop e := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have he2 : 2 ≤ e := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hk' := List.all_eq_true.mp hcheck k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at hk'
  obtain ⟨⟨⟨c00, c01⟩, c10⟩, c11⟩ := hk'
  have v00 := Certificates.Row25Conductor.cornerOK_sound c00
  have v01 := Certificates.Row25Conductor.cornerOK_sound c01
  have v10 := Certificates.Row25Conductor.cornerOK_sound c10
  have v11 := Certificates.Row25Conductor.cornerOK_sound c11
  generalize hq : (Certificates.T4Conductor.rankQ e k).val = q at v00 v01 v10 v11
  have hrank : Row19.conductorRank e k = (q : ℝ) := by
    rw [← hq, Row19.conductorRank, Certificates.T4Conductor.rankQ_val e k he2]
    split_ifs <;> simp [primeConductorRankBound]
  rw [hD₁] at v01 v11
  norm_num [Certificates.NQ.val, Certificates.NQ.den, Certificates.NQ.ofNat] at v00 v01 v10 v11
  have cast {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h
  rw [hrank]
  unfold bound
  have hb₁ := Row19.le_of_corners (α := 1 + k - 3 * e / 13) (β := (q : ℝ) - 1 / 2)
    (γ := q - e / 52) hs hs' hD hD'
    (by have := cast (show (1 + k - 3 * e / 13) * (41 / 180 : ℚ) + (q - 1 / 2) * 0 ≤
          q - e / 52 by linarith [v00.1]); push_cast at this; linarith)
    (by have := cast (show (1 + k - 3 * e / 13) * (41 / 180 : ℚ) + (q - 1 / 2) * d₁ ≤
          q - e / 52 by linarith [v01.1]); push_cast at this; linarith)
    (by have := cast (show (1 + k - 3 * e / 13) * (47 / 200 : ℚ) + (q - 1 / 2) * 0 ≤
          q - e / 52 by linarith [v10.1]); push_cast at this; linarith)
    (by have := cast (show (1 + k - 3 * e / 13) * (47 / 200 : ℚ) + (q - 1 / 2) * d₁ ≤
          q - e / 52 by linarith [v11.1]); push_cast at this; linarith)
  have hb₂ := Row19.le_of_corners (α := k - 3 * e / 13) (β := (q : ℝ) + 1 / 2)
    (γ := q - e / 52) hs hs' hD hD'
    (by have := cast (show (k - 3 * e / 13) * (41 / 180 : ℚ) + (q + 1 / 2) * 0 ≤
          q - e / 52 by linarith [v00.2]); push_cast at this; linarith)
    (by have := cast (show (k - 3 * e / 13) * (41 / 180 : ℚ) + (q + 1 / 2) * d₁ ≤
          q - e / 52 by linarith [v01.2]); push_cast at this; linarith)
    (by have := cast (show (k - 3 * e / 13) * (47 / 200 : ℚ) + (q + 1 / 2) * 0 ≤
          q - e / 52 by linarith [v10.2]); push_cast at this; linarith)
    (by have := cast (show (k - 3 * e / 13) * (47 / 200 : ℚ) + (q + 1 / 2) * d₁ ≤
          q - e / 52 by linarith [v11.2]); push_cast at this; linarith)
  rcases le_total (s - D / 2) (D / 2) with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

/-- **Guards** (`Row25Conductor`). A zero-label tail at order 8, 9 or 13 from height at most
`1/4`, or at order 19, 23 or 31 from height at most `1/5`, caps the profile at `s` by the row
bound. -/
theorem profile_le_bound_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (he : (e ∈ ({8, 9, 13} : Finset ℕ) ∧ C ≤ 1 / 4) ∨ (e ∈ ({19, 23, 31} : Finset ℕ) ∧ C ≤ 1 / 5))
    (htail : LabelTail U S e 0 C) : P s ≤ bound s := by
  have h420 : ∀ᶠ n in U, 420 ∣ n := h4620.mono fun _ h => (by norm_num : 420 ∣ 4620).trans h
  have hguard : e ∈ Row19.lowGuards := by
    rcases he with ⟨he, -⟩ | ⟨he, -⟩ <;>
      simp only [Row19.lowGuards, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;> omega
  have hC : max 0 C ≤ 1 / 4 :=
    max_le (by norm_num) (by rcases he with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith)
  obtain ⟨D, k, hD, hDC, hk, hbound⟩ := Row19.profile_le_of_conductor (s := s) hP h420
    (Row19.conductorOrder_of_mem hguard) (by linarith) (le_max_left 0 C) (by linarith)
    (Row19.labelTail_mono htail (le_max_right 0 C))
  have he0 : (0 : ℝ) < e := by
    have h : 0 < e := by
      simp only [Row19.lowGuards, Finset.mem_insert, Finset.mem_singleton] at hguard
      omega
    exact_mod_cast h
  obtain ⟨h₁, h₂⟩ := Certificates.Row25Conductor.corners_ok
  have hle : max (s - D / 2) (D / 2) + k * s - (1 - D) * Row19.conductorRank e k ≤
      e * bound s := by
    rcases he with ⟨he, hCe⟩ | ⟨he, hCe⟩
    · refine conductor_le_bound (D₁ := ⟨1, 3⟩) (d₁ := 1 / 4)
        (by norm_num [Certificates.NQ.val, Certificates.NQ.den]) hguard
        (List.all_eq_true.mp h₁ e (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> simp)) hk hs hs' hD ?_
      have := hDC.trans (max_le (by norm_num) hCe)
      push_cast
      exact this
    · refine conductor_le_bound (D₁ := ⟨1, 4⟩) (d₁ := 1 / 5)
        (by norm_num [Certificates.NQ.val, Certificates.NQ.den]) hguard
        (List.all_eq_true.mp h₂ e (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> simp)) hk hs hs' hD ?_
      have := hDC.trans (max_le (by norm_num) hCe)
      push_cast
      exact this
  exact le_of_mul_le_mul_left (hbound.trans hle) he0

/-- An allowed pair on multiples of `4620` is one on multiples of `420`, at an order not
dividing `4620`. -/
private theorem halfWordPair_420 {e m k : ℕ} (h : Row19.HalfWordPair e m 4620 k) :
    Row19.HalfWordPair e m 420 k ∧ ¬ e ∣ 4620 := by
  obtain ⟨n, hd, hen, rest⟩ := h
  exact ⟨⟨n, (by norm_num : 420 ∣ 4620).trans hd, hen, rest⟩, fun h' => hen (h'.trans hd)⟩

/-- **Paired orders, cap `8/27`.** On multiples of `4620`, an allowed pair fits the cap
except at orders 8, 9 and 13 with less than one fiber of holes, and at orders 19 and 23 within
half a label period of the cap. -/
private theorem pairCases_eight {e k : ℕ} (h : Row19.HalfWordPair e 2 4620 k) :
    27 * k ≤ 8 * e ∨ (27 * k ≤ 8 * e + 27 ∧ e ∈ ({8, 9, 13} : Finset ℕ)) ∨
      (54 * k ≤ 16 * e + 27 ∧ e ∈ ({19, 23} : Finset ℕ)) := by
  obtain ⟨h420, h4620⟩ := halfWordPair_420 h
  obtain ⟨n, hd, hen, hk2, hb⟩ := h420.bound
  have hf := Row19.one_le_fixedPointCorrection (e := e) hd
  by_cases he : 27 ≤ e
  · left
    omega
  by_cases h16 : e = 16
  · subst h16
    rcases (by omega : k ≤ 4 ∨ k = 5) with hk | rfl
    · left
      omega
    · exact absurd h420 Row19.not_halfWordPair_sixteen
  interval_cases e <;>
    first
    | (exfalso; apply h4620; decide)
    | (left; omega)
    | (right; left; constructor <;> first | omega | decide)
    | (right; right; constructor <;> first | omega | decide)

/-- **Paired orders, cap `7/23`.** As `pairCases_eight`, with order 19 alone within half a
label period of the cap. -/
private theorem pairCases_seven {e k : ℕ} (h : Row19.HalfWordPair e 2 4620 k) :
    23 * k ≤ 7 * e ∨ (23 * k ≤ 7 * e + 23 ∧ e ∈ ({8, 9, 13} : Finset ℕ)) ∨
      (46 * k ≤ 14 * e + 23 ∧ e ∈ ({19} : Finset ℕ)) := by
  obtain ⟨h420, h4620⟩ := halfWordPair_420 h
  obtain ⟨n, hd, hen, hk2, hb⟩ := h420.bound
  have hf := Row19.one_le_fixedPointCorrection (e := e) hd
  by_cases he : 23 ≤ e
  · left
    omega
  by_cases h16 : e = 16
  · subst h16
    rcases (by omega : k ≤ 4 ∨ k = 5) with hk | rfl
    · left
      omega
    · exact absurd h420 Row19.not_halfWordPair_sixteen
  interval_cases e <;>
    first
    | (exfalso; apply h4620; decide)
    | (left; omega)
    | (right; left; constructor <;> first | omega | decide)
    | (right; right; constructor <;> first | omega | decide)

/-- **Paired orders, cap `6/19`.** On multiples of `4620`, an allowed pair fits the cap
except at orders 8 and 9 with less than one fiber of holes. -/
private theorem pairCases_six {e k : ℕ} (h : Row19.HalfWordPair e 2 4620 k) :
    19 * k ≤ 6 * e ∨ (19 * k ≤ 6 * e + 19 ∧ e ∈ ({8, 9} : Finset ℕ)) := by
  obtain ⟨h420, h4620⟩ := halfWordPair_420 h
  obtain ⟨n, hd, hen, hk2, hb⟩ := h420.bound
  have hf := Row19.one_le_fixedPointCorrection (e := e) hd
  by_cases he : 19 ≤ e
  · left
    omega
  by_cases h16 : e = 16
  · subst h16
    rcases (by omega : k ≤ 4 ∨ k = 5) with hk | rfl
    · left
      omega
    · exact absurd h420 Row19.not_halfWordPair_sixteen
  interval_cases e <;>
    first
    | (exfalso; apply h4620; decide)
    | (left; omega)
    | (right; constructor <;> first | omega | decide)

/-- The guards of the shallow range: a zero-label tail at order 8, 9 or 13 from height at most
`1/4`, or at order 19, 23 or 31 from height at most `1/5`, is impossible. -/
def ShallowGuards (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  ∀ (e : ℕ) (C : ℝ), (e ∈ ({8, 9, 13} : Finset ℕ) ∧ C ≤ 1 / 4) ∨
    (e ∈ ({19, 23, 31} : Finset ℕ) ∧ C ≤ 1 / 5) → LabelTail U S e 0 C → False

/-- **The strip.** Under the guards, the window mass is at most `a/16` up to
`η = (1 + a)/4 - s`. -/
theorem windowMass_le_strip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n) (ha : 0 < a)
    (ha' : a ≤ 1 / 200) (hs : 41 / 180 ≤ s) (ht : 0 ≤ t) (htη : t ≤ (1 + a) / 4 - s)
    (hguard : ShallowGuards U S) : windowMass P a t ≤ a / 16 := by
  have h := Row19.windowMass_pair_le_of_guards (m := 7) (C := 1 / 8) (E := {8, 9, 13, 31}) hP ha
    h4620 (by norm_num) ht le_rfl (by push_cast; linarith)
    (fun e k _ hpair heven => by
      obtain ⟨hpair', h4620'⟩ := halfWordPair_420 hpair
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
        · exact absurd (by norm_num) h4620'
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl)))
    (fun e he htail => hguard e _ (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨by decide, by linarith⟩
      · exact Or.inl ⟨by decide, by linarith⟩
      · exact Or.inl ⟨by decide, by linarith⟩
      · exact Or.inr ⟨by decide, by linarith⟩) htail)
  linarith

/-- **Paired cap `8/27`.** Under the guards, the window masses at `t` and `(1 + a)/4 - t` are
at most `8a/27` together for `t ≤ 19/200`. -/
theorem windowMass_le_paired_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) (ha' : a ≤ 1 / 200) (ht : 0 ≤ t) (ht' : t ≤ 19 / 200)
    (hguard : ShallowGuards U S) :
    windowMass P a t + windowMass P a ((1 + a) / 4 - t) ≤ a * (8 / 27) :=
  windowMass_pair_le_of_halves (m := 2) (E := {8, 9, 13}) (G := {19, 23}) hP ha h4620
    (by norm_num) ht (by linarith) (by push_cast; linarith)
    (fun e k _ hpair _ => by
      rcases pairCases_eight hpair with h | ⟨h, hE⟩ | ⟨h, hG⟩
      · left
        have : (27 * k : ℝ) ≤ 8 * e := by exact_mod_cast h
        linarith
      · right
        left
        have : (27 * k : ℝ) ≤ 8 * e + 27 := by exact_mod_cast h
        exact ⟨by linarith, hE⟩
      · right
        right
        have : (54 * k : ℝ) ≤ 16 * e + 27 := by exact_mod_cast h
        exact ⟨by linarith, hG⟩)
    (fun e he htail => hguard e _ (Or.inl ⟨he, by linarith⟩) htail)
    (fun e he htail => hguard e _ (Or.inr ⟨by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
      omega, by linarith⟩) htail)

/-- **Paired cap `7/23`.** Under the guards, the window masses at `t` and `(1 + a)/4 - t` are
at most `7a/23` together for `t ≤ 1/10`. -/
theorem windowMass_le_paired_seven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) (ha' : a ≤ 1 / 200) (ht : 0 ≤ t) (ht' : t ≤ 1 / 10)
    (hguard : ShallowGuards U S) :
    windowMass P a t + windowMass P a ((1 + a) / 4 - t) ≤ a * (7 / 23) :=
  windowMass_pair_le_of_halves (m := 2) (E := {8, 9, 13}) (G := {19}) hP ha h4620
    (by norm_num) ht (by linarith) (by push_cast; linarith)
    (fun e k _ hpair _ => by
      rcases pairCases_seven hpair with h | ⟨h, hE⟩ | ⟨h, hG⟩
      · left
        have : (23 * k : ℝ) ≤ 7 * e := by exact_mod_cast h
        linarith
      · right
        left
        have : (23 * k : ℝ) ≤ 7 * e + 23 := by exact_mod_cast h
        exact ⟨by linarith, hE⟩
      · right
        right
        have : (46 * k : ℝ) ≤ 14 * e + 23 := by exact_mod_cast h
        exact ⟨by linarith, hG⟩)
    (fun e he htail => hguard e _ (Or.inl ⟨he, by linarith⟩) htail)
    (fun e he htail => hguard e _ (Or.inr ⟨by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
      omega, by linarith⟩) htail)

/-- **Paired cap `6/19`.** Under the guards, the window masses at `t` and `(1 + a)/4 - t` are
at most `6a/19` together for `t ≤ (1 + a)/8`. -/
theorem windowMass_le_paired_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) (ht : 0 ≤ t) (ht' : t ≤ (1 + a) / 8) (hguard : ShallowGuards U S) :
    windowMass P a t + windowMass P a ((1 + a) / 4 - t) ≤ a * (6 / 19) :=
  Row19.windowMass_pair_le_of_guards (m := 2) (E := {8, 9}) hP ha h4620 (by norm_num) ht
    (by linarith) (by push_cast; linarith)
    (fun e k _ hpair _ => by
      rcases pairCases_six hpair with h | ⟨h, hE⟩
      · left
        have : (19 * k : ℝ) ≤ 6 * e := by exact_mod_cast h
        linarith
      · right
        have : (19 * k : ℝ) ≤ 6 * e + 19 := by exact_mod_cast h
        exact ⟨by linarith, hE⟩)
    (fun e he htail => hguard e _ (Or.inl ⟨by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
      omega, by linarith⟩) htail)

/-- **Phase integral.** With the window mass at most `a/16` on the initial strip `[a, η]` and
the paired window masses under the three caps, the phase integral at `s` lies below the strip
and paired-cap envelope. -/
private theorem integral_le_envelope {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (haη : a ≤ (1 + a) / 4 - s) (hη : (1 + a) / 4 - s ≤ 19 / 200) (hQ : 1 / 10 ≤ (1 + a) / 8)
    (hstrip : ∀ t ∈ Icc a ((1 + a) / 4 - s), windowMass P a t ≤ a / 16)
    (hpair₁ : ∀ t ∈ Icc ((1 + a) / 4 - s) (19 / 200),
      windowMass P a t + windowMass P a ((1 + a) / 4 - t) ≤ a * (8 / 27))
    (hpair₂ : ∀ t ∈ Icc (19 / 200) (1 / 10),
      windowMass P a t + windowMass P a ((1 + a) / 4 - t) ≤ a * (7 / 23))
    (hpair₃ : ∀ t ∈ Icc (1 / 10) ((1 + a) / 8),
      windowMass P a t + windowMass P a ((1 + a) / 4 - t) ≤ a * (6 / 19)) :
    (∫ t in 0..s, windowMass P a t / a) ≤ ((1 + a) / 4 - s - a) * (1 / 16) +
      (19 / 200 - ((1 + a) / 4 - s)) * (8 / 27) + (1 / 10 - 19 / 200) * (7 / 23) +
        ((1 + a) / 8 - 1 / 10) * (6 / 19) := by
  let g (t : ℝ) := windowMass P a t / a
  have hwindow := Shared.windowMassBounds U S P (fun n => leastPositive (S n)) a hP.toIsProfile
    (leastPositive_actualPeriod hP ha)
  have hg : Monotone g := fun _ _ h => div_le_div_of_nonneg_right (hwindow.1 h) ha.le
  have hgQ : Antitone fun t => g ((1 + a) / 4 - t) := fun _ _ h => hg (sub_le_sub_left h _)
  have hgi {x y : ℝ} : IntervalIntegrable g volume x y := hg.intervalIntegrable
  have hhi {x y : ℝ} :
      IntervalIntegrable (fun t => g t + g ((1 + a) / 4 - t)) volume x y :=
    hgi.add hgQ.intervalIntegrable
  have hci {c x y : ℝ} : IntervalIntegrable (fun _ => c) volume x y := intervalIntegrable_const
  have hzero (t : ℝ) (ht : t ≤ a) : g t = 0 := by
    have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    simp only [g, windowMass, hz t ht, hz (t - a) (by linarith), sub_zero, zero_div]
  have h₀ := intervalIntegral.integral_mono_on ha.le hgi hci fun t ht => (hzero t ht.2).le
  have h₁ := intervalIntegral.integral_mono_on haη hgi hci fun t ht => by
    have h := hstrip t ht
    show windowMass P a t / a ≤ 1 / 16
    rw [div_le_iff₀ ha]
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at h₀
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  have hcap {lo hi θ : ℝ} (hlh : lo ≤ hi) (h : ∀ t ∈ Icc lo hi,
      windowMass P a t + windowMass P a ((1 + a) / 4 - t) ≤ a * θ) :
      (∫ t in lo..hi, g t + g ((1 + a) / 4 - t)) ≤ (hi - lo) * θ := by
    have hle := intervalIntegral.integral_mono_on hlh hhi hci fun t ht => by
      have h' := h t ht
      show windowMass P a t / a + windowMass P a ((1 + a) / 4 - t) / a ≤ θ
      rw [← add_div, div_le_iff₀ ha]
      linarith
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hp₁ := hcap hη hpair₁
  have hp₂ := hcap (by norm_num) hpair₂
  have hp₃ := hcap hQ hpair₃
  have hreflect : (∫ t in ((1 + a) / 4 - s)..((1 + a) / 8), g ((1 + a) / 4 - t)) =
      ∫ t in ((1 + a) / 8)..s, g t := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => g t), sub_sub_cancel,
      show (1 + a) / 4 - (1 + a) / 8 = (1 + a) / 8 by ring]
  have hsplit : (∫ t in ((1 + a) / 4 - s)..((1 + a) / 8), g t + g ((1 + a) / 4 - t)) =
      (∫ t in ((1 + a) / 4 - s)..(19 / 200), g t + g ((1 + a) / 4 - t)) +
        (∫ t in (19 / 200)..(1 / 10), g t + g ((1 + a) / 4 - t)) +
          ∫ t in (1 / 10)..((1 + a) / 8), g t + g ((1 + a) / 4 - t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hhi hhi,
      intervalIntegral.integral_add_adjacent_intervals hhi hhi]
  have hpairs : (∫ t in ((1 + a) / 4 - s)..((1 + a) / 8), g t + g ((1 + a) / 4 - t)) =
      (∫ t in ((1 + a) / 4 - s)..((1 + a) / 8), g t) + ∫ t in ((1 + a) / 8)..s, g t := by
    rw [intervalIntegral.integral_add hgi hgQ.intervalIntegrable, hreflect]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) hgi hgi,
    ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := (1 + a) / 4 - s) hgi hgi,
    ← intervalIntegral.integral_add_adjacent_intervals (a := (1 + a) / 4 - s)
      (b := (1 + a) / 8) hgi hgi]
  linarith

/-- **Shallow range at a positive scale.** Under the guards, the profile lies below the row
bound by `1/4000` (least corner margin `859/3356160`). -/
private theorem profile_le_shallow {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n) (ha : 0 < a)
    (ha' : a ≤ 1 / 200) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hguard : ShallowGuards U S) : P s ≤ bound s - 1 / 4000 := by
  have h420 : ∀ᶠ n in U, 420 ∣ n := h4620.mono fun _ h => (by norm_num : 420 ∣ 4620).trans h
  have hfee := Row19.standingProfile_fourfoldPhaseFee hP ha (by linarith) h420 (by linarith)
  have hint := integral_le_envelope hP ha (by linarith) (by linarith) (by linarith)
    (fun t ht => windowMass_le_strip hP h4620 ha ha' hs (ha.le.trans ht.1) ht.2 hguard)
    (fun t ht => windowMass_le_paired_eight hP h4620 ha ha' (by linarith [ht.1]) ht.2 hguard)
    (fun t ht => windowMass_le_paired_seven hP h4620 ha ha' (by linarith [ht.1]) ht.2 hguard)
    (fun t ht => windowMass_le_paired_six hP h4620 ha (by linarith [ht.1]) ht.2 hguard)
  unfold bound
  linarith

/-- **Row 25 on minima through `1/200`**, the field `shallow` of
`Row25.Inputs`: on multiples of `4620`, including the vanishing minimum. -/
theorem scaled_shallow {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    ScaledPrefixBound 4620 s (bound s) 0 (1 / 200) := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hS ha _ ha' hexcess => ?_
  have h4620 : ∀ᶠ n in U, 4620 ∣ n := hS.mono fun _ h => h.1
  have hguard : ShallowGuards U S := fun e C he htail =>
    (not_le.mpr hexcess) (profile_le_bound_of_tail hP h4620 hs hs' he htail)
  rcases ha.eq_or_lt with rfl | ha
  · obtain ⟨S', P', hP', -, hsub, hmass⟩ := Row19.exists_deletedSubprofile hP
      (hS.mono fun _ h => h.2) (by norm_num : (0 : ℝ) < 1 / 10 ^ 5)
    have h := profile_le_shallow hP' h4620 (by norm_num) (by norm_num) hs hs'
      fun e C he htail => hguard e C he (Row19.labelTail_of_le hsub htail)
    linarith [hmass s]
  · linarith [profile_le_shallow hP h4620 ha ha' hs hs' hguard]

end Erdos361.Row25
