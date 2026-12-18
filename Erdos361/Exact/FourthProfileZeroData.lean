module

public import Erdos361.Certificates.SmallScale.Rows
public import Erdos361.UpperBound.Anchors.A11.Floor
public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Rows.Row0.Prefix
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Equality data below scale one tenth at the fourth join -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- The fourfold quotient census with strict terminal comparisons. -/
def FourthZeroCensus : Prop :=
  ∀ {e b : ℕ} [NeZero e] {A : Finset (ZMod e)} {a : ℝ} {w : ZMod e → ℝ},
    e ≤ 63 → 0 < b → b < e → b ∣ e → Nat.gcd e 60060 ∣ b → (0 : ZMod e) ∈ A →
    (b : ZMod e) ∉ (A + A) + (A + A) → Aperiodic ((A + A) + (A + A)) →
    1 / 250 ≤ a → A11.FourFullWidths (7 / 30) A (b : ZMod e) a w → ∑ z ∈ A, w z < e * (1 / 30)

/-- At equality, after excluding every tail in the conductor table. -/
structure FourthZeroData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) :
    Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)
  ha : 0 ≤ a
  hu : a < 1 / 10
  hm : P (7 / 30) = 1 / 30
  hgcd : ∀ᶠ n in U, (Row0.fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).gcd id = 1
  hno : ∀ {e : ℕ} {c : ℚ}, Certificates.SmallScale.conductor e = some c →
    ¬ LabelTail U S e 0 (c : ℝ)
  hcensus : FourthZeroCensus

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem FourthZeroData.hd (D : FourthZeroData U S P a) : ∀ᶠ n in U, 60060 ∣ n :=
  D.hS.mono fun _ hn => hn.1

/-- A fixed small order with an omitted fourfold sum contradicts the strict census. -/
theorem FourthZeroData.hfloor (D : FourthZeroData U S P a) {y : ℝ} {e : ℕ} [NeZero e]
    {Y : ℕ → ℕ} {A : Finset (ZMod e)} {b : ZMod e} (ha₀ : 1 / 250 ≤ a) (he : e ≤ 63)
    (hY : IsActualPeriod U S Y y) (hy : y ≤ 4 * a) (heY : ∀ᶠ n in U, e ∣ Y n)
    (hA : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ rowResidues (S n) e ⌊(7 / 30 : ℝ) * n⌋₊ = A)
    (haper : Aperiodic ((A + A) + (A + A))) (hmiss : b ∉ (A + A) + (A + A)) : False := by
  obtain ⟨w, hsum, hw⟩ := A11.fixedOrder_widths D.hP (by linarith [D.hu]) hY hy heY hA
  obtain ⟨n, hdn, hbn, hAn⟩ := (D.hd.and hA).exists
  have h0 : (0 : ZMod e) ∈ A := hAn ▸ zero_mem_rowResidues (S n) e _
  rw [← hbn] at hmiss hw
  obtain ⟨b', A', w', hb, hbe, hbdvd, hgcd, h0', hmiss', haper', hw', hsum'⟩ :=
    A11.exists_normalized_target hdn h0 hmiss haper hw
  have hbnd := D.hcensus he hb hbe hbdvd hgcd h0' hmiss' haper' ha₀ hw'
  rw [hsum', hsum, D.hm] at hbnd
  exact lt_irrefl _ hbnd

/-- A varying quotient order is eventually at least 64. -/
theorem FourthZeroData.hfloorEv (D : FourthZeroData U S P a) {y : ℝ} {Y : ℕ → ℕ}
    (ha₀ : 1 / 250 ≤ a) (hY : IsActualPeriod U S Y y) (hy : y ≤ 4 * a) {e : ℕ → ℕ}
    (he : ∀ᶠ n : ℕ in U, 0 < e n ∧ e n ∣ Y n ∧
      (n : ZMod (e n)) ∉ (rowResidues (S n) (e n) ⌊(7 / 30 : ℝ) * n⌋₊ +
          rowResidues (S n) (e n) ⌊(7 / 30 : ℝ) * n⌋₊) +
        (rowResidues (S n) (e n) ⌊(7 / 30 : ℝ) * n⌋₊ +
          rowResidues (S n) (e n) ⌊(7 / 30 : ℝ) * n⌋₊) ∧
      Aperiodic ((rowResidues (S n) (e n) ⌊(7 / 30 : ℝ) * n⌋₊ +
          rowResidues (S n) (e n) ⌊(7 / 30 : ℝ) * n⌋₊) +
        (rowResidues (S n) (e n) ⌊(7 / 30 : ℝ) * n⌋₊ +
          rowResidues (S n) (e n) ⌊(7 / 30 : ℝ) * n⌋₊))) :
    ∀ᶠ n in U, 64 ≤ e n := by
  by_contra hfloor
  have hsmall : ∀ᶠ n in U, e n ≤ 63 :=
    (Ultrafilter.eventually_not.mpr hfloor).mono fun n hn => by omega
  obtain ⟨c, hc63, hc⟩ := Shared.boundedEventuallyConst U e 63 hsmall
  have hgood : ∀ᶠ n : ℕ in U, 0 < c ∧ c ∣ Y n ∧
      (n : ZMod c) ∉ (rowResidues (S n) c ⌊(7 / 30 : ℝ) * n⌋₊ +
          rowResidues (S n) c ⌊(7 / 30 : ℝ) * n⌋₊) +
        (rowResidues (S n) c ⌊(7 / 30 : ℝ) * n⌋₊ +
          rowResidues (S n) c ⌊(7 / 30 : ℝ) * n⌋₊) ∧
      Aperiodic ((rowResidues (S n) c ⌊(7 / 30 : ℝ) * n⌋₊ +
          rowResidues (S n) c ⌊(7 / 30 : ℝ) * n⌋₊) +
        (rowResidues (S n) c ⌊(7 / 30 : ℝ) * n⌋₊ +
          rowResidues (S n) c ⌊(7 / 30 : ℝ) * n⌋₊)) := by
    filter_upwards [he, hc] with n hn hcn
    rw [hcn] at hn
    exact hn
  obtain ⟨n₀, hc0, -⟩ := hgood.exists
  let _ : NeZero c := ⟨hc0.ne'⟩
  obtain ⟨A, b, hA⟩ := A11.exists_frozenLabels U S (7 / 30 : ℝ) c
  obtain ⟨n, ⟨-, -, hmiss, haper⟩, hbn, hAn⟩ := (hgood.and hA).exists
  rw [hbn, hAn] at hmiss
  rw [hAn] at haper
  exact D.hfloor ha₀ hc63 hY hy (hgood.mono fun _ h => h.2.1) hA haper hmiss

end Erdos361.Reciprocal
