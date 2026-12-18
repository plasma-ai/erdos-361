module

public import Erdos361.Exact.FourthProfileThirteenBoundedData
import Erdos361.Exact.FourthProfileThirteenBoundedCensus
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# The order floor at equality on the order-thirteen ramp

Normalize a fixed target by a unit and apply the strict census.
If the order varies, a bounded subsequence first fixes the order
and then the occupied labels and the target.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem fourth_thirteen_bounded (D : FourthThirteenData U S P a s) :
    FourthThirteenBounded D := by
  intro e _ y Y A b ha he hY hy heY hA haper hmiss
  have has : a ≤ s := by linarith [D.hu, D.hl]
  obtain ⟨w, hsum, hw⟩ := A11.fixedOrder_widths D.hP has hY hy heY hA
  obtain ⟨n, ⟨hdn, -⟩, hbn, hAn⟩ := (D.hS.and hA).exists
  have h0 : (0 : ZMod e) ∈ A := hAn ▸ zero_mem_rowResidues (S n) e _
  rw [← hbn] at hmiss hw
  obtain ⟨b', A', w', hb, hbe, hbdvd, hgcd, h0', hmiss', haper', hw', hsum'⟩ :=
    A11.exists_normalized_target hdn h0 hmiss haper hw
  have hbnd := fourth_thirteen_census (w := w') D.hl D.hr he hb hbe hbdvd hgcd h0' hmiss'
    haper' ha ⟨hw'.nonneg, hw'.offSupport, hw'.site, hw'.translation, hw'.disjunction⟩
  rw [hsum', hsum, D.hm] at hbnd
  exact (lt_irrefl _) hbnd

theorem fourth_thirteen_floor (D : FourthThirteenData U S P a s) : FourthThirteenFloor D := by
  intro y Y ha hY hy e he
  by_contra hfloor
  have hsmall : ∀ᶠ n in U, e n ≤ 63 :=
    (Ultrafilter.eventually_not.mpr hfloor).mono fun n hn => by omega
  obtain ⟨c, hc63, hc⟩ := Shared.boundedEventuallyConst U e 63 hsmall
  have hgood : ∀ᶠ n : ℕ in U, 0 < c ∧ c ∣ Y n ∧
      (n : ZMod c) ∉ (rowResidues (S n) c ⌊s * n⌋₊ + rowResidues (S n) c ⌊s * n⌋₊) +
        (rowResidues (S n) c ⌊s * n⌋₊ + rowResidues (S n) c ⌊s * n⌋₊) ∧
      Aperiodic ((rowResidues (S n) c ⌊s * n⌋₊ + rowResidues (S n) c ⌊s * n⌋₊) +
        (rowResidues (S n) c ⌊s * n⌋₊ + rowResidues (S n) c ⌊s * n⌋₊)) := by
    filter_upwards [he, hc] with n hn hcn
    rw [hcn] at hn
    exact hn
  obtain ⟨n₀, hc0, -⟩ := hgood.exists
  let _ : NeZero c := ⟨hc0.ne'⟩
  obtain ⟨A, b, hA⟩ := A11.exists_frozenLabels U S s c
  obtain ⟨n, ⟨-, -, hmiss, haper⟩, hbn, hAn⟩ := (hgood.and hA).exists
  rw [hbn, hAn] at hmiss
  rw [hAn] at haper
  exact fourth_thirteen_bounded D ha hc63 hY hy (hgood.mono fun _ h => h.2.1) hA haper hmiss

end Erdos361.Reciprocal
