module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.Shared.Window
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the zero fiber

The fixed-order deductions use the excluded zero tail and the exact capacity of each period
fiber. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361

/-- More than half a period in the zero fiber gives a zero tail from the
doubled cutoff minus the period, or from any greater height. -/
theorem zeroTail_of_eventually_halfFullWindow {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T : ℕ → ℕ} {Y t C : ℝ} {e : ℕ} (hl : l ≤ atTop) (he : 0 < e)
    (hy : IsActualPeriod l S y Y) (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hdvd : ∀ᶠ n in l, e ∣ y n) (hC : 2 * t - Y ≤ C)
    (hhalf : ∀ᶠ n in l, y n / e < 2 * (windowFiber (S n) (y n) e (T n) 0).card) :
    LabelTail l S e 0 C := by
  let θ (n : ℕ) := 2 * (T n : ℝ) - (y n : ℝ) - (2 * t - Y) * n
  have hlim := ((tendsto_const_nhds (x := (2 : ℝ))).mul hT).sub hy.tendsto
  have herr : Tendsto (fun n => θ n / n) l (𝓝 0) := by
    have h := hlim.sub (tendsto_const_nhds (x := 2 * t - Y))
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [θ, sub_div, mul_div_assoc, div_self hn', mul_one]
  apply labelTail_of_error hl herr
  filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos), hdvd, hhalf]
    with n hyn hscale hdn hfn
  intro z hz hzcut
  have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun h => by simp [h] at hscale
  have hc' := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)
  have hz' : (T n : ℝ) + T n < z + y n := by
    dsimp only [θ] at hzcut
    linarith only [hzcut, hc']
  exact mem_of_halfFull_windowFiber hyn hy₀ he hdn hfn (by simpa only [zero_add] using hz)
    (by exact_mod_cast hz')

/-- When a zero tail is excluded, the doubled-cutoff gate charges at most half
of one exact period fiber to the zero label, eventually along the ultrafilter. -/
theorem eventually_zeroFiber_le_half_of_noTail {l : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T : ℕ → ℕ} {Y t C : ℝ} {e : ℕ} (hl : (l : Filter ℕ) ≤ atTop) (he : 0 < e)
    (hy : IsActualPeriod l S y Y) (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hdvd : ∀ᶠ n : ℕ in l, e ∣ y n) (hC : 2 * t - Y ≤ C) (hno : ¬ LabelTail l S e 0 C) :
    ∀ᶠ n : ℕ in l, 2 * (windowFiber (S n) (y n) e (T n) 0).card ≤ y n / e := by
  rcases l.em (fun n : ℕ => 2 * (windowFiber (S n) (y n) e (T n) 0).card ≤ y n / e) with h | h
  · exact h
  · exact (hno (zeroTail_of_eventually_halfFullWindow hl he hy hT hdvd hC
      (h.mono fun _ hn => lt_of_not_ge hn))).elim

open Classical in
/-- The physical last-window fiber counts the phases in the projected prefix
that have a given quotient label. -/
theorem card_windowFiber_eq_card_rowResidues_filter {S : AddSubmonoid ℕ} {y e T : ℕ}
    (hyS : y ∈ S) (hy : 0 < y) (hey : e ∣ y) (c : ZMod e) :
    (windowFiber S y e T c).card =
      ((rowResidues S y T).filter (fun r : ZMod y => (ZMod.cast r : ZMod e) = c)).card := by
  let F := windowFiber S y e T c
  have himage : F.image (fun z : ℕ => (z : ZMod y)) =
      (rowResidues S y T).filter (fun r : ZMod y => (ZMod.cast r : ZMod e) = c) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hW, hlabel, hzS⟩ := Finset.mem_filter.mp hz
      refine ⟨natCast_mem_rowResidues hzS (Shared.mem_lastWindow.mp hW).1, ?_⟩
      rwa [ZMod.cast_natCast hey]
    · rintro ⟨hr, hπ⟩
      obtain ⟨z, ⟨hzW, hzS, hz⟩, _⟩ := (Shared.projectedPrefixCard S y T hyS hy).2 r hr
      refine ⟨z, Finset.mem_filter.mpr ⟨hzW, ?_, hzS⟩, hz⟩
      rwa [← ZMod.cast_natCast hey z, hz]
  have hinj : Set.InjOn (fun z : ℕ => (z : ZMod y)) F := by
    intro z hz w hw hzw
    exact Shared.eq_of_mem_lastWindow (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hw).1 hzw
  rw [← himage, Finset.card_image_of_injOn hinj]

/-- Larger cutoffs increase a fiber's count, via nesting of projected phases. -/
theorem windowFiber_card_mono_cutoff {S : AddSubmonoid ℕ} {y e U V : ℕ}
    (hyS : y ∈ S) (hy : 0 < y) (hey : e ∣ y) (hUV : U ≤ V) (c : ZMod e) :
    (windowFiber S y e U c).card ≤ (windowFiber S y e V c).card := by
  rw [card_windowFiber_eq_card_rowResidues_filter hyS hy hey,
    card_windowFiber_eq_card_rowResidues_filter hyS hy hey]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (rowResidues_mono S y hUV))

/-- A label takes at most one full fiber in a last window, even when the
physical window is clipped at zero. -/
private theorem charged_windowFiber_card_le_period {S : AddSubmonoid ℕ} {y e T : ℕ}
    (hy : 0 < y) (he : 0 < e) (hey : e ∣ y) (c : ZMod e) :
    (windowFiber S y e T c).card ≤ y / e := by
  classical
  have h := card_mul_le_of_same_label (lo := T + 1 - y) (hi := T) he (windowFiber S y e T c) c
    (fun z hz => by
      obtain ⟨hzW, hzlabel, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzT, hlast⟩ := Shared.mem_lastWindow.mp hzW
      exact ⟨by omega, hzT, hzlabel⟩)
  have hlength : T - (T + 1 - y) + e < y + e := by omega
  have hprod : e * (y / e + 1) = y + e := by rw [Nat.mul_add, Nat.mul_comm e (y / e),
    Nat.div_mul_cancel hey, Nat.mul_one]
  have hstrict := h.trans_lt (hlength.trans_eq hprod.symm)
  have := Nat.lt_of_mul_lt_mul_left hstrict
  omega

/-- The exact quotient capacity with half of the occupied zero fiber deducted.
The doubled natural-number inequality retains the half-fiber at odd sizes. -/
theorem card_rowResidues_le_of_halfZeroFiber {S : AddSubmonoid ℕ} {y e T : ℕ}
    (hyS : y ∈ S) (hy : 0 < y) (he : 0 < e) (hey : e ∣ y)
    (hhalf : 2 * (windowFiber S y e T (0 : ZMod e)).card ≤ y / e) :
    let R := rowResidues S y T
    let A := R.image (ZMod.cast : ZMod y → ZMod e)
    2 * R.card + y / e ≤ 2 * (A.card * (y / e)) := by
  classical
  intro R A
  let π := (ZMod.cast : ZMod y → ZMod e)
  have hz : 0 ∈ A :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S y T, ZMod.cast_zero⟩
  have hmaps : (R : Set (ZMod y)).MapsTo π A := fun r hr => Finset.mem_image_of_mem _ hr
  have hcount : R.card = ∑ c ∈ A, (windowFiber S y e T c).card := by
    exact (Finset.card_eq_sum_card_fiberwise hmaps).trans
      (Finset.sum_congr rfl fun c _ => (card_windowFiber_eq_card_rowResidues_filter hyS hy hey c).symm)
  have hsum : (∑ c ∈ A.erase 0, (windowFiber S y e T c).card) ≤ (A.erase 0).card * (y / e) := by
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s := A.erase 0) (fun c _ => charged_windowFiber_card_le_period hy he hey c))
  have hsplit := Finset.sum_erase_add A (fun c => (windowFiber S y e T c).card) hz
  have hcard := Finset.card_erase_add_one hz
  have hcapacity : (A.erase 0).card * (y / e) + y / e = A.card * (y / e) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hcard]
  omega

end Erdos361
