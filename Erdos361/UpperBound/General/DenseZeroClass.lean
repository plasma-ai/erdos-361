module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dense zero classes -/

@[expose] public section

open Filter Topology

namespace Erdos361

/-- **Finite interval.** An indexed subset of a progression with `D` holes has all the central
sums in its doubled progression. -/
theorem mem_of_denseProgressionDouble {S : AddSubmonoid ℕ} {x e L g : ℕ} (A : Finset ℕ)
    (hA : A ⊆ Finset.range (L + 1)) (hS : ∀ j ∈ A, x + e * j ∈ S)
    (hlo : 2 * (L + 1 - A.card) ≤ g) (hhi : g + 2 * (L + 1 - A.card) ≤ 2 * L) :
    2 * x + e * g ∈ S := by
  obtain ⟨i, hi, j, hj, hij⟩ := Shared.exists_add_eq_of_holes hA hA (g := g)
    (by omega) (by omega) (by omega) (by omega)
  have hsum := S.add_mem (hS i hi) (hS j hj)
  rwa [show (x + e * i) + (x + e * j) = 2 * x + e * g by rw [← hij]; ring] at hsum

/-- **Finite zero tail.** When the central sums include `x / e` consecutive indices, padding by
`x` fills all later multiples of `e`. -/
theorem mem_of_denseZeroClass {S : AddSubmonoid ℕ} {x e L z : ℕ} (A : Finset ℕ)
    (hxS : x ∈ S) (hx : 0 < x) (he : 0 < e) (hex : e ∣ x) (hA : A ⊆ Finset.range (L + 1))
    (hS : ∀ j ∈ A, x + e * j ∈ S) (hwidth : 4 * (L + 1 - A.card) + x / e ≤ 2 * L + 1)
    (hz : (z : ZMod e) = 0) (hheight : 2 * x + e * (2 * (L + 1 - A.card)) ≤ z) : z ∈ S := by
  let D := L + 1 - A.card
  have hφ : 0 < x / e := Nat.div_pos (Nat.le_of_dvd hx hex) he
  have hxφ : e * (x / e) = x := by rw [Nat.mul_comm, Nat.div_mul_cancel hex]
  have hx0 : (x : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff x e).mpr hex
  have hzdvd : (e : ℤ) ∣ (z : ℤ) - (2 : ℤ) * x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [hz, hx0]
  refine Shared.mem_of_run (W := (2 : ℤ) * x) (D := 2 * D) hxS hxφ hφ he ?_ hzdvd ?_
  · intro r hr
    have hrhi : 2 * D + r + 2 * D ≤ 2 * L := by
      change 4 * D + x / e ≤ 2 * L + 1 at hwidth
      omega
    have hm := mem_of_denseProgressionDouble A hA hS (g := 2 * D + r) (by omega) hrhi
    exact ⟨2 * x + e * (2 * D + r), hm, by push_cast; rfl⟩
  · exact_mod_cast hheight

/-- The occupied indices of the multiples of `e` through `E`, starting at `x`. -/
private noncomputable def denseProgressionIndices (S : AddSubmonoid ℕ) (x e E : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range ((E - x) / e + 1)).filter (fun j => x + e * j ∈ S)

/-- The occupied progression and the positive prefix of label zero have the same size. -/
private theorem card_denseProgressionIndices {S : AddSubmonoid ℕ} {x e E : ℕ}
    (hx : 0 < x) (he : 0 < e) (hex : e ∣ x) (hxE : x ≤ E)
    (hmin : ∀ z ∈ S, 0 < z → x ≤ z) :
    (denseProgressionIndices S x e E).card = (labelMembers S E e 0).card := by
  classical
  have hx0 : (x : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff x e).mpr hex
  apply Finset.card_bij (fun j _ => x + e * j)
  · intro j hj
    obtain ⟨hjrange, hjS⟩ := Finset.mem_filter.mp hj
    have hjL : j ≤ (E - x) / e := by have := Finset.mem_range.mp hjrange; omega
    have hjtop : e * j ≤ E - x := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le he).mp hjL
    exact mem_labelMembers.mpr ⟨by omega, by omega, hjS, by push_cast; simp [hx0]⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel hij)
  · intro z hz
    obtain ⟨hz0, hztop, hzS, hzlabel⟩ := mem_labelMembers.mp hz
    let j := (z - x) / e
    have hxz : x ≤ z := hmin z hzS (by omega)
    have hzdvd : e ∣ z := (ZMod.natCast_eq_zero_iff z e).mp hzlabel
    have hjz : x + e * j = z := by
      dsimp only [j]
      rw [Nat.mul_comm e, Nat.div_mul_cancel (Nat.dvd_sub hzdvd hex), Nat.add_sub_of_le hxz]
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (by omega))), by rwa [hjz]⟩, hjz⟩

/-- For a fixed divisor of the least positive members, excluding a zero tail at `C` bounds the
zero-label mass by the larger of the height and width bounds. -/
theorem denseZeroClass_labelMass_le {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {e : ℕ} {μ lam : ZMod e → ℝ} (hP : StandingProfile l S P a)
    (he : 0 < e) (hs : 0 ≤ s) (has : a ≤ s) (hdvd : ∀ᶠ n in l, e ∣ leastPositive (S n))
    (hprofile : LabelProfile l S s e μ lam) (hNoTail : ¬ LabelTail l S e 0 C) :
    μ 0 ≤ max (s - C / 2) (s / 2 - a / 4) := by
  classical
  by_contra! hexcess
  have hheight := (le_max_left (s - C / 2) (s / 2 - a / 4)).trans_lt hexcess
  have hwidth := (le_max_right (s - C / 2) (s / 2 - a / 4)).trans_lt hexcess
  have hμ : 0 < μ 0 := by linarith
  let x := fun n => leastPositive (S n)
  let E := fun n : ℕ => ⌊s * n⌋₊
  let L := fun n => (E n - x n) / e
  let A := fun n => denseProgressionIndices (S n) (x n) e (E n)
  let D := fun n => L n + 1 - (A n).card
  have hxData : ∀ᶠ n in l, 0 < x n ∧ x n ∈ S n ∧ x n ≤ E n := by
    filter_upwards [(hprofile.mass 0).eventually (lt_mem_nhds hμ)] with n hn
    have hnonempty : (labelMembers (S n) (E n) e 0).Nonempty := by
      rw [← Finset.card_pos]
      by_contra! h
      rw [show (labelMembers (S n) ⌊s * n⌋₊ e 0).card = 0 from Nat.eq_zero_of_le_zero h,
        Nat.cast_zero, mul_zero, zero_div] at hn
      exact lt_irrefl _ hn
    obtain ⟨z, hz⟩ := hnonempty
    obtain ⟨hz0, hzE, hzS, -⟩ := mem_labelMembers.mp hz
    have hz' : z ∈ {m | 0 < m ∧ m ∈ S n} := ⟨by omega, hzS⟩
    have hm : x n ∈ {m | 0 < m ∧ m ∈ S n} := Nat.sInf_mem ⟨z, hz'⟩
    exact ⟨hm.1, hm.2, (Nat.sInf_le hz').trans hzE⟩
  have hA (n : ℕ) : A n ⊆ Finset.range (L n + 1) := Finset.filter_subset _ _
  have hAc (n : ℕ) : (A n).card ≤ L n + 1 :=
    (Finset.card_le_card (hA n)).trans_eq (Finset.card_range _)
  have hAdensity : Tendsto (fun n => (e * (A n).card : ℝ) / n) l (𝓝 (μ 0)) := by
    refine (hprofile.mass 0).congr' ?_
    filter_upwards [hxData, hdvd] with n hx hex
    rw [show (A n).card = (labelMembers (S n) (E n) e 0).card from
      card_denseProgressionIndices hx.1 he hex hx.2.2 (fun z hz hz0 => Nat.sInf_le ⟨hz0, hz⟩)]
  have hE : Tendsto (fun n => (E n : ℝ) / n) l (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hconst : Tendsto (fun n : ℕ => (e : ℝ) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  let r := fun n => (E n - x n) % e
  have hrem : Tendsto (fun n => (r n : ℝ) / n) l (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => div_le_div_of_nonneg_right ?_ ?_) hconst
    · exact_mod_cast (Nat.mod_lt (E n - x n) he).le
    · exact Nat.cast_nonneg n
  have hL : Tendsto (fun n => (e * L n : ℝ) / n) l (𝓝 (s - a)) := by
    have hlim := (hE.sub hP.scale).sub hrem
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hxData] with n hx
    have hquot : (e : ℝ) * L n + r n = (E n : ℝ) - x n := by
      rw [← Nat.cast_sub hx.2.2]
      exact_mod_cast Nat.div_add_mod (E n - x n) e
    change (E n : ℝ) / n - (x n : ℝ) / n - (r n : ℝ) / n = _
    rw [← sub_div, ← sub_div, ← hquot, add_sub_cancel_right]
  have hD : Tendsto (fun n => (e * D n : ℝ) / n) l (𝓝 (s - a - μ 0)) := by
    have hlim := (hL.add hconst).sub hAdensity
    rw [add_zero] at hlim
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [D]
    rw [Nat.cast_sub (hAc n), Nat.cast_add, Nat.cast_one]
    ring
  have hgate : ∀ᶠ n in l, 4 * ((e : ℝ) * D n / n) + (x n : ℝ) / n <
      2 * ((e : ℝ) * L n / n) + (e : ℝ) / n :=
    ((tendsto_const_nhds.mul hD).add hP.scale).eventually_lt
      ((tendsto_const_nhds.mul hL).add hconst) (by linarith)
  let H := fun n => 2 * x n + e * (2 * D n)
  have hH : Tendsto (fun n => (H n : ℝ) / n) l (𝓝 (2 * (s - μ 0))) := by
    have hlim := (tendsto_const_nhds (x := (2 : ℝ)) |>.mul hP.scale).add
      (tendsto_const_nhds (x := (2 : ℝ)) |>.mul hD)
    convert hlim using 1
    · funext n
      dsimp [H, x]
      push_cast
      ring
    · ring_nf
  apply hNoTail
  intro ε hε
  have hH' := hH.eventually (gt_mem_nhds (show 2 * (s - μ 0) < C + ε by linarith))
  filter_upwards [hxData, hdvd, hgate, hH', hP.le_atTop (eventually_gt_atTop 0)]
    with n hx hex hgn hhn hn
  intro z hz hzheight
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hscaled : 4 * (e * D n) + x n < 2 * (e * L n) + e := by
    have hdiv : (4 * ((e : ℝ) * D n) + (x n : ℝ)) / n <
        (2 * ((e : ℝ) * L n) + (e : ℝ)) / n := by
      simpa only [add_div, mul_div_assoc] using hgn
    exact_mod_cast (div_lt_div_iff_of_pos_right hn').mp hdiv
  have hwidth' : 4 * D n + x n / e ≤ 2 * L n + 1 := by
    apply Nat.le_of_mul_le_mul_left _ he
    have hleft : e * (4 * D n + x n / e) = 4 * (e * D n) + x n := by
      rw [Nat.mul_add, Nat.mul_comm e (x n / e), Nat.div_mul_cancel hex]
      ring
    rw [hleft, show e * (2 * L n + 1) = 2 * (e * L n) + e by ring]
    exact hscaled.le
  have hHz : H n ≤ z := by
    exact_mod_cast (((div_lt_iff₀ hn').mp hhn).le.trans hzheight)
  exact mem_of_denseZeroClass (A n) hx.2.1 hx.1 he hex (hA n)
    (fun j hj => (Finset.mem_filter.mp hj).2) hwidth' hz hHz

end Erdos361
