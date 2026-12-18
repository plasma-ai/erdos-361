module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeWords
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.LabelRows
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Window
import Erdos361.UpperBound.Rows.Row0Ranges.WordRanks
import Erdos361.UpperBound.Shared.Profile
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

/-! # Row 25: physical zero fibers in the lower wedge

The two zero fibers of a W32 word share a period. Above one period of
combined mass they fill the zero label from the sum of the cutoffs
minus the period.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row25

open Shared

/-- Restoring an inward trim adds at most one zero-label site per quotient step,
with a single endpoint allowance. -/
theorem lowerWedge_zeroFiber_trim {S : AddSubmonoid ℕ} {x e L R : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (he : 0 < e) (hex : e ∣ x) (hLR : L ≤ R) :
    e * (windowFiber S x e R 0).card ≤
      e * (windowFiber S x e L 0).card + (R - L) + e := by
  classical
  let A := (rowResidues S x R).filter (fun r : ZMod x => (ZMod.cast r : ZMod e) = 0)
  let B := (rowResidues S x L).filter (fun r : ZMod x => (ZMod.cast r : ZMod e) = 0)
  let I := (Finset.Icc (L + 1) R).filter (fun z : ℕ => (z : ZMod e) = 0)
  have hBA : B ⊆ A := Finset.filter_subset_filter _ (rowResidues_mono S x hLR)
  have hnew : A \ B ⊆ I.image (fun z : ℕ => (z : ZMod x)) := by
    intro r hr
    obtain ⟨hrA, hrB⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hrR, hrzero⟩ := Finset.mem_filter.mp hrA
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hrR
    obtain ⟨hzR, hzS⟩ := Finset.mem_filter.mp hz
    have hzR' : z ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hzR)
    have hzL : L < z := by
      by_contra! h
      exact hrB (Finset.mem_filter.mpr ⟨natCast_mem_rowResidues hzS h, hrzero⟩)
    refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzL, hzR'⟩, ?_⟩, rfl⟩
    simpa only [ZMod.cast_natCast hex] using hrzero
  have hI := card_mul_le_of_same_label (lo := L) (hi := R) he I (0 : ZMod e) (fun z hz => by
    obtain ⟨hz, hzero⟩ := Finset.mem_filter.mp hz
    exact ⟨(Nat.le_succ L).trans (Finset.mem_Icc.mp hz).1, (Finset.mem_Icc.mp hz).2, hzero⟩)
  have hcount : (A \ B).card ≤ I.card := (Finset.card_le_card hnew).trans Finset.card_image_le
  have hdiff := Finset.card_sdiff_add_card_eq_card hBA
  have hmul := Nat.mul_le_mul_left e hcount
  rw [card_windowFiber_eq_card_rowResidues_filter hxS hx hex,
    card_windowFiber_eq_card_rowResidues_filter hxS hx hex]
  change e * A.card ≤ e * B.card + (R - L) + e
  rw [← hdiff, Nat.mul_add]
  omega

/-- Each nonzero label is restricted to the physical window and the least
positive cutoff. The endpoint allowance is independent of the period. -/
theorem lowerWedge_nonzeroFiber_site {S : AddSubmonoid ℕ} {x e T : ℕ}
    (hx : 0 < x) (he : 0 < e) (hex : e ∣ x) {c : ZMod e} (hc : c ≠ 0) :
    e * (windowFiber S x e T c).card ≤ min x (T - leastPositive S) + e := by
  classical
  have hspan := card_mul_le_of_same_label (lo := leastPositive S) (hi := T) he
    (windowFiber S x e T c) c (fun z hz => by
      obtain ⟨hW, hlabel, hzS⟩ := Finset.mem_filter.mp hz
      have hz₀ : 0 < z := Nat.pos_of_ne_zero fun hz => hc (by simpa [hz] using hlabel.symm)
      exact ⟨Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S} from ⟨hz₀, hzS⟩),
        (Shared.mem_lastWindow.mp hW).1, hlabel⟩)
  have hperiod := Nat.mul_le_mul_left e
    (Row0Ranges.card_windowFiber_le_period (S := S) (T := T) hx he hex c)
  rw [Nat.mul_comm e (x / e), Nat.div_mul_cancel hex] at hperiod
  rcases le_total x (T - leastPositive S) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    exact hspan

/-- The zero fiber obeys the same least-member host width, with at most
one additional formal zero in the integer count. -/
theorem lowerWedge_zeroFiber_site {S : AddSubmonoid ℕ} {x e T : ℕ}
    (hx : 0 < x) (he : 0 < e) (hex : e ∣ x) :
    e * (windowFiber S x e T 0).card ≤ min x (T - leastPositive S) + 2 * e := by
  classical
  let F := windowFiber S x e T 0
  have hspan := card_mul_le_of_same_label (lo := leastPositive S) (hi := T) he
    (F.erase 0) (0 : ZMod e) (fun z hz => by
      obtain ⟨hW, hlabel, hzS⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)
      have hz₀ := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hz)
      exact ⟨Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S} from ⟨hz₀, hzS⟩),
        (Shared.mem_lastWindow.mp hW).1, hlabel⟩)
  have hsize : F.card ≤ (F.erase 0).card + 1 := by
    by_cases h : 0 ∈ F
    · rw [Finset.card_erase_of_mem h]
      have hpos := Finset.card_pos.mpr ⟨0, h⟩
      omega
    · rw [Finset.erase_eq_of_notMem h]
      omega
  have hfull := Nat.mul_le_mul_left e hsize
  rw [Nat.mul_add, Nat.mul_one] at hfull
  have hperiod := Nat.mul_le_mul_left e
    (Row0Ranges.card_windowFiber_le_period (S := S) (T := T) hx he hex (0 : ZMod e))
  rw [Nat.mul_comm e (x / e), Nat.div_mul_cancel hex] at hperiod
  rcases le_total x (T - leastPositive S) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    change e * F.card ≤ _
    omega

/-- Sum the physical widths of the nonzero labels and carry the zero fiber
separately. The support and the zero fiber use the same quotient. -/
theorem lowerWedge_window_le_rank_and_zero {S : AddSubmonoid ℕ} {x e T : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (he : 0 < e) (hex : e ∣ x) :
    e * (rowResidues S x T).card ≤
      ((rowResidues S e T).card - 1) * (min x (T - leastPositive S) + e) +
        e * (windowFiber S x e T 0).card := by
  classical
  let A := rowResidues S e T
  have hz : (0 : ZMod e) ∈ A := zero_mem_rowResidues S e T
  have hmaps : ((rowResidues S x T : Finset (ZMod x)) : Set (ZMod x)).MapsTo
      (ZMod.cast : ZMod x → ZMod e) A := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    obtain ⟨hT, hzS⟩ := Finset.mem_filter.mp hz
    rw [ZMod.cast_natCast hex]
    exact natCast_mem_rowResidues hzS (Nat.lt_succ_iff.mp (Finset.mem_range.mp hT))
  have hcount : (rowResidues S x T).card = ∑ c ∈ A, (windowFiber S x e T c).card :=
    (Finset.card_eq_sum_card_fiberwise hmaps).trans
      (Finset.sum_congr rfl fun c _ =>
        (card_windowFiber_eq_card_rowResidues_filter hxS hx hex c).symm)
  have hnonzero : (∑ c ∈ A.erase 0, e * (windowFiber S x e T c).card) ≤
      ((rowResidues S e T).card - 1) * (min x (T - leastPositive S) + e) := by
    have h := Finset.sum_le_sum (s := A.erase 0) fun c hc =>
      lowerWedge_nonzeroFiber_site (S := S) (T := T) hx he hex (Finset.ne_of_mem_erase hc)
    simpa [A, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hz] using h
  rw [hcount, Finset.mul_sum, ← Finset.sum_erase_add A _ hz]
  exact Nat.add_le_add_right hnonzero _

/-- The clipped physical width along moving integer cutoffs. -/
private theorem lowerWedge_host_limit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y t : ℝ} {y T : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hy : IsActualPeriod U S y Y) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) :
    Tendsto (fun n => ((min (y n) (T n - leastPositive (S n)) : ℕ) : ℝ) / n)
      U (𝓝 (min Y (max 0 (t - a)))) := by
  have hL := (tendsto_const_nhds (x := (0 : ℝ))).max (hT.sub hP.scale)
  have hl : Tendsto (fun n => (((T n - leastPositive (S n) : ℕ) : ℝ) / n)) U
      (𝓝 (max 0 (t - a))) := by
    refine hL.congr' (Eventually.of_forall fun n => ?_)
    change _ = ((T n - leastPositive (S n) : ℕ) : ℝ) / n
    rcases le_or_gt (leastPositive (S n)) (T n) with hn | hn
    · rw [Nat.cast_sub hn, sub_div, max_eq_right]
      apply sub_nonneg.mpr
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg n)
    · rw [Nat.sub_eq_zero_of_le hn.le, Nat.cast_zero, zero_div, max_eq_left]
      exact sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn.le) (Nat.cast_nonneg n))
  refine (hy.tendsto.min hl).congr' (Eventually.of_forall fun n => ?_)
  change _ = ((min (y n) (T n - leastPositive (S n)) : ℕ) : ℝ) / n
  rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]

/-- The limiting zero fiber cannot exceed the clipped physical width. -/
theorem lowerWedge_zeroFiber_le_host {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y t Q : ℝ} {y T : ℕ → ℕ} {e : ℕ}
    (hP : StandingProfile U S P a) (he : 0 < e) (hy : IsActualPeriod U S y Y)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (hdvd : ∀ᶠ n in U, e ∣ y n)
    (hQ : Tendsto (fun n => (e : ℝ) * (windowFiber (S n) (y n) e (T n) 0).card / n)
      U (𝓝 Q)) : Q ≤ min Y (max 0 (t - a)) := by
  have hwidth := lowerWedge_host_limit hP hy hT
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (2 * e : ℝ)).mono_left hP.le_atTop
  have hlim := hwidth.add herr
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto hQ hlim ?_
  filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos), hdvd] with n hpos hdn
  have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
  have h := lowerWedge_zeroFiber_site (S := S n) (T := T n) hy₀ he hdn
  have hc : ((e * (windowFiber (S n) (y n) e (T n) 0).card : ℕ) : ℝ) ≤
      ((min (y n) (T n - leastPositive (S n)) + 2 * e : ℕ) : ℝ) := by exact_mod_cast h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div] using
    div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)

/-- The finite rank-width bound passes to the limiting window mass. -/
theorem lowerWedge_limit_le_rank_and_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y T : ℕ → ℕ} {Y t a Q : ℝ} {e R : ℕ}
    (hP : StandingProfile U S P a) (he : 0 < e) (hy : IsActualPeriod U S y Y)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hQ : Tendsto (fun n => (e : ℝ) * (windowFiber (S n) (y n) e (T n) 0).card / n)
      U (𝓝 Q))
    (hdvd : ∀ᶠ n in U, e ∣ y n) (hR : ∀ᶠ n in U, (rowResidues (S n) e (T n)).card - 1 ≤ R) :
    (e : ℝ) * windowMass P Y t ≤ (R : ℝ) * min Y (max 0 (t - a)) + Q := by
  have hwidth := lowerWedge_host_limit hP hy hT
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  have hright := ((hwidth.add herr).const_mul (R : ℝ)).add hQ
  rw [add_zero] at hright
  have hleft := (projectedPrefixLimit U S P y Y hP.toIsProfile hy T t hT).const_mul (e : ℝ)
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos), hdvd, hR]
    with n hyn hscale hdn hRn
  have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun h => by simp [h] at hscale
  have h := lowerWedge_window_le_rank_and_zero (T := T n) hyn hy₀ he hdn
  have hcap := h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hRn) _)
  have hc : ((e * (rowResidues (S n) (y n) (T n)).card : ℕ) : ℝ) ≤
      ((R * (min (y n) (T n - leastPositive (S n)) + e) +
        e * (windowFiber (S n) (y n) e (T n) 0).card : ℕ) : ℝ) := by exact_mod_cast hcap
  have hdiv := div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_min, add_div, mul_div_assoc,
    min_div_div_right (Nat.cast_nonneg n)] using hdiv

/-- In a fixed quotient the nonzero rank freezes and the zero fiber has a
limit along the same ultrafilter, for any sequence of cutoffs. -/
theorem lowerWedge_extract_rank_and_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T : ℕ → ℕ} {Y : ℝ} {e : ℕ}
    (he : 0 < e) (hy : IsActualPeriod U S y Y) (hdvd : ∀ᶠ n in U, e ∣ y n) :
    ∃ (r : ℕ) (Q : ℝ), (∀ᶠ n in U, (rowResidues (S n) e (T n)).card - 1 = r) ∧
      Tendsto (fun n => (e : ℝ) * (windowFiber (S n) (y n) e (T n) 0).card / n) U (𝓝 Q) := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨r, -, hr⟩ := boundedEventuallyConst U (fun n => (rowResidues (S n) e (T n)).card - 1)
    e (Eventually.of_forall fun n => by
      have h := Finset.card_le_univ (rowResidues (S n) e (T n))
      rw [ZMod.card] at h
      omega)
  obtain ⟨Q, -, -, hQ⟩ := boundedTendsto U
    (fun n => (e : ℝ) * (windowFiber (S n) (y n) e (T n) 0).card / n) 0 (Y + 1) (by
      filter_upwards [hy.tendsto.eventually (gt_mem_nhds (lt_add_one Y)),
        hy.tendsto.eventually (lt_mem_nhds hy.pos), hdvd] with n hn hpos hdn
      have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
      have h := Nat.mul_le_mul_left e
        (Row0Ranges.card_windowFiber_le_period (S := S n) (T := T n) hy₀ he hdn (0 : ZMod e))
      rw [Nat.mul_comm e (y n / e), Nat.div_mul_cancel hdn] at h
      exact ⟨by positivity, (div_le_div_of_nonneg_right (by exact_mod_cast h)
        (Nat.cast_nonneg n)).trans hn.le⟩)
  exact ⟨r, Q, hr, hQ⟩

/-- One physical fiber is at most one quotient period, also in the limit. -/
theorem lowerWedge_fiber_le_period {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T : ℕ → ℕ} {Y Q : ℝ} {e : ℕ} (he : 0 < e) (hy : IsActualPeriod U S y Y)
    (hdvd : ∀ᶠ n in U, e ∣ y n)
    (hQ : Tendsto (fun n => (e : ℝ) * (windowFiber (S n) (y n) e (T n) 0).card / n)
      U (𝓝 Q)) : Q ≤ Y := by
  refine le_of_tendsto_of_tendsto hQ hy.tendsto ?_
  filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos), hdvd] with n hpos hdn
  have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
  have h := Nat.mul_le_mul_left e
    (Row0Ranges.card_windowFiber_le_period (S := S n) (T := T n) hy₀ he hdn (0 : ZMod e))
  rw [Nat.mul_comm e (y n / e), Nat.div_mul_cancel hdn] at h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)

/-- If the two zero fibers together exceed one label period, their sum supplies
the zero-label tail at any height at or above the onset. -/
theorem lowerWedge_zeroTail_of_pair {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T₁ T₂ : ℕ → ℕ} {Y t₁ t₂ C : ℝ} {e : ℕ} (hl : l ≤ atTop) (he : 0 < e)
    (hy : IsActualPeriod l S y Y)
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) l (𝓝 t₁))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) l (𝓝 t₂))
    (hdvd : ∀ᶠ n in l, e ∣ y n) (hC : t₁ + t₂ - Y ≤ C)
    (hfull : ∀ᶠ n in l, y n / e <
      (windowFiber (S n) (y n) e (T₁ n) 0).card +
      (windowFiber (S n) (y n) e (T₂ n) 0).card) : LabelTail l S e 0 C := by
  let θ (n : ℕ) := (T₁ n : ℝ) + T₂ n - y n - (t₁ + t₂ - Y) * n
  have hlim := (hT₁.add hT₂).sub hy.tendsto
  have herr : Tendsto (fun n => θ n / n) l (𝓝 0) := by
    have h := hlim.sub (tendsto_const_nhds (x := t₁ + t₂ - Y))
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [θ, add_div, sub_div, mul_div_assoc, div_self hn', mul_one]
  apply labelTail_of_error hl herr
  filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos), hdvd, hfull]
    with n hyn hscale hdn hfn
  intro z hz hzcut
  have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun h => by simp [h] at hscale
  have hc' := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)
  have hz' : (T₁ n : ℝ) + T₂ n < z + y n := by
    dsimp only [θ] at hzcut
    linarith only [hzcut, hc']
  exact mem_of_halfFull_windowFibers hyn hy₀ he hdn hfn (by simpa only [zero_add] using hz)
    (by exact_mod_cast hz')

/-- Excluding the tail at its onset supplies the joint zero-fiber bound. -/
theorem lowerWedge_zeroPair_le_of_noTail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T₁ T₂ : ℕ → ℕ} {Y t₁ t₂ C : ℝ} {e : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (he : 0 < e) (hy : IsActualPeriod U S y Y)
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t₁))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 t₂))
    (hdvd : ∀ᶠ n in U, e ∣ y n) (hC : t₁ + t₂ - Y ≤ C)
    (hno : ¬ LabelTail U S e 0 C) :
    ∀ᶠ n in U, (windowFiber (S n) (y n) e (T₁ n) 0).card +
      (windowFiber (S n) (y n) e (T₂ n) 0).card ≤ y n / e := by
  rcases U.em (fun n => (windowFiber (S n) (y n) e (T₁ n) 0).card +
    (windowFiber (S n) (y n) e (T₂ n) 0).card ≤ y n / e) with h | h
  · exact h
  · exact (hno (lowerWedge_zeroTail_of_pair hU he hy hT₁ hT₂ hdvd hC
      (h.mono fun _ hn => lt_of_not_ge hn))).elim

/-- The W32 zero-pair bound, with the cost of restoring both cutoffs. The
limits `Q₁` and `Q₂` count the fibers in units of one quotient lattice. -/
theorem lowerWedge_zeroPair_limit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y T₁ T₂ : ℕ → ℕ} {Y t₁ t₂ C Q₁ Q₂ : ℝ} {e : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (he : 0 < e) (hy : IsActualPeriod U S y Y)
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t₁))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 t₂))
    (hq₁ : Tendsto (fun n => (e : ℝ) * (windowFiber (S n) (y n) e (T₁ n) 0).card / n)
      U (𝓝 Q₁))
    (hq₂ : Tendsto (fun n => (e : ℝ) * (windowFiber (S n) (y n) e (T₂ n) 0).card / n)
      U (𝓝 Q₂))
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hC : 0 ≤ C + Y)
    (hdvd : ∀ᶠ n in U, e ∣ y n) (hno : ¬ LabelTail U S e 0 C) :
    Q₁ + Q₂ ≤ max Y (t₁ + t₂ - C) := by
  let u := min t₁ (C + Y)
  let v := min t₂ (C + Y - u)
  have hu : u ≤ t₁ := min_le_left _ _
  have huc : u ≤ C + Y := min_le_right _ _
  have hv : v ≤ t₂ := min_le_left _ _
  have hvc : v ≤ C + Y - u := min_le_right _ _
  have hu₀ : 0 ≤ u := le_min ht₁ hC
  have hv₀ : 0 ≤ v := le_min ht₂ (sub_nonneg.mpr huc)
  have hsum : Y + (t₁ - u) + (t₂ - v) ≤ max Y (t₁ + t₂ - C) := by
    rcases le_total t₁ (C + Y) with h | h
    · have hueq : u = t₁ := min_eq_left h
      have hveq : v = min t₂ (C + Y - t₁) := by
        change min t₂ (C + Y - u) = _
        rw [hueq]
      rw [hveq]
      rcases min_cases t₂ (C + Y - t₁) with ⟨h', _⟩ | ⟨h', _⟩
      · rw [h', hueq]
        linarith [le_max_left Y (t₁ + t₂ - C)]
      · rw [h', hueq]
        linarith [le_max_right Y (t₁ + t₂ - C)]
    · have hueq : u = C + Y := min_eq_right h
      have hveq : v = 0 := by
        change min t₂ (C + Y - u) = 0
        rw [hueq, sub_self, min_eq_right ht₂]
      rw [hueq, hveq]
      linarith [le_max_right Y (t₁ + t₂ - C)]
  let L₁ (n : ℕ) := min (T₁ n) ⌊u * n⌋₊
  let L₂ (n : ℕ) := min (T₂ n) ⌊v * n⌋₊
  have hfloor {w : ℝ} (hw : 0 ≤ w) :
      Tendsto (fun n : ℕ => (⌊w * n⌋₊ : ℝ) / n) U (𝓝 w) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le hw))
  have hL₁ : Tendsto (fun n => (L₁ n : ℝ) / n) U (𝓝 u) := by
    have hlim := hT₁.min (hfloor hu₀)
    rw [min_eq_right hu] at hlim
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [L₁]
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
  have hL₂ : Tendsto (fun n => (L₂ n : ℝ) / n) U (𝓝 v) := by
    have hlim := hT₂.min (hfloor hv₀)
    rw [min_eq_right hv] at hlim
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [L₂]
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
  have hsmall := lowerWedge_zeroPair_le_of_noTail hU he hy hL₁ hL₂ hdvd (by linarith) hno
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (2 * e : ℝ)).mono_left hU
  have hrhs := ((hy.tendsto.add (hT₁.sub hL₁)).add (hT₂.sub hL₂)).add herr
  rw [add_zero] at hrhs
  refine (le_of_tendsto_of_tendsto (hq₁.add hq₂) hrhs ?_).trans hsum
  filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos), hdvd, hsmall,
    hU (eventually_gt_atTop 0)] with n hyn hscale hdn hsmall hn
  have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun h => by simp [h] at hscale
  have h₁ := lowerWedge_zeroFiber_trim hyn hy₀ he hdn (min_le_left (T₁ n) ⌊u * n⌋₊)
  have h₂ := lowerWedge_zeroFiber_trim hyn hy₀ he hdn (min_le_left (T₂ n) ⌊v * n⌋₊)
  have hpack := Nat.mul_le_mul_left e hsmall
  rw [Nat.mul_add, Nat.mul_comm e (y n / e), Nat.div_mul_cancel hdn] at hpack
  have htotal : (e : ℝ) * (windowFiber (S n) (y n) e (T₁ n) 0).card +
      e * (windowFiber (S n) (y n) e (T₂ n) 0).card ≤
        y n + ((T₁ n : ℝ) - L₁ n) + ((T₂ n : ℝ) - L₂ n) + 2 * e := by
    have h₁' := (show ((e * (windowFiber (S n) (y n) e (T₁ n) 0).card : ℕ) : ℝ) ≤
        ((e * (windowFiber (S n) (y n) e (L₁ n) 0).card + (T₁ n - L₁ n) + e : ℕ) : ℝ) from
      by exact_mod_cast h₁)
    have h₂' := (show ((e * (windowFiber (S n) (y n) e (T₂ n) 0).card : ℕ) : ℝ) ≤
        ((e * (windowFiber (S n) (y n) e (L₂ n) 0).card + (T₂ n - L₂ n) + e : ℕ) : ℝ) from
      by exact_mod_cast h₂)
    have hpack' : ((e * (windowFiber (S n) (y n) e (L₁ n) 0).card +
        e * (windowFiber (S n) (y n) e (L₂ n) 0).card : ℕ) : ℝ) ≤ y n := by exact_mod_cast hpack
    push_cast [Nat.cast_sub (show L₁ n ≤ T₁ n from min_le_left _ _),
      Nat.cast_sub (show L₂ n ≤ T₂ n from min_le_left _ _)] at h₁' h₂' hpack'
    linarith
  simpa only [add_div, sub_div] using div_le_div_of_nonneg_right htotal (Nat.cast_nonneg n)

end Erdos361.Row25
