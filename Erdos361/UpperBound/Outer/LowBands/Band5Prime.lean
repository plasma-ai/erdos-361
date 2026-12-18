module

public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # The supports of the exceptional prime branches on band five -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared Certificates.LowBandsDense

/-- The ramp bounds rows with at most two labels. In the remaining cases, the row through the
larger of the cutoff and the join contains at most four labels and omits a specified triple. -/
theorem band5_prime_support_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {p : ℕ} {r : ZMod p}
    (hP : StandingProfile U S P a) (has : a ≤ s) (hs : 1 / 6 ≤ s) (hs' : s ≤ 1 / 5)
    (hp : p = 11 ∨ p = 13)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(4 / 21 : ℝ) * n⌋₊ r).card) :
    (P s ≤ primeRampScore p s ∧ ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊s * n⌋₊).card ≤ 2) ∨
    ∀ᶠ n : ℕ in U,
      let A := rowResidues (S n) p ⌊s * n⌋₊
      let C := rowResidues (S n) p ⌊max (4 / 21 : ℝ) s * n⌋₊
      3 ≤ A.card ∧ A ⊆ C ∧ C.card ≤ 4 ∧ r ∈ C ∧
        ¬ WordSum C 3 ((n : ZMod p) - (r + r)) := by
  have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  let : Fact p.Prime := ⟨hpp⟩
  by_cases hsmall : ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊s * n⌋₊).card ≤ 2
  · have hramp : 1 / ((p : ℝ) - 1) ≤ s := by
      rcases hp with rfl | rfl <;> norm_num <;> linarith
    exact Or.inl ⟨profile_le_primeRampScore hP has (by omega) hramp
      ((hfib.and hsmall).mono fun _ h => ⟨h.1.2.1, h.1.2.2.1, h.2⟩), hsmall⟩
  let t := max (4 / 21 : ℝ) s
  have ht : 0 ≤ t := by linarith [le_max_right (4 / 21 : ℝ) s]
  have ht' : t ≤ 1 / 5 := max_le (by norm_num) hs'
  have hbudget : ((3 : ℝ) + 2) * t ≤ 1 := by linarith
  have hfull := eventually_halfFull_mono (t' := t) (le_max_left _ _) hfib
  have hphysical : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card :=
    hfull.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hcard := eventually_card_le_of_halfFull hP ht (k := 3) (by norm_num) hbudget hphysical
  have hmiss := eventually_not_wordSum_of_halfFull hP ht hpp.pos hbudget hphysical
  have hlarge : ∀ᶠ n : ℕ in U, 3 ≤ (rowResidues (S n) p ⌊s * n⌋₊).card :=
    (Ultrafilter.eventually_not.mpr hsmall).mono fun _ h => by omega
  refine Or.inr ?_
  filter_upwards [hlarge, hcard, hmiss, hfull] with n hn hc hm hf
  have hsub := rowResidues_mono (S n) p
    (Nat.floor_le_floor (mul_le_mul_of_nonneg_right (le_max_right (4 / 21 : ℝ) s) (Nat.cast_nonneg n)))
  refine ⟨hn, hsub, ?_, ?_, hm⟩
  · change (rowResidues (S n) p ⌊t * n⌋₊).card ≤ 4
    omega
  · have htwo : 0 < 2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card :=
      (Nat.zero_le _).trans_lt hf.2.2.2
    apply mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (Y := ⌊t * n⌋₊)
    exact Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.mul_zero] at htwo
      exact (Nat.lt_irrefl 0) htwo

/-- The doubled fiber supplies a tail at twice the cutoff minus the least-positive scale. -/
theorem band5_halfFull_labelTail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {p : ℕ} {r : ZMod p}
    (hP : StandingProfile U S P a) (ht : 0 ≤ t) (hp : 0 < p)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card) :
    LabelTail U S p (r + r) (2 * t - a) := by
  intro ε hε
  have hscale := hP.scale.eventually (lt_mem_nhds (show a - ε / 2 < a by linarith))
  filter_upwards [hfib, hscale, hP.le_atTop (eventually_gt_atTop 0)] with n hf hscale hn
  intro z hlabel hz
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx := (lt_div_iff₀ hnR).mp hscale
  have hfloor := Nat.floor_le (mul_nonneg ht hnR.le)
  refine mem_of_halfFull_windowFiber (leastPositive_mem hf.1) hf.1 hp hf.2.1 hf.2.2 hlabel ?_
  have hbudget : (⌊t * n⌋₊ : ℝ) + (⌊t * n⌋₊ : ℝ) < z + (leastPositive (S n) : ℝ) := by
    nlinarith [mul_pos hε hnR]
  exact_mod_cast hbudget

/-- Every occupied phase contributes at most one member per complete period. The count starts
at the least positive member. -/
private theorem card_labelMembers_le_periods {S : AddSubmonoid ℕ} {x p : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hpx : p ∣ x)
    (hmin : ∀ y, 1 ≤ y → y ∈ S → x ≤ y) (E : ℕ) (r : ZMod p) :
    (labelMembers S E p r).card ≤ E / x * (windowFiber S x p E r).card := by
  classical
  induction E using Nat.strong_induction_on with
  | _ E ih =>
    rcases lt_or_ge E x with hE | hE
    · have hempty : labelMembers S E p r = ∅ :=
        Finset.eq_empty_of_forall_notMem fun y hy => by
          obtain ⟨hy1, hyE, hyS, -⟩ := mem_labelMembers.mp hy
          exact (not_le_of_gt (hE.trans_le' hyE)) (hmin y hy1 hyS)
      simp [hempty]
    · let W := (labelMembers S E p r).filter fun y => E < y + x
      have hwin : W ⊆ windowFiber S x p E r := by
        intro y hy
        obtain ⟨hy, hyx⟩ := Finset.mem_filter.mp hy
        obtain ⟨-, hyE, hyS, hyr⟩ := mem_labelMembers.mp hy
        exact Finset.mem_filter.mpr ⟨Shared.mem_lastWindow.mpr ⟨hyE, hyx⟩, hyr, hyS⟩
      have hsplit : labelMembers S E p r ⊆ labelMembers S (E - x) p r ∪ W := by
        intro y hy
        by_cases hyx : E < y + x
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hyx⟩)
        · obtain ⟨hy1, -, hyS, hyr⟩ := mem_labelMembers.mp hy
          exact Finset.mem_union_left _ (mem_labelMembers.mpr ⟨hy1, by omega, hyS, hyr⟩)
      have hdiv : (E - x) / x + 1 = E / x := by
        rw [← Nat.add_div_right _ hx, Nat.sub_add_cancel hE]
      calc
        _ ≤ (labelMembers S (E - x) p r).card + W.card :=
          (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
        _ ≤ (E - x) / x * (windowFiber S x p E r).card + (windowFiber S x p E r).card :=
          add_le_add ((ih (E - x) (by omega)).trans (Nat.mul_le_mul_left _
            (windowFiber_card_mono_cutoff hxS hx hpx (Nat.sub_le _ _) r))) (Finset.card_le_card hwin)
        _ = _ := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hdiv]

/-- Two labels that complete the target with three prefix labels have combined mass at most the
cutoff. Otherwise their fibers fill the entire sum label and the remaining three terms hit the
target. -/
theorem band5_pair_mass_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {p : ℕ} {A : Finset (ZMod p)} {b i j : ZMod p}
    {μ lam : ZMod p → ℝ}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hs' : s ≤ 1 / 5) (hp : 0 < p)
    (hL : LabelProfile U S s p μ lam)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) p ⌊s * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n))
    (hword : WordSum A 3 (b - (i + j))) : μ i + μ j ≤ s := by
  obtain ⟨w, hlen, hw, hsum⟩ := hword
  apply le_of_tendsto_of_tendsto ((hL.mass i).add (hL.mass j)) tendsto_const_nhds
  filter_upwards [hP.omits, hA, hb, hx, hP.le_atTop (eventually_gt_atTop 0)]
    with n hn hAn hbn ⟨hx, hpx⟩ hn0
  set E := ⌊s * n⌋₊
  set x := leastPositive (S n)
  have hxS := leastPositive_mem hx
  have hfloor : (E : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))
  have hE : 5 * E ≤ n := by
    have hR : (5 : ℝ) * E ≤ n := by
      linarith [mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hR
  obtain ⟨v, hvlen, hvm, hvs⟩ := exists_members_of_rowWord (S := S n) (Y := E) w
    fun q hq => hAn ▸ hw q hq
  have hv : v.sum ≤ 3 * E := by
    have h := List.sum_le_length_nsmul v E fun y hy => (hvm y hy).1
    rw [smul_eq_mul, hvlen] at h
    exact h.trans (Nat.mul_le_mul_right E hlen)
  have hvn : v.sum ≤ n := by omega
  have hfib : (windowFiber (S n) x p E i).card + (windowFiber (S n) x p E j).card ≤ x / p := by
    by_contra! hfib
    have hz : n - v.sum ∈ S n := by
      refine mem_of_halfFull_windowFibers hxS hx hp hpx hfib ?_ (by omega)
      rw [Nat.cast_sub hvn, hvs, hsum, hbn]
      abel
    have hit := (S n).add_mem hz ((S n).list_sum_mem fun y hy => (hvm y hy).2)
    rw [Nat.sub_add_cancel hvn] at hit
    exact hn hit
  have hmin : ∀ y, 1 ≤ y → y ∈ S n → x ≤ y := fun y hy hyS => Nat.sInf_le ⟨hy, hyS⟩
  have hc₁ := card_labelMembers_le_periods hxS hx hpx hmin E i
  have hc₂ := card_labelMembers_le_periods hxS hx hpx hmin E j
  have hcard : p * ((labelMembers (S n) E p i).card + (labelMembers (S n) E p j).card) ≤ E := by
    calc
      _ ≤ p * (E / x * ((windowFiber (S n) x p E i).card + (windowFiber (S n) x p E j).card)) := by
        rw [Nat.mul_add (E / x)]
        exact Nat.mul_le_mul_left _ (add_le_add hc₁ hc₂)
      _ ≤ p * (E / x * (x / p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfib)
      _ = E / x * x := by rw [Nat.mul_left_comm, Nat.mul_div_cancel' hpx]
      _ ≤ E := Nat.div_mul_le_self _ _
  have hcardR : (p : ℝ) * ((labelMembers (S n) E p i).card + (labelMembers (S n) E p j).card) ≤ E := by
    exact_mod_cast hcard
  change (p * (labelMembers (S n) E p i).card : ℝ) / n +
    (p * (labelMembers (S n) E p j).card : ℝ) / n ≤ s
  rw [← add_div, div_le_iff₀ (Nat.cast_pos.mpr hn0), ← mul_add]
  exact hcardR.trans hfloor

/-- The least positive representatives converge for every occupied label, including
those whose limiting mass is zero. -/
def PositiveLabelOnsets (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (s : ℝ) (p : ℕ)
    (A : Finset (ZMod p)) (z : ZMod p → ℝ) : Prop :=
  ∀ r ∈ A, ∃ m : ℕ → ℕ,
    (∀ᶠ n : ℕ in U, m n ∈ labelMembers (S n) ⌊s * n⌋₊ p r ∧
      ∀ y ∈ labelMembers (S n) ⌊s * n⌋₊ p r, m n ≤ y) ∧
    Tendsto (fun n : ℕ => (m n : ℝ) / n) U (𝓝 (z r))

/-- The mass profile at a row with a nonzero label has positive onsets with `z 0 = a`. -/
theorem exists_band5_labelOnsets {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) p ⌊s * n⌋₊ = A)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n))
    (hApos : ∃ r ∈ A, r ≠ 0) :
    ∃ μ z : ZMod p → ℝ, LabelProfile U S s p μ z ∧
      PositiveLabelOnsets U S s p A z ∧ z 0 = a := by
  classical
  obtain ⟨r₀, hr₀, hr₀0⟩ := hApos
  have hxE : ∀ᶠ n : ℕ in U, leastPositive (S n) ≤ ⌊s * n⌋₊ := hA.mono fun n hAn => by
    have hrn : r₀ ∈ rowResidues (S n) p ⌊s * n⌋₊ := by rwa [hAn]
    obtain ⟨y, hyE, hyS, hyr⟩ := mem_rowResidues_iff.mp hrn
    have hy : 0 < y := Nat.pos_of_ne_zero fun h => hr₀0 (by simpa [h] using hyr.symm)
    have hmin : leastPositive (S n) ≤ y :=
      Nat.sInf_le (show y ∈ {m : ℕ | 0 < m ∧ m ∈ S n} from ⟨hy, hyS⟩)
    exact hmin.trans hyE
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs p
  let F (n : ℕ) (r : ZMod p) := labelMembers (S n) ⌊s * n⌋₊ p r
  have hpos (r : ZMod p) (hr : r ∈ A) : ∀ᶠ n : ℕ in U, (F n r).Nonempty := by
    filter_upwards [hA, hx, hxE] with n hAn ⟨hnx, hnpx⟩ hnE
    by_cases hr0 : r = 0
    · exact ⟨leastPositive (S n), mem_labelMembers.mpr ⟨hnx, hnE, leastPositive_mem hnx,
        ((ZMod.natCast_eq_zero_iff _ _).mpr hnpx).trans hr0.symm⟩⟩
    · have hrn : r ∈ rowResidues (S n) p ⌊s * n⌋₊ := by rwa [hAn]
      obtain ⟨y, hyE, hyS, hyr⟩ := mem_rowResidues_iff.mp hrn
      exact ⟨y, mem_labelMembers.mpr
        ⟨Nat.pos_of_ne_zero fun h => hr0 (by simpa [h] using hyr.symm), hyE, hyS, hyr⟩⟩
  have hleast (r : ZMod p) : ∃ v : ℝ, r ∈ A → ∃ m : ℕ → ℕ,
      (∀ᶠ n : ℕ in U, m n ∈ F n r ∧ ∀ y ∈ F n r, m n ≤ y) ∧
      Tendsto (fun n : ℕ => (m n : ℝ) / n) U (𝓝 v) := by
    by_cases hr : r ∈ A
    · let m (n : ℕ) := if h : (F n r).Nonempty then (F n r).min' h else 0
      have hm : ∀ᶠ n : ℕ in U, m n ∈ F n r ∧ ∀ y ∈ F n r, m n ≤ y := (hpos r hr).mono fun n hn => by
        simp only [m, dite_eq_left hn]
        exact ⟨(F n r).min'_mem hn, fun y hy => (F n r).min'_le y hy⟩
      obtain ⟨v, -, -, hv⟩ := Shared.boundedTendsto U (fun n => (m n : ℝ) / n) 0 s (by
        filter_upwards [hm, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
        refine ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hn0)).mpr ?_⟩
        exact (Nat.cast_le.mpr (mem_labelMembers.mp hn.1).2.1).trans (Nat.floor_le (by positivity)))
      exact ⟨v, fun _ => ⟨m, hm, hv⟩⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose z hz using hleast
  have hzero : 0 ∈ A := by
    obtain ⟨n, hn⟩ := hA.exists
    rw [← hn]
    exact zero_mem_rowResidues _ _ _
  obtain ⟨m₀, hm₀, hz₀⟩ := hz 0 hzero
  have hmeq : ∀ᶠ n : ℕ in U, (m₀ n : ℝ) / n = (leastPositive (S n) : ℝ) / n := by
    filter_upwards [hm₀, hx, hxE] with n hm₀ ⟨hnx, hnpx⟩ hnE
    have hmem : leastPositive (S n) ∈ F n 0 :=
      mem_labelMembers.mpr ⟨hnx, hnE, leastPositive_mem hnx, (ZMod.natCast_eq_zero_iff _ _).mpr hnpx⟩
    obtain ⟨hmpos, -, hmS, -⟩ := mem_labelMembers.mp hm₀.1
    rw [le_antisymm (hm₀.2 _ hmem) (Nat.sInf_le ⟨hmpos, hmS⟩)]
  refine ⟨μ, z, ⟨hL.mass, fun r hr => hz r ?_⟩, hz,
    tendsto_nhds_unique hz₀ (hP.scale.congr' (hmeq.mono fun _ h => h.symm))⟩
  by_contra hout
  exact hr.ne' (labelMass_eq_zero_of_notMem hL hA hout)

section OnsetRows

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
  {p : ℕ} {A : Finset (ZMod p)} {μ z : ZMod p → ℝ}

/-- The least scale bounds every occupied onset, and each label fits above its onset. -/
theorem PositiveLabelOnsets.bounds (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hp : 0 < p)
    (hL : LabelProfile U S s p μ z) (hZ : PositiveLabelOnsets U S s p A z)
    {r : ZMod p} (hr : r ∈ A) : a ≤ z r ∧ μ r + z r ≤ s := by
  by_cases hμ : 0 < μ r
  · obtain ⟨hpack, hleast⟩ := labelPacking hp hP hs hL hμ
    exact ⟨hleast, by linarith⟩
  obtain ⟨m, hm, hlim⟩ := hZ r hr
  have hμ0 : μ r = 0 := le_antisymm (le_of_not_gt hμ) (labelMass_nonneg hL r)
  refine ⟨le_of_tendsto_of_tendsto hP.scale hlim ?_, ?_⟩
  · filter_upwards [hm] with n hn
    obtain ⟨hpos, -, hmS, -⟩ := mem_labelMembers.mp hn.1
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le ⟨hpos, hmS⟩)) (Nat.cast_nonneg n)
  rw [hμ0, zero_add]
  refine le_of_tendsto_of_tendsto hlim tendsto_const_nhds ?_
  filter_upwards [hm, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
  refine (div_le_iff₀ (Nat.cast_pos.mpr hn0)).mpr ?_
  exact (Nat.cast_le.mpr (mem_labelMembers.mp hn.1).2.1).trans (Nat.floor_le (by positivity))

/-- A word of least positive representatives converges to the sum of its onsets. -/
theorem PositiveLabelOnsets.word (hZ : PositiveLabelOnsets U S s p A z)
    (w : List (ZMod p)) (hw : ∀ r ∈ w, r ∈ A) :
    ∃ m : ℕ → ℕ,
      (∀ᶠ n : ℕ in U, m n ∈ S n ∧ (m n : ZMod p) = w.sum ∧ (w ≠ [] → 0 < m n)) ∧
      Tendsto (fun n : ℕ => (m n : ℝ) / n) U (𝓝 (w.map z).sum) := by
  induction w with
  | nil =>
    exact ⟨fun _ => 0, Eventually.of_forall fun n => by simp [(S n).zero_mem], by simp⟩
  | cons r w ih =>
    obtain ⟨m, hm, hlim⟩ := hZ r (hw r List.mem_cons_self)
    obtain ⟨v, hv, hvlim⟩ := ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
    refine ⟨fun n => m n + v n, ?_, ?_⟩
    · filter_upwards [hm, hv] with n hm hv
      obtain ⟨hpos, -, hmS, hmr⟩ := mem_labelMembers.mp hm.1
      refine ⟨(S n).add_mem hmS hv.1, ?_, fun _ => by omega⟩
      rw [Nat.cast_add, hmr, hv.2.1, List.sum_cons]
    simpa only [List.map_cons, List.sum_cons, Nat.cast_add, add_div] using hlim.add hvlim

/-- The positive sum of a word reaches the onset of an occupied label, or the cutoff when the
sum label is outside the row. -/
theorem PositiveLabelOnsets.closure (hP : StandingProfile U S P a)
    (hZ : PositiveLabelOnsets U S s p A z)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) p ⌊s * n⌋₊ = A)
    (w : List (ZMod p)) (hw : ∀ r ∈ w, r ∈ A) (hne : w ≠ []) :
    (if w.sum ∈ A then z w.sum else s) ≤ (w.map z).sum := by
  obtain ⟨m, hm, hlim⟩ := hZ.word w hw
  by_cases hj : w.sum ∈ A
  · rw [ite_eq_left hj]
    obtain ⟨y, hy, hylim⟩ := hZ _ hj
    apply le_of_tendsto_of_tendsto hylim hlim
    filter_upwards [hm, hy] with n hm hy
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg n)
    by_cases hE : m n ≤ ⌊s * n⌋₊
    · exact hy.2 _ (mem_labelMembers.mpr ⟨hm.2.2 hne, hE, hm.1, hm.2.1⟩)
    · exact (mem_labelMembers.mp hy.1).2.1.trans (le_of_not_ge hE)
  rw [ite_eq_right hj]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [hm, hA, hP.le_atTop (eventually_gt_atTop 0)] with n hm hn hn0
  have hpast : ⌊s * n⌋₊ < m n := by
    by_contra! hle
    have hmem := natCast_mem_rowResidues (x := p) hm.1 hle
    rw [hn, hm.2.1] at hmem
    exact hj hmem
  exact ((le_div_iff₀ (Nat.cast_pos.mpr hn0)).mpr (Nat.lt_of_floor_lt hpast).le)

/-- A tail that completes an occupied word to the target requires the total height to reach one. -/
private theorem one_le_tail_add_onsets (hP : StandingProfile U S P a)
    (hZ : PositiveLabelOnsets U S s p A z) {b c : ZMod p}
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b) {C : ℝ} (hC : 0 ≤ C)
    (htail : LabelTail U S p c C) (w : List (ZMod p)) (hw : ∀ r ∈ w, r ∈ A)
    (hhit : c + w.sum = b) : 1 ≤ C + (w.map z).sum := by
  obtain ⟨m, hm, hlim⟩ := hZ.word w hw
  have hcost : LabelCost U S p w.sum (w.map z).sum := by
    refine ⟨m, hm.mono fun _ h => ⟨h.1, h.2.1⟩, fun ε hε => ?_⟩
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn0)).mp hn).le
  have htarget := labelTail_add_labelCost hC htail hcost
  rw [hhit] at htarget
  exact one_le_of_labelTail_target hP hb htarget

/-- A word completed by a doubled anchor fiber must reach the target height minus the tail. -/
theorem band5_shifted_onset_row (hP : StandingProfile U S P a) (hs : 0 ≤ s) (has : a ≤ s)
    (hZ : PositiveLabelOnsets U S s p A z) {b r : ZMod p}
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b) {t : ℝ} (hst : s ≤ t) (hp : 0 < p)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card)
    (w : List (ZMod p)) (hw : ∀ q ∈ w, q ∈ A) (hhit : r + r + w.sum = b) :
    1 - 2 * t + a ≤ (w.map z).sum := by
  have htail := band5_halfFull_labelTail hP (hs.trans hst) hp hfib
  linarith [one_le_tail_add_onsets hP hZ hb (by linarith : 0 ≤ 2 * t - a) htail w hw hhit]

/-- The dense zero label constrains the sum of onsets of every word hitting the target label. -/
theorem band5_zero_onset_row (hP : StandingProfile U S P a) (hs : 0 ≤ s) (has : a ≤ s) (hp : 0 < p)
    (hL : LabelProfile U S s p μ z) (hZ : PositiveLabelOnsets U S s p A z) (h0 : 0 ∈ A)
    (hdvd : ∀ᶠ n : ℕ in U, p ∣ leastPositive (S n)) {b : ZMod p}
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b) (hdense : s < 2 * μ 0)
    (w : List (ZMod p)) (hw : ∀ r ∈ w, r ∈ A) (hhit : w.sum = b) :
    1 ≤ 2 * (s - μ 0) + (w.map z).sum := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hb0 := hZ.bounds hP hs hp hL h0
  by_contra! hlt
  let δ := (1 - (2 * (s - μ 0) + (w.map z).sum)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htail := zero_labelTail hP hp hs has hdvd hL hdense hδ
  have hc : 0 ≤ 2 * (s - μ 0) + δ := by linarith [hb0.1, hb0.2]
  have hrow := one_le_tail_add_onsets hP hZ hb hc htail w hw (by rwa [zero_add])
  dsimp [δ] at hrow
  linarith

/-- Three or more copies of a dense label give a Lev tail. The other labels retain their
individual onset costs in the target inequality. -/
theorem band5_dense_onset_row (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hp : 0 < p)
    (hL : LabelProfile U S s p μ z) (hZ : PositiveLabelOnsets U S s p A z)
    (hdvd : ∀ᶠ n : ℕ in U, p ∣ leastPositive (S n)) {b i : ZMod p} (hi : i ∈ A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b) (hdense : s < 2 * μ i)
    {k : ℕ} (hk : 3 ≤ k)
    (w : List (ZMod p)) (hw : ∀ r ∈ w, r ∈ A) (hhit : k • i + w.sum = b) :
    1 ≤ (k : ℝ) * (s - μ i) + (w.map z).sum := by
  have hμ : 0 < μ i := by linarith
  have hz := hZ.bounds hP hs hp hL hi
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hk2 : 0 ≤ (k : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ k by omega))
  have hpack := mul_le_mul_of_nonneg_left (show z i ≤ s - μ i by linarith [hz.2]) hk2
  by_contra! hlt
  let δ := (1 - ((k : ℝ) * (s - μ i) + (w.map z).sum)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htail := dense_labelTail hP hp hs hdvd hL hdense hk hδ
  rw [show labelCostScale s μ z i = z i by simp [labelCostScale, hμ]] at htail
  have hC : 0 ≤ ((k : ℝ) - 2) * z i + 2 * (s - μ i) + δ :=
    add_nonneg (add_nonneg (mul_nonneg hk2 (ha.trans hz.1)) (by linarith [hz.1, hz.2])) hδ.le
  have hrow := one_le_tail_add_onsets hP hZ hb hC htail w hw hhit
  dsimp [δ] at hrow
  linarith

end OnsetRows

end Erdos361
