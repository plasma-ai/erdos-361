module

public import Erdos361.Certificates.LowBandsDense.LevelSound
public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band9
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.Outer.Bands.CandidateRamps
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Exceptional dense fibers

A half-full fiber at a label `r` modulo `d` makes the sums of at most `k` labels of the row
through `Y` miss the target less `2r` when `(k + 2) Y ≤ n`: a hit, completed by the doubled
fiber above `2Y`, would put the target in `S` (`not_wordSum_of_halfFull`). At a prime order
Kneser's theorem then bounds the labels, `k (|A| - 1) + 2 ≤ p` (`card_le_of_not_wordSum_prime`).
At any order the missed sums have an aperiodic quotient (`exists_supportQuotient`), which cannot
be an order `e ≤ k + 2` dividing the target (`wordSum_sub_two_of_dvd`).

Two labels `0, r` modulo a prime `p ≥ 3` with a nonzero target give the two-class bound: the
closure row of `r + r` keeps `r` sparse, and a dense zero label meets the target in the least
`h ≤ p - 1` copies of `r`, so the masses are at most `2t - 1/(p - 1)` (`sum_le_twoLabels`), and
the profile at `t` is at most `(2t - 1/(p - 1))/p` (`profile_le_twoClass`). When `p` divides the
target, the empty word hits it, the zero label is sparse too, and the profile is at most `t/p`
(`profile_le_twoClass_of_dvd`).

At band nine the exceptional orders are 13 and 17, and the arity of the shifted sums is seven.
At a cutoff `t ≤ 1/9` a half-full fiber leaves at most two labels at 13 and three at 17. Three
labels at 17 are capped by `1/136` through the kernel check of that level at the cutoff `1/9`,
which bounds every smaller cutoff since the rows grow with the cutoff (`band9_exceptional`). At
band eight the exceptional orders are 11 and 13, the arity is six, and a half-full fiber at a
cutoff `t ≤ 1/8` leaves at most two labels (`band8_exceptional`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared Certificates.LowBandsDense

/-! ## Rows at a larger cutoff -/

/-- The packing rows at a cutoff hold at every larger cutoff: every right side grows with the
cutoff, and a label dense at the larger cutoff is dense at the smaller one. -/
theorem PackingRows.mono {d : ℕ} {A : Finset (ZMod d)} {b : ZMod d} {t t' : ℝ} {μ : ZMod d → ℝ}
    (h : PackingRows d A b t μ) (h0 : (0 : ZMod d) ∈ A) (htt : t ≤ t') :
    PackingRows d A b t' μ := by
  refine ⟨h.nonneg, h.zero_of_notMem, fun r => (h.le r).trans htt, fun w hw hout => ?_,
    fun hz w hw hb => ?_, fun i hi m hm w hw hb => ?_⟩
  · have hrow := h.closure w hw hout
    -- The empty word sums to the label zero, so a word with unoccupied sum is not empty.
    have hlen : (1 : ℝ) ≤ w.length := by
      rcases w with _ | ⟨c, w⟩
      · exact absurd h0 (by simpa using hout)
      · simp
    nlinarith [mul_le_mul_of_nonneg_right hlen (sub_nonneg.mpr htt)]
  · have hrow := h.zero (by linarith) w hw hb
    have : ((w.length : ℝ) + 2) * t ≤ (w.length + 2) * t' :=
      mul_le_mul_of_nonneg_left htt (by positivity)
    linarith
  · have hrow := h.lev i (by linarith) m hm w hw hb
    have : ((m : ℝ) + w.length) * t ≤ (m + w.length) * t' :=
      mul_le_mul_of_nonneg_left htt (by positivity)
    linarith

/-- The shifted rows at a cutoff and height hold at every larger cutoff and height. -/
theorem ShiftedRows.mono {d : ℕ} {A : Finset (ZMod d)} {b c : ZMod d} {t t' C C' : ℝ}
    {μ : ZMod d → ℝ} (h : ShiftedRows d A b t μ c C) (htt : t ≤ t') (hCC : C ≤ C') :
    ShiftedRows d A b t' μ c C' := by
  intro w hw hb
  have hrow := h w hw hb
  have : (w.length : ℝ) * t ≤ w.length * t' := mul_le_mul_of_nonneg_left htt (Nat.cast_nonneg _)
  linarith

/-- **Shifted cap of one size at any target.** Caps of the shifted supports of `j + 1` labels
at the proper divisors of `d` divisible by every common divisor of `d` and `n` bound the masses
of such a support at every target `n`. -/
theorem sum_le_of_shiftedLevelCap {d k j n : ℕ} [NeZero d] {t cap : ℝ}
    (hcap : ∀ b : ℕ, b ∣ d → b < d → (∀ g, g ∣ d → g ∣ n → g ∣ b) →
      ShiftedLevelCap d b k j t cap)
    (hdn : ¬ d ∣ n) {A : Finset (ZMod d)} (hA : Support d k A) (hcard : A.card = j + 1)
    {r : ZMod d} (hr : r ∈ A) (hmiss : ¬ WordSum A k ((n : ZMod d) - (r + r)))
    {μ : ZMod d → ℝ} (hrows : PackingRows d A n t μ)
    (hshift : ShiftedRows d A n t μ (r + r) (2 * t)) : ∑ r, μ r ≤ d * cap := by
  obtain ⟨σ, b, hbd, hbl, hgb, hσ⟩ := exists_divisor_target hdn
  have := hcap b hbd hbl hgb _ (hA.image σ)
    (by rw [Finset.card_image_of_injective _ σ.injective, hcard]) (σ r)
    (Finset.mem_image_of_mem σ hr) (by rwa [← hσ, ← map_add, ← map_sub, wordSum_image_iff]) _
    (hσ ▸ hrows.image σ) (by simpa only [hσ, map_add] using hshift.image σ)
  rwa [show ∑ r, μ (σ.symm r) = ∑ r, μ r from Equiv.sum_comp σ.symm.toEquiv μ] at this

/-! ## Omission and Kneser at a prime order -/

/-- A word of labels of a row lifts to members through the bound of the row, with the same sum
modulo `d`. -/
theorem exists_members_of_rowWord {S : AddSubmonoid ℕ} {d Y : ℕ} :
    ∀ w : List (ZMod d), (∀ c ∈ w, c ∈ rowResidues S d Y) →
      ∃ v : List ℕ, v.length = w.length ∧ (∀ y ∈ v, y ≤ Y ∧ y ∈ S) ∧
        ((v.sum : ℕ) : ZMod d) = w.sum
  | [], _ => ⟨[], rfl, by simp, by simp⟩
  | c :: w, hw => by
    obtain ⟨y, hyY, hyS, hyc⟩ := mem_rowResidues_iff.mp (hw c List.mem_cons_self)
    obtain ⟨v, hv, hvm, hvs⟩ :=
      exists_members_of_rowWord w fun c' hc' => hw c' (List.mem_cons_of_mem _ hc')
    refine ⟨y :: v, by simp [hv], fun z hz => ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hyY, hyS⟩
      · exact hvm z hz
    · rw [List.sum_cons, List.sum_cons, Nat.cast_add, hyc, hvs]

/-- **Omission.** If the fiber at label `r` modulo `d` through `Y` is half full and
`(k + 2) Y ≤ n ∉ S`, the sums of at most `k` labels of the row modulo `d` through `Y` miss
`n - 2r`: a hit lifts to members summing to at most `k Y`, and the rest of `n`, at least `2Y`
and of label `2r`, is in `S` by the doubled fiber. -/
theorem not_wordSum_of_halfFull {S : AddSubmonoid ℕ} {n x d Y k : ℕ} (hn : n ∉ S) (hxS : x ∈ S)
    (hx : 0 < x) (hd : 0 < d) (hdx : d ∣ x) {r : ZMod d}
    (hcard : x / d < 2 * (windowFiber S x d Y r).card) (hY : (k + 2) * Y ≤ n) :
    ¬ WordSum (rowResidues S d Y) k ((n : ZMod d) - (r + r)) := by
  rintro ⟨w, hlen, hw, hsum⟩
  obtain ⟨v, hv, hvm, hvs⟩ := exists_members_of_rowWord w hw
  have hvY : v.sum ≤ k * Y := by
    have := List.sum_le_length_nsmul v Y fun y hy => (hvm y hy).1
    rw [smul_eq_mul, hv] at this
    exact this.trans (Nat.mul_le_mul_right Y hlen)
  have hY' : k * Y + 2 * Y ≤ n := by rwa [← add_mul]
  generalize k * Y = m at hvY hY'
  have hvn : v.sum ≤ n := by omega
  have hzS : n - v.sum ∈ S := by
    refine mem_of_halfFull_windowFiber hxS hx hd hdx hcard ?_ (by omega)
    rw [Nat.cast_sub hvn, hvs, hsum]
    ring
  have := S.add_mem hzS (S.list_sum_mem fun y hy => (hvm y hy).2)
  rw [Nat.sub_add_cancel hvn] at this
  exact hn this

/-- **Kneser at a prime order.** A set of labels with zero whose sums of at most `k ≥ 1` labels
miss a residue modulo a prime `p` has `k (|A| - 1) + 2 ≤ p`. -/
theorem card_le_of_not_wordSum_prime {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    {A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ A) {c : ZMod p} (hc : ¬ WordSum A k c) :
    k * (A.card - 1) + 2 ≤ p := by
  classical
  let : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨e, hep, -, -, -, -, hrank, -⟩ :=
    kneserZModQuotient p k (fun _ => A) hk fun _ => ⟨0, h0⟩
  have hsum := hrank c fun h => hc ((mem_sumFinset_iff_wordSum h0).mp h)
  have hj : 1 ≤ A.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hsub : k * (A.card - 1) + k = k * A.card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  rcases hp.out.eq_one_or_self_of_dvd e hep with rfl | rfl
  · -- Modulo 1 every image is the one residue, so the sum of the ranks is `k`.
    have hone : (A.image (ZMod.cast : ZMod p → ZMod 1)).card = 1 :=
      le_antisymm ((Finset.card_le_univ _).trans (by simp))
        (Finset.card_pos.mpr (Finset.image_nonempty.mpr ⟨0, h0⟩))
    simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsum
    omega
  · simp only [ZMod.cast_id', Finset.image_id, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum
    omega

/-- **Aperiodic at a prime order.** Sums of at most `k` labels that miss a residue modulo a
prime are aperiodic: the multiples of a nonzero period of the sums, which contain zero, are every
residue. -/
theorem aperiodic_of_not_wordSum_prime {p k : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)}
    {c : ZMod p} (hc : ¬ WordSum A k c) (g : ZMod p)
    (hg : ∀ y, WordSum A k y → WordSum A k (g + y)) : g = 0 := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  by_contra hg0
  have hmul : ∀ m : ℕ, WordSum A k (m * g) := by
    intro m
    induction m with
    | zero => exact ⟨[], by simp, by simp, by simp⟩
    | succ m ih =>
      have := hg _ ih
      rwa [show g + m * g = ((m + 1 : ℕ) : ZMod p) * g by push_cast; ring] at this
  apply hc
  have := hmul (c * g⁻¹).val
  rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hg0, mul_one] at this

/-- A label whose fiber through `Y` is nonempty is in the row through `Y`. -/
theorem mem_rowResidues_of_windowFiber {S : AddSubmonoid ℕ} {x d Y : ℕ} {r : ZMod d}
    (h : 0 < (windowFiber S x d Y r).card) : r ∈ rowResidues S d Y := by
  classical
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h
  obtain ⟨hzW, hzr, hzS⟩ := Finset.mem_filter.mp hz
  exact mem_rowResidues_iff.mpr ⟨z, (Shared.mem_lastWindow.mp hzW).1, hzS, hzr⟩

/-- **Aperiodic quotient of missed sums.** If the sums of at most `k ≥ 1` labels of `A ∋ 0`
miss `c` modulo `d`, then for some `e ∣ d` the image of `A` modulo `e` is a support of arity `k`
whose sums miss the image of `c`. -/
theorem exists_supportQuotient {d k : ℕ} [NeZero d] (hk : 1 ≤ k) {A : Finset (ZMod d)}
    (h0 : (0 : ZMod d) ∈ A) {c : ZMod d} (hc : ¬ WordSum A k c) :
    ∃ e : ℕ, e ∣ d ∧ 0 < e ∧ Support e k (A.image (ZMod.cast : ZMod d → ZMod e)) ∧
      ¬ WordSum (A.image (ZMod.cast : ZMod d → ZMod e)) k (ZMod.cast c) := by
  obtain ⟨e, hed, he, hpre, hap, -, hrank, -⟩ :=
    kneserZModQuotient d k (fun _ => A) hk fun _ => ⟨0, h0⟩
  have : NeZero e := ⟨he.ne'⟩
  have hB0 : (0 : ZMod e) ∈ A.image (ZMod.cast : ZMod d → ZMod e) :=
    Finset.mem_image.mpr ⟨0, h0, ZMod.cast_zero⟩
  have hmiss : c ∉ OpenMathAgents.sumFinset (fun _ : Fin k => A) :=
    fun h => hc ((mem_sumFinset_iff_wordSum h0).mp h)
  have hmisse : ¬ WordSum (A.image (ZMod.cast : ZMod d → ZMod e)) k (ZMod.cast c) := fun h =>
    hmiss ((hpre c).mpr ((mem_sumFinset_iff_wordSum hB0).mpr h))
  have hsum := hrank c hmiss
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hj : 1 ≤ (A.image (ZMod.cast : ZMod d → ZMod e)).card := Finset.card_pos.mpr ⟨0, hB0⟩
  have hsub : k * ((A.image (ZMod.cast : ZMod d → ZMod e)).card - 1) + k =
      k * (A.image (ZMod.cast : ZMod d → ZMod e)).card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  refine ⟨e, hed, he, ⟨hB0, by omega, fun g hg => hap g ?_⟩, hmisse⟩
  have hsub : g +ᵥ OpenMathAgents.sumFinset
      (fun _ : Fin k => A.image (ZMod.cast : ZMod d → ZMod e)) ⊆
        OpenMathAgents.sumFinset (fun _ : Fin k => A.image (ZMod.cast : ZMod d → ZMod e)) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_vadd_finset.mp hy
    exact (mem_sumFinset_iff_wordSum hB0).mpr (hg z ((mem_sumFinset_iff_wordSum hB0).mp hz))
  exact Finset.eq_of_subset_of_card_le hsub (Finset.card_vadd_finset g _).ge

/-- **Small dividing orders are hit.** At an order `2 ≤ e ≤ k + 2` dividing `n`, the sums of at
most `k` labels of a set containing `r` hit `n - 2r`: `e - 2` copies of `r` sum to `-2r`. -/
theorem wordSum_sub_two_of_dvd {e k : ℕ} (he : 2 ≤ e) (hek : e ≤ k + 2) {A : Finset (ZMod e)}
    {r : ZMod e} (hr : r ∈ A) {n : ℕ} (hen : e ∣ n) : WordSum A k ((n : ZMod e) - (r + r)) := by
  refine ⟨List.replicate (e - 2) r, by rw [List.length_replicate]; omega, fun c hc => by
    rw [List.eq_of_mem_replicate hc]
    exact hr, ?_⟩
  rw [List.sum_replicate, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff n e).mpr hen, Nat.cast_sub he,
    ZMod.natCast_self]
  push_cast
  ring

section Profile

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- **Omission along a profile.** If along the ultrafilter `d` divides the least positive
members and the fiber at a label `r` modulo `d` through `t n` is half full, with
`(k + 2) t ≤ 1`, the sums of at most `k` labels of the row modulo `d` through `t n` miss the
target less `2r`. -/
theorem eventually_not_wordSum_of_halfFull (hP : StandingProfile U S P a) (ht : 0 ≤ t)
    {d k : ℕ} (hd : 0 < d) (hkt : ((k : ℝ) + 2) * t ≤ 1) {r : ZMod d}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d < 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card) :
    ∀ᶠ n : ℕ in U, ¬ WordSum (rowResidues (S n) d ⌊t * n⌋₊) k ((n : ZMod d) - (r + r)) := by
  filter_upwards [hfib, hP.omits] with n ⟨hx, hdx, hcard⟩ hn
  have hY : (k + 2) * ⌊t * n⌋₊ ≤ n := by
    have hfl := Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg n))
    have : (((k + 2) * ⌊t * n⌋₊ : ℕ) : ℝ) ≤ n := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hfl (by positivity : (0 : ℝ) ≤ k + 2),
        mul_le_mul_of_nonneg_right hkt (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast this
  exact not_wordSum_of_halfFull hn (leastPositive_mem hx) hx hd hdx hcard hY

/-- **Labels of a half-full fiber at a prime order.** If along the ultrafilter a prime `p`
divides the least positive members and the fiber at a label `r` modulo `p` through `t n` is
half full, with `(k + 2) t ≤ 1` and `k ≥ 1`, the row `A` modulo `p` through `t n` has
`k (|A| - 1) + 2 ≤ p`. -/
theorem eventually_card_le_of_halfFull (hP : StandingProfile U S P a) (ht : 0 ≤ t) {p k : ℕ}
    [hp : Fact p.Prime] (hk : 1 ≤ k) (hkt : ((k : ℝ) + 2) * t ≤ 1) {r : ZMod p}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p < 2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card) :
    ∀ᶠ n : ℕ in U, k * ((rowResidues (S n) p ⌊t * n⌋₊).card - 1) + 2 ≤ p :=
  (eventually_not_wordSum_of_halfFull hP ht hp.out.pos hkt hfib).mono fun _ hmiss =>
    card_le_of_not_wordSum_prime hk (zero_mem_rowResidues _ _ _) hmiss

/-- Along an ultrafilter, either every fiber modulo `d` through `t n` is at most half full, or a
fixed label has a half-full fiber. -/
theorem sparse_or_exists_halfFull (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (t : ℝ) (d : ℕ)
    [NeZero d] :
    (∀ᶠ n : ℕ in U, ∀ r : ZMod d,
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card ≤ leastPositive (S n) / d) ∨
    ∃ r : ZMod d, ∀ᶠ n : ℕ in U,
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card := by
  rcases U.em (fun n => ∀ r : ZMod d,
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card ≤
        leastPositive (S n) / d) with hsparse | hdense
  · exact Or.inl hsparse
  refine Or.inr ?_
  have hex (n : ℕ) : ∃ r : ZMod d, (¬ ∀ r : ZMod d,
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card ≤
        leastPositive (S n) / d) → leastPositive (S n) / d <
          2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card := by
    by_cases h : ∀ r : ZMod d,
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card ≤ leastPositive (S n) / d
    · exact ⟨0, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨r, hr⟩ := h
      exact ⟨r, fun _ => hr⟩
  choose R hR using hex
  obtain ⟨r, hr⟩ := Shared.exists_eventually_eq_of_finite U R
  exact ⟨r, (hdense.and hr).mono fun n h => h.2 ▸ hR n h.1⟩

/-! ## The two-class bound -/

/-- With labels within `{0, r}` for `r ≠ 0`, the masses sum to those of `0` and `r`. -/
theorem sum_eq_of_twoLabels {p : ℕ} [NeZero p] {A : Finset (ZMod p)} {b r : ZMod p}
    {μ : ZMod p → ℝ} (hrows : PackingRows p A b t μ) (hA : A ⊆ {0, r}) (hr0 : r ≠ 0) :
    ∑ c, μ c = μ 0 + μ r := by
  rw [← Finset.sum_pair (f := μ) (Ne.symm hr0)]
  exact (Finset.sum_subset (Finset.subset_univ _) fun c _ hc =>
    hrows.zero_of_notMem c fun hcA => hc (hA hcA)).symm

/-- **Two labels modulo 9.** Masses with the packing rows of labels within `{0, c}` modulo 9
and a target 3 or 6 are at most `t` when `t ≤ 1/6`: the double of `c` is not a label, so `c`
is sparse, and a dense zero label meets the target in `m = 1, 2, 3` or `6` copies of `c`. -/
theorem sum_le_twoLabels_nine {A : Finset (ZMod 9)} {b c : ZMod 9} {t : ℝ} {μ : ZMod 9 → ℝ}
    (hrows : PackingRows 9 A b t μ) (hA : A ⊆ {0, c}) (hc0 : c ≠ 0) (hb : b = 3 ∨ b = 6)
    (ht : t ≤ 1 / 6) : ∑ r, μ r ≤ t := by
  rw [sum_eq_of_twoLabels hrows hA hc0]
  have hμ0 := hrows.le 0
  have hμc := hrows.nonneg c
  by_cases hcA : c ∈ A
  swap
  · rw [hrows.zero_of_notMem c hcA]
    linarith
  -- The double of `c` is not a label, so `c` is sparse.
  have hcc : c + c ∉ A := by
    intro hin
    rcases Finset.mem_insert.mp (hA hin) with h | h
    · exact hc0 ((by decide : ∀ y : ZMod 9, y + y = 0 → y = 0) c h)
    · exact hc0 (by simpa using Finset.mem_singleton.mp h)
  have hcsparse := hrows.closure [c, c] (by simp [hcA]) (by simpa using hcc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at hcsparse
  push_cast at hcsparse
  by_cases hdense : t < 2 * μ 0
  swap
  · linarith
  -- A dense zero label meets the target in `m` copies of `c`.
  have hrow (m : ℕ) (hm : (m : ZMod 9) * c = b) : 2 * μ 0 + m * μ c + 1 ≤ (m + 2) * t := by
    have := hrows.zero hdense (List.replicate m c) (fun y hy => by
      rw [List.eq_of_mem_replicate hy]
      exact hcA) (by rw [List.sum_replicate, nsmul_eq_mul, hm])
    simpa only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul]
      using this
  rcases (by decide : ∀ y z : ZMod 9, y ≠ 0 → z = 3 ∨ z = 6 →
      (1 : ℕ) * y = z ∨ (2 : ℕ) * y = z ∨ (3 : ℕ) * y = z ∨ (6 : ℕ) * y = z) c b hc0 hb with
    h | h | h | h
  · have := hrow 1 h
    push_cast at this
    linarith
  · have := hrow 2 h
    push_cast at this
    linarith
  · have := hrow 3 h
    push_cast at this
    linarith
  · have := hrow 6 h
    push_cast at this
    linarith

/-- With labels within `{0, r}` modulo a prime `p ≥ 3`, the label `r ≠ 0` is sparse: its double
is not a label, so the closure row of `r + r` gives `2 μ r ≤ t`. -/
theorem two_mul_le_of_twoLabels {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {A : Finset (ZMod p)}
    {b r : ZMod p} {μ : ZMod p → ℝ} (hrows : PackingRows p A b t μ) (hA : A ⊆ {0, r})
    (hr0 : r ≠ 0) : 2 * μ r ≤ t := by
  by_cases hrA : r ∈ A
  swap
  · rw [hrows.zero_of_notMem r hrA]
    linarith [hrows.nonneg 0, hrows.le 0]
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    exact_mod_cast this
  have hrr : r + r ∉ A := by
    intro hin
    rcases Finset.mem_insert.mp (hA hin) with hrr0 | hrr0
    · rw [← two_mul] at hrr0
      exact hr0 ((mul_eq_zero.mp hrr0).resolve_left h2)
    · exact hr0 (by simpa using Finset.mem_singleton.mp hrr0)
  have hrsparse := hrows.closure [r, r] (by simp [hrA]) (by simpa using hrr)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at hrsparse
  push_cast at hrsparse
  linarith

/-- **Two labels.** At a prime `p ≥ 3`, masses with the packing rows of labels within `{0, r}`
and a nonzero target are at most `2t - 1/(p - 1)` when `1/(p - 1) ≤ t`. -/
theorem sum_le_twoLabels {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {A : Finset (ZMod p)}
    {b r : ZMod p} {μ : ZMod p → ℝ} (hrows : PackingRows p A b t μ) (hA : A ⊆ {0, r})
    (hr0 : r ≠ 0) (hb : b ≠ 0) (ht : 1 / ((p : ℝ) - 1) ≤ t) :
    ∑ c, μ c ≤ 2 * t - 1 / ((p : ℝ) - 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have hq0 : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have hq : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp1
  rw [sum_eq_of_twoLabels hrows hA hr0]
  have hμ0 := hrows.le 0
  have hrsparse := two_mul_le_of_twoLabels hp3 hrows hA hr0
  by_cases hdense : t < 2 * μ 0
  swap
  · linarith
  by_cases hrA : r ∈ A
  swap
  · rw [hrows.zero_of_notMem r hrA]
    linarith
  -- A dense zero label meets the target in the least `m ≤ p - 1` copies of `r`.
  obtain ⟨m, hm⟩ : ∃ m, m = (b * r⁻¹).val := ⟨_, rfl⟩
  have hmb : (m : ZMod p) * r = b := by
    rw [hm, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at hmb
    exact hb hmb.symm
  have hmp : (m : ℝ) ≤ (p : ℝ) - 1 := by
    have : m + 1 ≤ p := by
      rw [hm]
      exact ZMod.val_lt _
    have : ((m : ℝ) + 1) ≤ p := by exact_mod_cast this
    linarith
  have hrow := hrows.zero hdense (List.replicate m r) (fun c hc => by
    rw [List.eq_of_mem_replicate hc]
    exact hrA) (by rw [List.sum_replicate, nsmul_eq_mul, hmb])
  simp only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] at hrow
  have hμr := hrows.nonneg r
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · obtain rfl : m = 1 := by omega
    push_cast at hrow
    linarith
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hge
    have hmq : (m : ℝ) * (1 / ((p : ℝ) - 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      exact hmp
    have key : (m : ℝ) * (μ 0 + μ r) ≤ m * (2 * t - 1 / ((p : ℝ) - 1)) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ m - 2 by linarith) (show (0 : ℝ) ≤ t - μ 0 by linarith)]
    exact le_of_mul_le_mul_left key (by linarith)

/-- **Two labels at the target zero.** At a prime `p ≥ 3`, masses with the packing rows of
labels within `{0, r}` and the target zero are at most `t` when `t ≤ 1`: the empty word hits the
target, so a dense zero label would need `2 μ 0 + 1 ≤ 2t`. -/
theorem sum_le_twoLabels_of_zero {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {A : Finset (ZMod p)}
    {r : ZMod p} {μ : ZMod p → ℝ} (hrows : PackingRows p A 0 t μ) (hA : A ⊆ {0, r})
    (hr0 : r ≠ 0) (ht1 : t ≤ 1) : ∑ c, μ c ≤ t := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [sum_eq_of_twoLabels hrows hA hr0]
  have hrsparse := two_mul_le_of_twoLabels hp3 hrows hA hr0
  have h0 : 2 * μ 0 ≤ t := by
    by_contra hdense
    push Not at hdense
    have hrow := hrows.zero hdense [] (by simp) (by simp)
    simp only [List.map_nil, List.sum_nil, List.length_nil] at hrow
    push_cast at hrow
    linarith [hrows.le 0]
  linarith

/-- **Two labels along a profile.** If along the ultrafilter a prime `p` divides the least
positive members and the row modulo `p` through `t n` has at most two labels, the label masses
at a cutoff `t` above the scale have the packing rows of labels within `{0, r}` for some
`r ≠ 0`, at the eventual target label `b`, and sum to `p P(t)`. -/
theorem exists_twoLabels (hP : StandingProfile U S P a) (hat : a ≤ t) (ht0 : 0 ≤ t) {p : ℕ}
    [hp : Fact p.Prime]
    (hrow : ∀ᶠ n : ℕ in U, p ∣ leastPositive (S n) ∧ (rowResidues (S n) p ⌊t * n⌋₊).card ≤ 2) :
    ∃ (A : Finset (ZMod p)) (r b : ZMod p) (μ : ZMod p → ℝ), PackingRows p A b t μ ∧
      A ⊆ {0, r} ∧ r ≠ 0 ∧ (∀ᶠ n : ℕ in U, (n : ZMod p) = b) ∧ ∑ c, μ c = p * P t := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) p ⌊t * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht0 p
  obtain ⟨n, ⟨-, hcard⟩, hAn⟩ := (hrow.and hA).exists
  have h0 : (0 : ZMod p) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  rw [hAn] at hcard
  obtain ⟨r, hr, hr0⟩ : ∃ r : ZMod p, A ⊆ {0, r} ∧ r ≠ 0 := by
    by_cases hex : ∃ r ∈ A, r ≠ 0
    · obtain ⟨r, hrA, hr0⟩ := hex
      have heq : ({0, r} : Finset (ZMod p)) = A := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hrA))
        (by rw [Finset.card_pair (Ne.symm hr0)]; exact hcard)
      exact ⟨r, heq.ge, hr0⟩
    · push Not at hex
      exact ⟨1, fun c hc => by simp [hex c hc], one_ne_zero⟩
  exact ⟨A, r, b, μ, packingRows_of_profile hP hp.out.pos ht0 hat (hrow.mono fun _ h => h.1) hL
    hA hb, hr, hr0, hb, sum_labelMass hP.toIsProfile hL⟩

/-- **Two-class bound.** If along the ultrafilter a prime `p ≥ 3` divides the least positive
members and misses the targets, and the row modulo `p` through `t n` has at most two labels, the
profile at a cutoff `t ≥ 1/(p - 1)` above the scale is at most `(2t - 1/(p - 1))/p`. -/
theorem profile_le_twoClass (hP : StandingProfile U S P a) (hat : a ≤ t) {p : ℕ}
    [hp : Fact p.Prime] (hp3 : 3 ≤ p) (ht : 1 / ((p : ℝ) - 1) ≤ t)
    (hrow : ∀ᶠ n : ℕ in U, p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      (rowResidues (S n) p ⌊t * n⌋₊).card ≤ 2) :
    P t ≤ (2 * t - 1 / ((p : ℝ) - 1)) / p := by
  have hp0 : 0 < p := hp.out.pos
  have ht0 : 0 ≤ t := le_trans (div_nonneg zero_le_one (by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith)) ht
  obtain ⟨A, r, b, μ, hrows, hr, hr0, hb, hsum⟩ :=
    exists_twoLabels hP hat ht0 (hrow.mono fun _ h => ⟨h.1, h.2.2⟩)
  obtain ⟨n, hpn, hbn⟩ := ((hrow.mono fun _ h => h.2.1).and hb).exists
  have hb0 : b ≠ 0 := by
    rw [← hbn]
    exact fun h => hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
  have := sum_le_twoLabels hp3 hrows hr hr0 hb0 ht
  rw [hsum] at this
  rw [le_div_iff₀ (by exact_mod_cast hp0)]
  linarith

/-- **Two-class bound at a dividing prime.** If along the ultrafilter a prime `p ≥ 3` divides
the least positive members and the targets, and the row modulo `p` through `t n` has at most two
labels, the profile at a cutoff `t ≤ 1` above the scale is at most `t/p`. -/
theorem profile_le_twoClass_of_dvd (hP : StandingProfile U S P a) (hat : a ≤ t) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hrow : ∀ᶠ n : ℕ in U, p ∣ leastPositive (S n) ∧ p ∣ n ∧
      (rowResidues (S n) p ⌊t * n⌋₊).card ≤ 2) :
    P t ≤ t / p := by
  obtain ⟨A, r, b, μ, hrows, hr, hr0, hb, hsum⟩ :=
    exists_twoLabels hP hat ht0 (hrow.mono fun _ h => ⟨h.1, h.2.2⟩)
  obtain ⟨n, hpn, hbn⟩ := ((hrow.mono fun _ h => h.2.1).and hb).exists
  obtain rfl : b = 0 := by
    rw [← hbn]
    exact (ZMod.natCast_eq_zero_iff n p).mpr hpn
  have := sum_le_twoLabels_of_zero hp3 hrows hr hr0 ht1
  rw [hsum] at this
  rw [le_div_iff₀ (by exact_mod_cast hp.out.pos)]
  linarith

/-! ## Bands nine and eight -/

/-- **Band-nine exceptional fiber.** At a cutoff `t ≤ 1/9` above the scale, a half-full fiber at
a label `r` modulo `p = 13` or `17`, where `p` divides the least positive members and misses
the targets, leaves at most two labels in the row modulo `p` through `t n`, unless the profile
at `t` is at most `1/136`. -/
theorem band9_exceptional (hP : StandingProfile U S P a) (hat : a ≤ t) (ht : 0 ≤ t)
    (ht' : t ≤ 1 / 9) {p : ℕ} (hp : p = 13 ∨ p = 17) {r : ZMod p}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p < 2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card) :
    P t ≤ 1 / 136 ∨ ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊t * n⌋₊).card ≤ 2 := by
  classical
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hfib' : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p < 2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card :=
    hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hkt : ((7 : ℕ) + 2 : ℝ) * t ≤ 1 := by
    push_cast
    linarith
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) p ⌊t * n⌋₊
  by_cases htwo : A.card ≤ 2
  · exact Or.inr (hA.mono fun n hn => hn ▸ htwo)
  left
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht p
  obtain ⟨n, ⟨-, -, hpn, hcard⟩, hmiss, hcardA, hAn, hbn⟩ :=
    (hfib.and ((eventually_not_wordSum_of_halfFull hP ht hp0 hkt hfib').and
      ((eventually_card_le_of_halfFull hP ht (by norm_num) hkt hfib').and (hA.and hb)))).exists
  rw [hAn] at hmiss hcardA
  -- Three labels occur only at order 17.
  obtain rfl : p = 17 := by
    rcases hp with rfl | rfl
    · omega
    · rfl
  have h0 : (0 : ZMod 17) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  have hS : Support 17 7 A := ⟨h0, hcardA, aperiodic_of_not_wordSum_prime hmiss⟩
  -- The fiber at `r` is nonempty, so `r` is a label.
  have hrA : r ∈ A :=
    hAn ▸ mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by omega)
  have hb' : ∀ᶠ m : ℕ in U, (m : ZMod 17) = (n : ZMod 17) := hb.mono fun _ h => h.trans hbn.symm
  have hrows := (packingRows_of_profile hP hp0 ht hat (hfib.mono fun _ h => h.2.1) hL hA
    hb').mono h0 ht'
  have hshift := (shiftedRows_of_labelTail hP hp0 ht hL hA hb' (by linarith)
    (halfFull_labelTail hp0 ht hfib')).mono ht' (by linarith : 2 * t ≤ 2 * (1 / 9))
  have hsum := sum_le_of_shiftedLevelCap (fun c hcd hcl _ => by
      obtain rfl : c = 1 := ((Fact.out : (17).Prime).eq_one_or_self_of_dvd c hcd).resolve_right
        (by omega)
      exact band9_tripleCap) hpn hS (by omega) hrA hmiss hrows hshift
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  push_cast at hsum
  linarith

/-- **Band-eight exceptional fiber.** At a cutoff `t ≤ 1/8`, a half-full fiber at a label
modulo `p = 11` or `13`, where `p` divides the least positive members, leaves at most two
labels in the row modulo `p` through `t n`. -/
theorem band8_exceptional (hP : StandingProfile U S P a) (ht : 0 ≤ t) (ht' : t ≤ 1 / 8) {p : ℕ}
    (hp : p = 11 ∨ p = 13) {r : ZMod p}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p < 2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card) :
    ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊t * n⌋₊).card ≤ 2 := by
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
  have hkt : ((6 : ℕ) + 2 : ℝ) * t ≤ 1 := by
    push_cast
    linarith
  refine (eventually_card_le_of_halfFull hP ht (by norm_num) hkt hfib).mono fun n hn => ?_
  rcases hp with rfl | rfl <;> omega

/-! ## The exceptional branch at a cutoff of the band -/

/-- A half-full fiber through `t n` stays half full through every larger cutoff. -/
theorem eventually_halfFull_mono {t t' : ℝ} (htt : t ≤ t') {d : ℕ} {r : ZMod d}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      leastPositive (S n) / d < 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card) :
    ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      leastPositive (S n) / d < 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t' * n⌋₊ r).card :=
  hfib.mono fun n ⟨hx, hdx, hdn, hcard⟩ => ⟨hx, hdx, hdn, hcard.trans_le (Nat.mul_le_mul_left 2
    (windowFiber_card_mono_cutoff (leastPositive_mem hx) hx hdx
      (Nat.floor_le_floor (mul_le_mul_of_nonneg_right htt (Nat.cast_nonneg n))) r))⟩

/-- Rows with at most two labels through `t n` have at most two labels through every smaller
cutoff. -/
theorem eventually_card_le_two_mono {t t' : ℝ} (htt : t' ≤ t) {p : ℕ}
    (hrow : ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊t * n⌋₊).card ≤ 2) :
    ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊t' * n⌋₊).card ≤ 2 :=
  hrow.mono fun n hn => (Finset.card_le_card (rowResidues_mono (S n) p
    (Nat.floor_le_floor (mul_le_mul_of_nonneg_right htt (Nat.cast_nonneg n))))).trans hn

/-- **Two labels give the ramp.** If along the ultrafilter a prime `p ≥ 3` divides the least
positive members and misses the targets, and the row modulo `p` through `s n` has at most two
labels, the profile at a cutoff `s ≥ 1/(p - 1)` above the scale is at most the ramp of `p`. -/
theorem profile_le_primeRampScore (hP : StandingProfile U S P a) {s : ℝ} (has : a ≤ s) {p : ℕ}
    [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hs : 1 / ((p : ℝ) - 1) ≤ s)
    (hrow : ∀ᶠ n : ℕ in U, p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      (rowResidues (S n) p ⌊s * n⌋₊).card ≤ 2) :
    P s ≤ primeRampScore p s := by
  have hle := profile_le_twoClass hP has hp3 hs hrow
  have hramp := two_terms_le_primeRampScore (d := p) (by omega)
    ((div_nonneg zero_le_one (by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith)).trans hs)
  rw [Nat.cast_sub (by omega), Nat.cast_one, max_eq_right (by linarith)] at hramp
  linarith [show (2 * s - 1 / ((p : ℝ) - 1)) / p = (s + (s - 1 / ((p : ℝ) - 1))) / p by ring]

/-- **Band-nine exceptional branch at a cutoff.** A half-full fiber at the join `6/55` modulo a
missing `p = 13` or `17` dividing the least positive members bounds the profile at every cutoff
`1/10 ≤ s ≤ 1/9` above the scale by the ramp of `p`. Below the join the row at `s` is inside the
row at the join; above it the fiber stays half full. Three labels at 17 give at most
`1/136`, which is below the first two terms of the ramp. -/
theorem band9_exceptional_le (hP : StandingProfile U S P a) {s : ℝ} (has : a ≤ s)
    (hs : 1 / 10 ≤ s) (hs' : s ≤ 1 / 9) {p : ℕ} (hp : p = 13 ∨ p = 17) {r : ZMod p}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(6 / 55 : ℝ) * n⌋₊ r).card) :
    P s ≤ primeRampScore p s := by
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
  have hp3 : 3 ≤ p := by omega
  have hramp : 1 / ((p : ℝ) - 1) ≤ s := by
    rcases hp with rfl | rfl <;> norm_num <;> linarith
  -- The first two terms of the ramp exceed `1/136` on the band.
  have hfloor : 1 / 136 ≤ primeRampScore p s := by
    refine le_trans ?_ (two_terms_le_primeRampScore (d := p) (by omega) (by linarith))
    rw [Nat.cast_sub (by omega), Nat.cast_one, max_eq_right (by linarith),
      le_div_iff₀ (by positivity)]
    rcases hp with rfl | rfl <;> norm_num <;> linarith
  have hcases : P s ≤ 1 / 136 ∨ ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊s * n⌋₊).card ≤ 2 := by
    rcases le_total s (6 / 55) with hsu | hsu
    · rcases band9_exceptional hP (has.trans hsu) (by norm_num) (by norm_num) hp hfib with h | h
      · exact Or.inl ((profile_monotone hP.toIsProfile hsu).trans h)
      · exact Or.inr (eventually_card_le_two_mono hsu h)
    · exact band9_exceptional hP has (by linarith) hs' hp (eventually_halfFull_mono hsu hfib)
  rcases hcases with h | h
  · exact h.trans hfloor
  · exact profile_le_primeRampScore hP has hp3 hramp
      ((hfib.and h).mono fun n h => ⟨h.1.2.1, h.1.2.2.1, h.2⟩)

/-- **Band-eight exceptional branch at a cutoff.** A half-full fiber at the join `11/90` modulo a
missing `p = 11` or `13` dividing the least positive members bounds the profile at every cutoff
`1/9 ≤ s ≤ 1/8` above the scale by the ramp of `p`. -/
theorem band8_exceptional_le (hP : StandingProfile U S P a) {s : ℝ} (has : a ≤ s)
    (hs : 1 / 9 ≤ s) (hs' : s ≤ 1 / 8) {p : ℕ} (hp : p = 11 ∨ p = 13) {r : ZMod p}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(11 / 90 : ℝ) * n⌋₊ r).card) :
    P s ≤ primeRampScore p s := by
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
  have hramp : 1 / ((p : ℝ) - 1) ≤ s := by
    rcases hp with rfl | rfl <;> norm_num <;> linarith
  have htwo : ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊s * n⌋₊).card ≤ 2 := by
    rcases le_total s (11 / 90) with hsu | hsu
    · exact eventually_card_le_two_mono hsu (band8_exceptional hP (by norm_num) (by norm_num) hp
        (hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩))
    · exact band8_exceptional hP (by linarith) hs' hp
        ((eventually_halfFull_mono hsu hfib).mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)
  exact profile_le_primeRampScore hP has (by omega) hramp
    ((hfib.and htwo).mono fun n h => ⟨h.1.2.1, h.1.2.2.1, h.2⟩)

end Profile

end Erdos361
