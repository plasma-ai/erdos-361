module

public import Erdos361.UpperBound.Rows.Row0.Doubling
public import Erdos361.UpperBound.Rows.Row0.Prefix
import Erdos361.Certificates.Row0Doubled.Cover
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.PairCapAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The doubled-prefix cap at the row-zero cutoff

On multiples of `60060` with minimum scale `0 < a ≤ 2/45`, the prefix through the doubled
cutoff `7/15` has mass at most `56/459`. Without a saturated pair of minimum windows the
pairing of reversed windows gives `4/33`. A saturated pair gives an odd quotient missing the
target with a half-support of tails from height `7/15`. Order nine closes by its dual
certificates, and the orders from `17` by the rank receiver with its bounded and large-order
tables.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

open Certificates.Row0Doubled

/-- At order nine a saturated half-support bounds the doubled cutoff by `16/135`. -/
theorem doubled_order_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 60060 ∣ n) (ha₀ : 0 ≤ a)
    (ha : a ≤ 7 / 15) {b : ZMod 9} {C : Finset (ZMod 9)} {θ : ℕ → ℝ} (hb0 : b ≠ 0) (h0C : 0 ∈ C)
    (hCcard : 2 * C.card + 1 = 9) (hbC : b ∉ C + C) (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b)
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 9) ∈ C → 7 / 15 * n + θ n ≤ z → z ∈ S n) :
    P (7 / 15) ≤ 16 / 135 := by
  classical
  have hbCC (c₁ c₂ : ZMod 9) (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) : c₁ + c₂ ≠ b := fun h =>
    hbC (Finset.mem_add.mpr ⟨c₁, h₁, c₂, h₂, h⟩)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (by norm_num : (0 : ℝ) ≤ 7 / 15) 9
  have hμ0 := labelMass_nonneg hL
  obtain ⟨hempty, hpack, hii, hiii, -⟩ := Shared.pairCapRows U S P a (7 / 15) (7 / 15) 9 b C θ μ
    hP (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha h0C hθ hb htail hL.mass
  -- The nonzero labels of positive mass.
  set L := Finset.univ.filter (fun r : ZMod 9 => r ≠ 0 ∧ 0 < μ r) with hLdef
  have hmemL {r : ZMod 9} : r ∈ L ↔ r ≠ 0 ∧ 0 < μ r := by simp [hLdef]
  have hsumL : ∑ r, μ r = μ 0 + ∑ r ∈ L, μ r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    congr 1
    refine (Finset.sum_subset (fun r hr => Finset.mem_erase.mpr ⟨(hmemL.mp hr).1,
      Finset.mem_univ _⟩) fun r hr hrL => ?_).symm
    have hr0 := (Finset.mem_erase.mp hr).1
    have : ¬ 0 < μ r := fun h => hrL (hmemL.mpr ⟨hr0, h⟩)
    linarith [hμ0 r]
  have hLb (c : ZMod 9) (hc : c ∈ C) : b - c ∉ L := fun h => by
    have := (hmemL.mp h).2
    rw [hempty c hc] at this
    exact lt_irrefl 0 this
  -- A unit carries the target to `3`.
  obtain ⟨u, u', huu, hub⟩ := Shared.exists_normalizingUnit 9 (by simp) b hb0 fun _ => by
    obtain ⟨n, hn, hbn⟩ := (hclass.and hb).exists
    obtain ⟨m, rfl⟩ : 3 ∣ n := (by norm_num : 3 ∣ 60060).trans hn
    exact ⟨m, by rw [← hbn]; push_cast; ring⟩
  simp only [↓reduceIte] at hub
  have hu'u : u' * u = 1 := by rw [mul_comm]; exact huu
  have hcancel (x : ZMod 9) : u' * (u * x) = x := by rw [← mul_assoc, hu'u, one_mul]
  have hinj : Function.Injective (fun x : ZMod 9 => u * x) := fun x x' h => by
    rw [← hcancel x, ← hcancel x']
    exact congrArg (u' * ·) h
  have hu'b : u' * 3 = b := by rw [← hub, hcancel]
  have hpre {k : ℕ} (w : Fin k → ZMod 9) (hw : ∀ i, w i ∈ L.image (fun x => u * x))
      (i : Fin k) : u' * w i ∈ L := by
    obtain ⟨p, hp, hpw⟩ := Finset.mem_image.mp (hw i)
    rw [← hpw, hcancel]
    exact hp
  have hcert := nine_bound (C := C.image (fun x => u * x)) (Q := L.image (fun x => u * x))
    (μ := fun x => μ (u' * x))
    (Finset.mem_image.mpr ⟨0, h0C, mul_zero u⟩)
    (by rw [Finset.card_image_of_injective _ hinj]; exact hCcard)
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp hx'
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hy'
      apply hbCC c₁ c₂ hc₁ hc₂
      have := congrArg (u' * ·) hxy
      simp only [mul_sub, hu'b, hcancel] at this
      rw [← this]
      ring)
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', hxy⟩ := Finset.mem_image.mp hx'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy'
      apply hLb c hc
      have := congrArg (u' * ·) hxy
      simp only [mul_sub, hu'b, hcancel] at this
      rw [this]
      exact hp)
    (fun h0 => by
      obtain ⟨p, hp, hp0⟩ := Finset.mem_image.mp h0
      have := congrArg (u' * ·) hp0
      simp only [hcancel, mul_zero] at this
      exact (hmemL.mp hp).1 this)
    (fun x => hμ0 _)
    (fun x _ => by linarith [hpack (u' * x)])
    (fun k w hk _ hw hwC => by
      have hC' : b - ∑ i, u' * w i ∈ C := by
        obtain ⟨c, hc, hcw⟩ := Finset.mem_image.mp hwC
        have := congrArg (u' * ·) hcw
        simp only [mul_sub, hu'b, hcancel, Finset.mul_sum] at this
        rw [← this]
        exact hc
      exact hii k (fun i => u' * w i) hk (fun i => hmemL.mp (hpre w hw i)) hC')
    (fun k w hk _ hw hwb => by
      have hsumw : ∑ i, u' * w i = b := by rw [← Finset.mul_sum, hwb, hu'b]
      have := hiii k (fun i => u' * w i) hk (fun i => hmemL.mp (hpre w hw i)) hsumw
      rw [mul_zero]
      simpa using this)
  rw [Finset.sum_image fun x _ x' _ h => hinj h, mul_zero] at hcert
  simp only [hcancel] at hcert
  have hPs : ∑ r, μ r = 9 * P (7 / 15) := by exact_mod_cast sum_labelMass hP.toIsProfile hL
  rw [← hsumL, hPs] at hcert
  linarith

/-- At odd orders from `17` missing the target, a half-support of tails from height `7/15`
bounds the doubled cutoff by `56/459`. -/
theorem doubled_rank_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 60060 ∣ n) (ha : 0 ≤ a)
    {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)} (he : 17 ≤ e) (heOdd : Odd e) (hb0 : b ≠ 0)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (h0C : 0 ∈ C) (hCcard : 2 * C.card + 1 = e)
    (htail : ∀ c ∈ C, LabelTail U S e c (7 / 15)) :
    P (7 / 15) ≤ 56 / 459 := by
  have hmiss : ¬ e ∣ 60060 := by
    intro hdiv
    obtain ⟨n, hn, hnc⟩ := (hb.and hclass).exists
    exact hb0 (hn ▸ (ZMod.natCast_eq_zero_iff n e).mpr (hdiv.trans hnc))
  by_cases h199 : e ≤ 199
  · obtain ⟨i, rfl, hvalid⟩ := boundedIndex he h199 heOdd hmiss
    apply profile_le_of_halfSupport_boundedRankCaps hP (by norm_num) (by norm_num) ha
      (by norm_num) (by norm_num) (by norm_num) hb hclass C h0C hCcard htail i.arity
      hvalid.pairLower hvalid.repeatOK hvalid.pairOK
    intro ν hν
    unfold boundedRankReceiverEnvelope
    apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < i.e))).mpr
    simpa only [mul_comm] using hvalid.ceiling ν hν
  · have he201 : 201 ≤ e := by obtain ⟨k, hk⟩ := heOdd; omega
    exact profile_le_of_halfSupport_largeRankCap hP (by norm_num) (by norm_num) ha
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) he201 (by norm_num)
      heOdd hb (hclass.mono fun _ h => (by norm_num : 105 ∣ 60060).trans h) C h0C hCcard htail
      fun z hz => largeEnvelope hz.1 hz.2

/-- **The doubled-prefix cap.** On multiples of `60060` with minimum scale `0 < a ≤ 2/45`,
the prefix through `7/15` has mass at most `56/459`. -/
theorem doubled_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 60060 ∣ n) (ha : 0 < a)
    (ha' : a ≤ 2 / 45) : P (7 / 15) ≤ 56 / 459 := by
  by_cases hsat : ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ 2 * (u + v) ≤ 1 + a ∧
      u + v ≤ 7 / 15 + 3 * a / 2 ∧ a / 2 < windowMass P a u + windowMass P a v
  · obtain ⟨u, v, hu, huv, hbudget, hcutoff, hexcess⟩ := hsat
    obtain ⟨e, b, C, θ, -, hodd, hb0, h0C, hCcard, hbC, hθ, hev⟩ :=
      doubled_saturated hP hclass ha hu huv hbudget hcutoff hexcess
    have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hev.mono fun _ h => h.1
    have htail := hev.mono fun _ h => h.2.2
    have hmiss : ¬ e ∣ 60060 := by
      intro hdiv
      obtain ⟨n, hn, hnc⟩ := (hb.and hclass).exists
      exact hb0 (hn ▸ (ZMod.natCast_eq_zero_iff n e).mpr (hdiv.trans hnc))
    by_cases h17 : e < 17
    · have hsmall : ∀ e' < 17, e' % 2 = 1 → ¬ e' ∣ 60060 → e' = 9 := by decide
      obtain rfl := hsmall e h17 (Nat.odd_iff.mp hodd) hmiss
      exact (doubled_order_nine hP hclass ha.le (by linarith) hb0 h0C hCcard hbC hθ hb htail).trans
        (by norm_num)
    · exact doubled_rank_cap hP hclass ha.le (by omega) hodd hb0 hb h0C hCcard
        fun c hc => labelTail_of_error hP.le_atTop hθ (htail.mono fun _ h z hz hzc =>
          h z (hz ▸ hc) hzc.le)
  · push Not at hsat
    have hcap := doubled_unsaturated hP ha ha' fun u v hu hv hbudget hcutoff => by
      rcases le_total u v with huv | hvu
      · exact hsat u v hu huv hbudget hcutoff
      · rw [add_comm]
        exact hsat v u hv hvu (by linarith) (by linarith)
    linarith

/-- The doubled prefix through `7/30` lies in the prefix through `7/15` with its zero, so its
limiting mass is at most `P (7/15)`. -/
theorem doubled_prefix_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a D : ℝ}
    (hP : StandingProfile U S P a)
    (hD : Tendsto (fun n => ((fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊ +
      fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).card : ℝ) / n) U (𝓝 D)) :
    D ≤ P (7 / 15) := by
  classical
  have hone : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
  refine le_of_tendsto_of_tendsto hD
    (by simpa only [add_zero] using (hP.tendsto (7 / 15)).add hone)
    (Eventually.of_forall fun n => ?_)
  have h2E : 2 * ⌊(7 / 30 : ℝ) * n⌋₊ ≤ ⌊(7 / 15 : ℝ) * n⌋₊ := by
    apply Nat.le_floor
    have := Nat.floor_le (show 0 ≤ (7 / 30 : ℝ) * n by positivity)
    push_cast
    linarith
  have hmem {w : ℕ} (hw : w ∈ fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊) :
      w ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧ w ∈ S n := by
    simp only [fullPrefix, positivePrefix, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_Icc] at hw
    rcases hw with rfl | ⟨⟨_, hwE⟩, hwS⟩
    · exact ⟨Nat.zero_le _, (S n).zero_mem⟩
    · exact ⟨hwE, hwS⟩
  have hsub : fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊ + fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊ ⊆
      insert 0 ((Finset.Icc 1 ⌊(7 / 15 : ℝ) * n⌋₊).filter (· ∈ S n)) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨hxE, hxS⟩ := hmem hx
    obtain ⟨hyE, hyS⟩ := hmem hy
    rcases Nat.eq_zero_or_pos (x + y) with h0 | hpos
    · rw [h0]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, (S n).add_mem hxS hyS⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  simp only [prefixDensity, semigroupPrefixCard, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg n)

end Erdos361.Row0
