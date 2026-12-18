module

public import Erdos361.UpperBound.Shared.Statements
public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.PairCapAssembly
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Rows of a saturated half pair without spacing

The moving half-pair bound starts from a pair of cutoffs `u ≤ v` with `2(u + v) ≤ 1 + Y` whose
window masses exceed half a period. No spacing between `u` and `v` is assumed. The saturated
pair (`saturatedWindowPair_profile`) gives an odd index `e` that does not divide the class, a
target label `b` and the half-word `C` of size `(e - 1)/2`, with full tails on `C` from the
height `u + v - 3Y/2`. The short zero fiber is more than half full, so its double gives the
zero label a tail from `2u - Y`. The label masses through `s` then satisfy the packing, tail,
zero-class and receiver rows of `Shared.PairCapRows`, with the tail rows at any height
`c₀ ≥ u + v - 3Y/2` and the zero-class rows at the zero tail. The order-by-order bounds of the
pair cap start from these rows, and the rank inequality `pairRank` restates
`Shared.PairCapRank` at the tail height `c₀`.

Equal slots `u = v` have equal supports, since a label of the long slot that the short slot
misses has its whole fiber between the two cutoffs (`labelPeriod_le_of_saturated`). The rank
identity `2(|A| + |B|) = e + 1` then gives `e ≡ 3 (mod 4)` and `C = A + A`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T3

open Shared

/-- In a saturated window pair, a label of the long slot that the short slot misses has its whole
fiber in `(U, V]`. That fiber has fewer than half a label period of holes, so a label period is
at most twice `V - U`. -/
theorem labelPeriod_le_of_saturated {S : AddSubmonoid ℕ} {n y U V e : ℕ}
    {A B : Finset (ZMod e)} (hsat : SaturatedWindowPair S n y U V e A B) {c : ZMod e}
    (hcB : c ∈ B) (hcA : c ∉ A) : y / e ≤ 2 * (V - U) := by
  classical
  have hsub : windowFiber S y e V c ⊆ Finset.Ioc U V := by
    intro z hz
    simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
    obtain ⟨⟨hzV, -⟩, hzc, hzS⟩ := hz
    refine Finset.mem_Ioc.mpr ⟨?_, hzV⟩
    by_contra! hzU
    apply hcA
    rw [← hsat.shortProjection, rowResidues]
    refine Finset.mem_image.mpr ⟨(z : ZMod y), Finset.mem_image.mpr
      ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hzS⟩, rfl⟩, ?_⟩
    rw [ZMod.cast_natCast hsat.orderDvd, hzc]
  have hcard := (Finset.card_le_card hsub).trans (Nat.card_Ioc U V).le
  have hholes := hsat.holes
  have hle : windowHoles S y e V c ≤ ∑ c ∈ B, windowHoles S y e V c :=
    Finset.single_le_sum (f := fun c => windowHoles S y e V c) (fun _ _ => Nat.zero_le _) hcB
  unfold windowHoles at hle hholes
  omega

/-- **Saturated half-pair rows**. On an even class, a pair `u ≤ v` within the double budget
whose window masses exceed `Y / 2`, with tail height `u + v - 3Y/2 ≤ c₀`, gives an odd index
`e ∤ d`, a nonzero target label `b`, a half-word `C ∋ 0` of size `(e - 1)/2` missing `b` in
its double, full tails on `C` from `c₀`, and label masses `μ` through `s` with `e P(s) = ∑ μ`.
Equal slots give `C = A + A` for a slot support `A ∋ 0` of size `(e + 1)/4`, so
`e ≡ 3 (mod 4)`. The labels `b - C` are empty, every mass is at most `s - a`, and the tail
rows at `c₀`, the zero-class rows at the zero tail `max(s, 2u - Y)` and at the tail `c₀` of
`0 ∈ C`, and the receiver rows hold. -/
theorem pairExcess_rows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {y : ℕ → ℕ} {Y u v s c₀ : ℝ} {d : ℕ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, d ∣ n) (hd2 : 2 ∣ d) (hy : IsActualPeriod U S y Y) (hu : 0 ≤ u)
    (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) (htail : u + v - 3 * Y / 2 ≤ c₀) (hc₀ : 0 ≤ c₀)
    (hs : 0 < s) (hs2 : s < 1 / 2) (hsc : s < 1 - c₀) (has : a ≤ s)
    (hgt : Y / 2 < windowMass P Y u + windowMass P Y v) :
    ∃ (e : ℕ) (_ : NeZero e) (b : ZMod e) (C : Finset (ZMod e)) (θ : ℕ → ℝ) (μ : ZMod e → ℝ),
      Odd e ∧ (u = v → e % 4 = 3 ∧ ∃ A : Finset (ZMod e), (0 : ZMod e) ∈ A ∧ C = A + A ∧
        4 * A.card = e + 1) ∧ ¬ e ∣ d ∧ b ≠ 0 ∧ (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      (0 : ZMod e) ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      Tendsto (fun n => θ n / n) U (𝓝 0) ∧
      (∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → c₀ * n + θ n ≤ z → z ∈ S n) ∧
      (∀ r, Tendsto (fun n => (e * (labelMembers (S n) ⌊s * n⌋₊ e r).card : ℝ) / n) U
        (𝓝 (μ r))) ∧
      (∀ r, 0 ≤ μ r) ∧ P s * e = ∑ r, μ r ∧
      (∀ c ∈ C, μ (b - c) = 0) ∧ (∀ r, μ r ≤ s - a) ∧
      (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
        b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + c₀) ∧
      (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
        ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1) + max 0 (2 * u - Y - s)) ∧
      (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
        ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1) + max 0 (c₀ - s)) ∧
      ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
        ∑ i, w i = b → (∃ i, w i ∈ C) →
        ∑ i, μ (w i) ≤ k * s - 1 + max 0 (c₀ - s) + max 0 (1 - (k - 1) * s - a) := by
  classical
  have hl := hP.le_atTop
  -- The saturated pair and its tails.
  obtain ⟨e, b, A, B, Uc, Vc, θ, -, he0, heodd, -, hb0, h0A, hAB, hmiss, hrank, hhalfRank, hUlim,
      hVlim, hθ, hev⟩ := saturatedWindowPair_profile hP
    (hd.mono fun n h => even_iff_two_dvd.mpr (hd2.trans h)) hy hu huv hbud
    (show windowMass P Y u + windowMass P Y v =
      Y / 2 + (windowMass P Y u + windowMass P Y v - Y / 2) by ring) (by linarith)
  have heZ : NeZero e := ⟨he0.ne'⟩
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hev.mono fun _ h => h.1
  have hed : ¬ e ∣ d := fun hed => by
    obtain ⟨n, hdn, hbn⟩ := (hd.and hb).exists
    exact hb0 (by rw [← hbn, ZMod.natCast_eq_zero_iff]; exact hed.trans hdn)
  -- Equal slots have equal supports, so `4 |A| = e + 1`.
  have hmod : u = v → e % 4 = 3 ∧ ∃ A' : Finset (ZMod e), (0 : ZMod e) ∈ A' ∧ A + B = A' + A' ∧
      4 * A'.card = e + 1 := by
    rintro rfl
    have hBA : B ⊆ A := by
      intro c hcB
      by_contra hcA
      have hle : ∀ᶠ n : ℕ in U, (y n : ℝ) / n ≤
          e * (2 * |(Vc n : ℝ) / n - (Uc n : ℝ) / n| + 1 / n) := by
        filter_upwards [hev, hl (eventually_gt_atTop 0)] with n hn hn0
        have hper := labelPeriod_le_of_saturated hn.2.1 hcB hcA
        have hlt : y n < e * (2 * (Vc n - Uc n) + 1) :=
          (Nat.lt_mul_div_succ (y n) he0).trans_le (Nat.mul_le_mul_left e (by omega))
        have hsub : ((Vc n - Uc n : ℕ) : ℝ) ≤ |(Vc n : ℝ) - Uc n| := by
          rcases le_total (Uc n) (Vc n) with h | h
          · rw [Nat.cast_sub h]
            exact le_abs_self _
          · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
            exact abs_nonneg _
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hlt' : (y n : ℝ) ≤ e * (2 * |(Vc n : ℝ) - Uc n| + 1) := by
          have h := (Nat.cast_lt (α := ℝ)).mpr hlt
          push_cast at h
          nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
        rw [← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn']
        have : (e : ℝ) * (2 * (|(Vc n : ℝ) - Uc n| / n) + 1 / n) * n =
            e * (2 * |(Vc n : ℝ) - Uc n| + 1) := by
          field_simp
        linarith
      have hlim : Tendsto (fun n : ℕ => (e : ℝ) * (2 * |(Vc n : ℝ) / n - (Uc n : ℝ) / n| + 1 / n))
          U (𝓝 (e * (2 * |u - u| + 0))) :=
        tendsto_const_nhds.mul (((hVlim.sub hUlim).abs.const_mul 2).add
          ((tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hl))
      have := le_of_tendsto_of_tendsto hy.tendsto hlim hle
      simp only [sub_self, abs_zero, mul_zero, add_zero] at this
      linarith [hy.pos]
    have hAB' : A = B := Finset.Subset.antisymm hAB hBA
    rw [← hAB'] at hrank ⊢
    exact ⟨by omega, A, h0A, rfl, by omega⟩
  have h0C : (0 : ZMod e) ∈ A + B := by simpa using Finset.add_mem_add h0A (hAB h0A)
  have htailC : ∀ᶠ n in (U : Filter ℕ), ∀ z : ℕ, (z : ZMod e) ∈ A + B →
      c₀ * n + θ n ≤ z → z ∈ S n := by
    filter_upwards [hev] with n hn z hz hzh
    refine hn.2.2 z hz (le_trans ?_ hzh)
    have := mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg (α := ℝ) n)
    linarith
  -- The label masses through `s`.
  have hEn (n : ℕ) : ⌊s * n⌋₊ ≤ n :=
    Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hmass (r : ZMod e) : ∃ m : ℝ, 0 ≤ m ∧ m ≤ e ∧ Tendsto (fun n =>
      (e * (labelMembers (S n) ⌊s * n⌋₊ e r).card : ℝ) / n) U (𝓝 m) := by
    refine boundedTendsto U
      (fun n => (e * (labelMembers (S n) ⌊s * n⌋₊ e r).card : ℝ) / n) 0 e
      (Eventually.of_forall fun n => ⟨by positivity, ?_⟩)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcard : (labelMembers (S n) ⌊s * n⌋₊ e r).card ≤ n := by
      refine (Finset.card_le_card fun z hz => ?_).trans ((Nat.card_Icc 1 n).le.trans (by omega))
      obtain ⟨h1, hzE, -⟩ := mem_labelMembers.mp hz
      exact Finset.mem_Icc.mpr ⟨h1, hzE.trans (hEn n)⟩
    rw [div_le_iff₀ hn']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Nat.cast_nonneg e)
  choose μ hμ0 hμe hμ using hmass
  clear hμe
  obtain ⟨hempty, hpack, hii, hiiiC, hiv⟩ := pairCapRows U S P a s c₀ e b (A + B) θ μ hP he0 hs
    hsc hc₀ has h0C hθ hb htailC hμ
  -- `e P(s)` is the total label mass.
  have hPs : P s * e = ∑ r, μ r := by
    refine tendsto_nhds_unique (((hP.tendsto s).mul_const (e : ℝ)).congr fun n => ?_)
      ((tendsto_finsetSum _ fun r _ => hμ r).congr fun n => (Finset.sum_div _ _ _).symm)
    simp only [prefixDensity]
    rw [← Finset.mul_sum, ← Nat.cast_sum, sum_card_labelMembers]
    ring
  -- The short zero fiber is more than half full, so the zero label has a tail from `2u - Y`.
  have hzero : LabelTail U S e (0 + 0) (2 * u - Y) := by
    refine labelTail_of_halfFullWindow hl he0 hy hUlim ?_
    filter_upwards [hev] with n hn
    obtain ⟨-, hsat, -⟩ := hn
    have hle : windowHoles (S n) (y n) e (Uc n) 0 ≤ ∑ c ∈ A, windowHoles (S n) (y n) e (Uc n) c :=
      Finset.single_le_sum (f := fun c => windowHoles (S n) (y n) e (Uc n) c)
        (fun _ _ => Nat.zero_le _) h0A
    have hholes := hsat.holes
    have hfib := card_windowFiber_le_div (S := S n) he0 hsat.orderDvd (Uc n) 0
    unfold windowHoles at hle hholes
    exact ⟨hsat.orderDvd, by omega⟩
  -- The zero-class rows at the zero tail, with any positive slack.
  have hiii (k : ℕ) (w : Fin k → ZMod e) (hk : 1 ≤ k) (hw : ∀ i, w i ≠ 0 ∧ 0 < μ (w i))
      (hwb : ∑ i, w i = b) :
      μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1) + max 0 (2 * u - Y - s) := by
    have hz₀ : max s (2 * u - Y) < 1 - s := max_lt (by linarith) (by linarith)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ε', hε'0, hε'ε, hε'1⟩ : ∃ ε', 0 < ε' ∧ ε' ≤ ε ∧ max s (2 * u - Y) + ε' < 1 - s :=
      ⟨min ε ((1 - s - max s (2 * u - Y)) / 2), lt_min hε (by linarith), min_le_left _ _,
        by linarith [min_le_right ε ((1 - s - max s (2 * u - Y)) / 2)]⟩
    have htail0 : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ z : ℕ, (z : ZMod e) ∈ ({0} : Finset (ZMod e)) →
        (max s (2 * u - Y) + ε') * n + (fun _ => (0 : ℝ)) n ≤ z → z ∈ S n := by
      filter_upwards [hzero ε' hε'0] with n hn z hz hzh
      refine hn z (by simpa using hz) (le_trans ?_ hzh)
      have := mul_le_mul_of_nonneg_right
        (show 2 * u - Y + ε' ≤ max s (2 * u - Y) + ε' by linarith [le_max_right s (2 * u - Y)])
        (Nat.cast_nonneg (α := ℝ) n)
      linarith
    obtain ⟨-, -, -, hiiiε, -⟩ := pairCapRows U S P a s (max s (2 * u - Y) + ε') e b {0}
      (fun _ => 0) μ hP he0 hs (by linarith)
      (by linarith [le_max_left s (2 * u - Y)]) has (Finset.mem_singleton_self 0)
      (by simp) hb htail0 hμ
    have h := hiiiε k w hk hw hwb
    have h₁ : max 0 (max s (2 * u - Y) + ε' - s) = max 0 (2 * u - Y - s) + ε' := by
      rcases le_total (2 * u - Y) s with h' | h'
      · rw [max_eq_left h', max_eq_left (by linarith : 2 * u - Y - s ≤ 0)]
        rw [max_eq_right (by linarith)]
        ring
      · rw [max_eq_right h', max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    rw [h₁] at h
    linarith
  exact ⟨e, heZ, b, A + B, θ, μ, heodd, hmod, hed, hb0, hb, h0C, hhalfRank, hmiss, hθ, htailC, hμ,
    hμ0, hPs, hempty, hpack, hii, hiii, hiiiC, hiv⟩

/-- **The rank inequality at a tail height `c₀`**. `Shared.PairCapRank` with the half-word
tails from `c₀` in place of `1/2 - a`: ranks of the nonzero labels of positive mass through
`s` that pass the hit test in every quotient give scale sum at least `1 - c₀`. -/
theorem pairRank {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s c₀ : ℝ} {e : ℕ}
    {b : ZMod e} {C : Finset (ZMod e)} {θ : ℕ → ℝ} {ν : ℕ} {r : ℕ → ZMod e} {lam : ℕ → ℝ}
    (hP : StandingProfile U S P a) (he : Odd e) (hc₀ : 0 ≤ c₀) (h0C : (0 : ZMod e) ∈ C)
    (hCcard : 2 * C.card + 1 = e) (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → c₀ * n + θ n ≤ z → z ∈ S n)
    (hr : ∀ j, 1 ≤ j → j ≤ ν → r j ≠ 0 ∧
      ∃ m : ℕ → ℕ, (∀ᶠ n in U, m n ∈ labelMembers (S n) ⌊s * n⌋₊ e (r j)) ∧
        Tendsto (fun n => (m n : ℝ) / n) U (𝓝 (lam j)))
    (hord : ∀ j j', 1 ≤ j → j < j' → j' ≤ ν → r j ≠ r j' ∧ lam j ≤ lam j')
    (k : ℕ) (js : Fin k → ℕ) (hjs : ∀ i, 1 ≤ js i ∧ js i ≤ ν)
    (hdiv : ∀ d : ℕ, 1 < d → d ∣ e → (∀ᶠ n in U, ¬ d ∣ n) →
      (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ ∑ i, js i * d / e) :
    1 - c₀ ≤ ∑ i, lam (js i) := by
  -- Each proper quotient keeps at least `(d + 1)/2` labels of `C`, and `ZMod e` keeps `(e - 1)/2`.
  have hgrowth (d : ℕ) (hd1 : 1 < d) (hdvd : d ∣ e) (_ : ∀ᶠ n in (U : Filter ℕ), ¬ d ∣ n) :
      d ≤ (C.image (ZMod.cast : ZMod e → ZMod d)).card +
        if d = e then (e + 1) / 2 else (d - 1) / 2 := by
    have : NeZero e := ⟨he.pos.ne'⟩
    have : NeZero d := ⟨by omega⟩
    have hfib := card_mul_card_le_card_image_mul (ZMod.castHom hdvd (ZMod d)).toAddMonoidHom
      (ZMod.castHom_surjective hdvd) C
    simp only [ZMod.card] at hfib
    change C.card * d ≤ (C.image (ZMod.cast : ZMod e → ZMod d)).card * e at hfib
    by_cases hde : d = e
    · rw [ite_eq_left hde]
      have hfib' : C.card * e ≤ (C.image (ZMod.cast : ZMod e → ZMod d)).card * e :=
        calc C.card * e = C.card * d := by rw [hde]
          _ ≤ _ := hfib
      have := Nat.le_of_mul_le_mul_right hfib' he.pos
      omega
    · rw [ite_eq_right hde]
      have hdlt : d < e := lt_of_le_of_ne (Nat.le_of_dvd he.pos hdvd) hde
      obtain ⟨t, ht⟩ := Odd.of_dvd_nat he hdvd
      have hCπ : d + 1 ≤ 2 * (C.image (ZMod.cast : ZMod e → ZMod d)).card := by
        by_contra h
        have h₁ := Nat.mul_le_mul_right e
          (show 2 * (C.image (ZMod.cast : ZMod e → ZMod d)).card + 1 ≤ d by omega)
        have h₂ : d * e = 2 * (C.card * d) + d :=
          calc d * e = d * (2 * C.card + 1) := by rw [hCcard]
            _ = 2 * (C.card * d) + d := by ring
        nlinarith
      omega
  exact rankClaim U S P a c₀ e b C θ ν r lam
    (fun d => if d = e then (e + 1) / 2 else (d - 1) / 2) hP he.pos hc₀ h0C hθ hb htail hgrowth
    (fun j hj hjν => ⟨(hr j hj hjν).1, (hr j hj hjν).2.imp fun m hm =>
      ⟨hm.1.mono fun n hn => (Erdos361.mem_labelMembers.mp hn).2.2, hm.2⟩⟩)
    hord k js hjs hdiv

/-- **The moving half-pair bound**, the target of the T3 pair cap: on
multiples of `d`, with cutoff `s ∈ [sLo, sHi]` and excess `R s < P s`, every actual period of
scale `Y` and cutoffs `0 ≤ u ≤ v ≤ s` with `2(u + v) ≤ 1 + Y` and `u + v - 3Y/2 ≤ 9/20` have
`Z_Y(u) + Z_Y(v) ≤ Y/2`, provided `2u - Y ≤ s` when `u < v` and `2u ≤ s + 2Y` when `u = v`. No
spacing between `u` and `v` is assumed. Row 14 needs it at `d = 30` on `[2/5, 11/24]` with
`R s = (3s - 1/2)/7`. -/
def MovingPairCap (d : ℕ) (sLo sHi : ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ)
    (Y s u v : ℝ), StandingProfile U S P a → (∀ᶠ n in U, d ∣ n) → sLo ≤ s → s ≤ sHi →
    R s < P s → IsActualPeriod U S y Y → 0 ≤ u → u ≤ v → v ≤ s → 2 * (u + v) ≤ 1 + Y →
    u + v - 3 * Y / 2 ≤ 9 / 20 → (u < v → 2 * u - Y ≤ s) → (u = v → 2 * u ≤ s + 2 * Y) →
    windowMass P Y u + windowMass P Y v ≤ Y / 2

end Erdos361.T3
