module

public import Erdos361.UpperBound.Rows.Row0.HallLargeLevels
public import Erdos361.UpperBound.Rows.Row0.PlanarLevels
import Erdos361.UpperBound.Rows.Row0.DoubledCap
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-! # Freiman rigidity of the row-zero prefix

At the row-zero cutoff, under strict excess and on the central scale range, every rational
Freiman function on the residues of the prefix modulo a fixed order is constant, provided a
multiple of the minimum in the prefix returns to residue zero. A nonconstant function lifts to
a planar model of the prefix. Its lines are enumerated by a strictly increasing height function,
and after a reflection the zero line lies in the lower half. Two to five lines are excluded by
the planar systems, and six or more by the doubled cap.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- A finite set of `q > 0` rationals is enumerated by a strictly increasing function on `ℕ`
whose first `q` values are its members in order. The member at index `i` has exactly `i`
members below it. -/
theorem exists_level_enum (L : Finset ℚ) {q : ℕ} (hq : L.card = q) (hq₀ : 0 < q) :
    ∃ H : ℕ → ℚ, StrictMono H ∧ (∀ r ∈ L, ∃ i < q, H i = r) ∧ (∀ i < q, H i ∈ L) ∧
      ∀ i < q, (L.filter (· < H i)).card = i := by
  classical
  let G := L.orderEmbOfFin hq
  let H : ℕ → ℚ := fun i => G ⟨min i (q - 1), by omega⟩ + ((i - (q - 1) : ℕ) : ℚ)
  have hHlt (i : ℕ) (hi : i < q) : H i = G ⟨i, hi⟩ := by
    simp only [H, show min i (q - 1) = i by omega, show i - (q - 1) = 0 by omega, Nat.cast_zero,
      add_zero]
  have hmono : StrictMono H := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases hi : i + 1 < q
    · rw [hHlt i (by omega), hHlt (i + 1) hi]
      exact G.strictMono (Fin.mk_lt_mk.mpr (by omega))
    · simp only [H, show min i (q - 1) = q - 1 by omega, show min (i + 1) (q - 1) = q - 1 by omega]
      have : ((i - (q - 1) : ℕ) : ℚ) < ((i + 1 - (q - 1) : ℕ) : ℚ) := by
        exact_mod_cast (by omega : i - (q - 1) < i + 1 - (q - 1))
      linarith
  refine ⟨H, hmono, fun r hr => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hrange : r ∈ Set.range G := by rw [Finset.range_orderEmbOfFin]; exact hr
    obtain ⟨⟨i, hi⟩, rfl⟩ := hrange
    exact ⟨i, hi, hHlt i hi⟩
  · rw [hHlt i hi]
    exact L.orderEmbOfFin_mem hq _
  · have heq : L.filter (· < H i) = (Finset.range i).image H := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hr, hlt⟩
        have hrange : r ∈ Set.range G := by rw [Finset.range_orderEmbOfFin]; exact hr
        obtain ⟨⟨j, hj⟩, rfl⟩ := hrange
        rw [← hHlt j hj] at hlt ⊢
        exact ⟨j, hmono.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, hmono hj⟩
        rw [hHlt j (by omega)]
        exact L.orderEmbOfFin_mem hq _
    rw [heq, Finset.card_image_of_injective _ hmono.injective, Finset.card_range]

/-- Either a member `r` of a finite set of rationals has fewer members below it than half the
set, or its negation has in the negated set. -/
theorem lower_half_or_reflect (L : Finset ℚ) {r : ℚ} (hr : r ∈ L) :
    2 * (L.filter (· < r)).card < L.card ∨
      2 * ((L.image fun t => -t).filter (· < -r)).card < L.card := by
  classical
  have hsplit : (L.filter (· < r)).card + (L.filter (r < ·)).card + 1 = L.card := by
    have h₁ : L = (L.filter (· < r)) ∪ (L.filter (r < ·)) ∪ {r} := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ht
        rcases lt_trichotomy t r with h | h | h
        · exact Or.inl (Or.inl ⟨ht, h⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨ht, h⟩)
      · rintro ((⟨ht, -⟩ | ⟨ht, -⟩) | rfl) <;> assumption
    conv_rhs => rw [h₁]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_singleton]
    · rw [Finset.disjoint_left]
      intro t ht ht'
      exact absurd (Finset.mem_filter.mp ht).2 (not_lt.mpr (Finset.mem_filter.mp ht').2.le)
    · rw [Finset.disjoint_singleton_right]
      simp
  have hneg : (L.image fun t => -t).filter (· < -r) = (L.filter (r < ·)).image fun t => -t := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hlt⟩
      exact ⟨s, ⟨hs, neg_lt_neg_iff.mp hlt⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hlt⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, neg_lt_neg hlt⟩
  rw [hneg, Finset.card_image_of_injective _ neg_injective]
  omega

/-- **Freiman rigidity.** Along `U`, under strict excess on the central scale range, let a
fixed multiple `g x n` of the least positive member lie in the prefix and in `e ℤ`. Then every
rational Freiman function on the residues modulo `e` of the prefix up to `⌊7 n / 30⌋` is constant
on them, eventually. -/
theorem freiman_rigid {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45) {e g : ℕ}
    [NeZero e] (hg : 0 < g)
    (hgx : ∀ᶠ n in U, e ∣ g * leastPositive (S n) ∧
      g * leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊) :
    ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).image
        (fun z : ℕ => (z : ZMod e))) f →
      ∀ r ∈ (fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).image (fun z : ℕ => (z : ZMod e)),
        f r = f 0 := by
  classical
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ → Finset ℕ, B = fun n : ℕ => fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊ :=
    ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℕ, x = fun n => leastPositive (S n) := ⟨_, rfl⟩
  suffices h : ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((B n).image (fun z : ℕ => (z : ZMod e))) f →
      ∀ r ∈ (B n).image (fun z : ℕ => (z : ZMod e)), f r = f 0 by
    rw [hBdef] at h
    exact h
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
  -- Membership in the prefix, the minimum, the mass and the doubled mass.
  have hBmem (n y : ℕ) : y ∈ B n ↔ y ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧ y ∈ S n := by
    rw [hBdef]
    simp only [fullPrefix, Finset.mem_insert, mem_positivePrefix]
    constructor
    · rintro (rfl | ⟨-, hyE, hyS⟩)
      · exact ⟨Nat.zero_le _, (S n).zero_mem⟩
      · exact ⟨hyE, hyS⟩
    · rintro ⟨hyE, hyS⟩
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hyE, hyS⟩
  have h0 (n : ℕ) : 0 ∈ B n := (hBmem n 0).mpr ⟨Nat.zero_le _, (S n).zero_mem⟩
  have hm : Tendsto (fun n => ((B n).card : ℝ) / n) U (𝓝 (P (7 / 30))) := by
    have h := (hP.tendsto (7 / 30)).add hinv
    rw [add_zero] at h
    refine h.congr fun n => ?_
    have hcard : (B n).card = semigroupPrefixCard (S n) ⌊(7 / 30 : ℝ) * n⌋₊ + 1 := by
      rw [hBdef]
      simp only [fullPrefix]
      rw [Finset.card_insert_of_notMem (by simp [mem_positivePrefix])]
      rfl
    rw [hcard, prefixDensity]
    push_cast
    ring
  have hx : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ ∀ y ∈ S n, 0 < y → x n ≤ y := by
    filter_upwards [(hP.tendsto (7 / 30)).eventually (lt_mem_nhds hexcess), hpos] with n hn hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hc : 0 < semigroupPrefixCard (S n) ⌊(7 / 30 : ℝ) * n⌋₊ := by
      rw [prefixDensity, lt_div_iff₀ hn'] at hn
      exact_mod_cast (show (0 : ℝ) < semigroupPrefixCard (S n) ⌊(7 / 30 : ℝ) * n⌋₊ by
        linarith)
    have hx₀ := (Shared.leastPositive_le_of_semigroupPrefixCard_pos hc).1
    have hne : {y | 0 < y ∧ y ∈ S n}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      simp [leastPositive, h] at hx₀
    have hmem := Nat.sInf_mem hne
    simp only [hxdef, leastPositive]
    exact ⟨hmem.1, hmem.2, fun y hyS hy => Nat.sInf_le ⟨hy, hyS⟩⟩
  have hxa : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := by rw [hxdef]; exact hP.scale
  obtain ⟨D, -, -, hD⟩ := Shared.boundedTendsto U (fun n => ((B n + B n).card : ℝ) / n) 0 3 (by
    filter_upwards [hpos] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hE : ⌊(7 / 30 : ℝ) * n⌋₊ ≤ n := by
      have : (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) ≤ n := by
        linarith [Nat.floor_le (show (0 : ℝ) ≤ 7 / 30 * n by positivity)]
      exact_mod_cast this
    have hsub : B n + B n ⊆ Finset.range (2 * ⌊(7 / 30 : ℝ) * n⌋₊ + 1) := by
      intro s hs
      obtain ⟨y, hy, y', hy', rfl⟩ := Finset.mem_add.mp hs
      have := ((hBmem n y).mp hy).1
      have := ((hBmem n y').mp hy').1
      exact Finset.mem_range.mpr (by omega)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have h3 : (B n + B n).card ≤ 3 * n := by omega
    exact ⟨by positivity, (div_le_iff₀ hn').mpr (by exact_mod_cast h3)⟩)
  have hcap : D ≤ 56 / 459 :=
    (doubled_prefix_le hP (by subst hBdef; exact hD)).trans (doubled_cap hP hdiv (by linarith) ha₂)
  -- Two to five levels are excluded by the planar systems.
  have hsmall : ∀ᶠ n in U, ∀ f : ZMod e → ℚ,
      FreimanFunctionOn ((B n).image (fun z : ℕ => (z : ZMod e))) f →
      2 ≤ ((B n).image (fun z : ℕ => f (z : ZMod e))).card →
      6 ≤ ((B n).image (fun z : ℕ => f (z : ZMod e))).card := by
    by_contra hns
    obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → (ZMod e → ℚ) → Prop, Q = fun n f =>
        FreimanFunctionOn ((B n).image (fun z : ℕ => (z : ZMod e))) f ∧
        2 ≤ ((B n).image (fun z : ℕ => f (z : ZMod e))).card ∧
        ((B n).image (fun z : ℕ => f (z : ZMod e))).card ≤ 5 := ⟨_, rfl⟩
    have hbad : ∀ᶠ n in U, ∃ f, Q n f := by
      filter_upwards [Ultrafilter.eventually_not.mpr hns] with n h
      push Not at h
      obtain ⟨f, hf, h2, h6⟩ := h
      exact ⟨f, hQ ▸ ⟨hf, h2, by omega⟩⟩
    have hch (n : ℕ) : ∃ f, (∃ f', Q n f') → Q n f := by
      by_cases h : ∃ f', Q n f'
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose f hf using hch
    have hfQ : ∀ᶠ n in U, Q n (f n) := hbad.mono fun n h => hf n h
    rw [hQ] at hfQ
    let w : ℕ → ℕ → ℚ := fun n y => f n (y : ZMod e)
    obtain ⟨q, hq5, hq⟩ := Shared.boundedEventuallyConst U (fun n => ((B n).image (w n)).card) 5
      (hfQ.mono fun _ h => h.2.2)
    have hq2 : 2 ≤ q := by
      obtain ⟨n, h, hn⟩ := (hfQ.and hq).exists
      rw [← hn]
      exact h.2.1
    have hwx : ∀ᶠ n in U, w n (x n) = w n 0 := by
      filter_upwards [hfQ, hgx, hx] with n ⟨hfn, _⟩ ⟨hdvd, hgE⟩ ⟨_, hxS, _⟩
      have hxn : x n = leastPositive (S n) := by rw [hxdef]
      rw [← hxn] at hdvd hgE
      have hchain : ∀ j ≤ g, j * x n ∈ B n := fun j hj =>
        (hBmem n _).mpr ⟨(Nat.mul_le_mul_right _ hj).trans hgE,
          by simpa [smul_eq_mul] using (S n).nsmul_mem hxS j⟩
      simpa [w] using minimum_height_eq_zero hfn hg hdvd hchain
    -- A planar model with its zero line in the lower half is impossible.
    have key (v : ℕ → ℕ → ℚ) (hv : ∀ᶠ n in U, FreimanFunctionOn (B n) (v n) ∧
        ((B n).image (v n)).card = q ∧ v n (x n) = v n 0 ∧
        2 * (((B n).image (v n)).filter (· < v n 0)).card < q) : False := by
      obtain ⟨z, -, hz⟩ := Shared.boundedEventuallyConst U
        (fun n => (((B n).image (v n)).filter (· < v n 0)).card) q
        (hv.mono fun _ h => by omega)
      have hz2 : 2 * z < q := by
        obtain ⟨n, h, hn⟩ := (hv.and hz).exists
        rw [← hn]
        exact h.2.2.2
      have hH (n : ℕ) : ∃ H : ℕ → ℚ, ((B n).image (v n)).card = q → StrictMono H ∧
          (∀ r ∈ (B n).image (v n), ∃ i < q, H i = r) ∧
          (∀ i < q, H i ∈ (B n).image (v n)) ∧
          ∀ i < q, (((B n).image (v n)).filter (· < H i)).card = i := by
        by_cases h : ((B n).image (v n)).card = q
        · obtain ⟨H, hH⟩ := exists_level_enum _ h (by omega)
          exact ⟨H, fun _ => hH⟩
        · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
      choose H hHspec using hH
      refine planar_lines_excluded hP hdiv hexcess ha₁ ha₂ (B := B) (x := x)
        (Eventually.of_forall hBmem) hx hxa hm hexcess hD hcap (q := q) (z := z) hq2 hq5 hz2
        (w := v) (H := H) ?_
      filter_upwards [hv, hz] with n ⟨hvF, hcard, hvx, _⟩ hzn
      obtain ⟨hmono, hcov, hocc, hidx⟩ := hHspec n hcard
      have hz0 : H n z = v n 0 := by
        obtain ⟨i, hi, hHi⟩ := hcov (v n 0) (Finset.mem_image_of_mem _ (h0 n))
        have hiz := hidx i hi
        rw [hHi, hzn] at hiz
        rw [hiz]
        exact hHi
      refine ⟨hvF, hmono, fun y hy => ?_, fun i hi => ?_, hz0.symm, hvx.trans hz0.symm⟩
      · obtain ⟨i, hi, hHi⟩ := hcov (v n y) (Finset.mem_image_of_mem _ hy)
        exact ⟨i, hi, hHi.symm⟩
      · obtain ⟨y, hy, hyH⟩ := Finset.mem_image.mp (hocc i hi)
        exact ⟨y, hy, hyH⟩
    by_cases hlow : ∀ᶠ n in U, 2 * (((B n).image (w n)).filter (· < w n 0)).card < q
    · refine key w ?_
      filter_upwards [hfQ, hq, hwx, hlow] with n ⟨hfn, _⟩ hqn hwxn hlown
      exact ⟨freimanFunctionOn_lift hfn, hqn, hwxn, hlown⟩
    · refine key (fun n y => -w n y) ?_
      filter_upwards [hfQ, hq, hwx, Ultrafilter.eventually_not.mpr hlow] with n ⟨hfn, _⟩ hqn hwxn
        hnot
      have himage : (B n).image (fun y => -w n y) = ((B n).image (w n)).image fun t => -t := by
        rw [Finset.image_image]
        rfl
      refine ⟨(freimanFunctionOn_lift hfn).neg, ?_, by simp only [hwxn], ?_⟩
      · rw [himage, Finset.card_image_of_injective _ neg_injective]
        exact hqn
      · rw [himage]
        rcases lower_half_or_reflect ((B n).image (w n)) (Finset.mem_image_of_mem _ (h0 n)) with
          h | h
        · exact absurd (hqn ▸ h) hnot
        · rw [← hqn]
          exact h
  exact freiman_rigid_of_small_levels_excluded U hP.le_atTop hm hD hexcess hcap
    (Eventually.of_forall h0) hsmall

end Erdos361.Row0
