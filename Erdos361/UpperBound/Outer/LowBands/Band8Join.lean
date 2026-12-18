module

public import Erdos361.UpperBound.Outer.LowBands.Band8
public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.SpanDense
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! # Band eight at the join

At the join `u = 11/90`, on targets divisible by `2520`, a half-full fiber at a label `r` modulo
a missing order `d < 30` dividing the least positive member makes the sums of six labels of the
row miss the target less `2r`, since `8u ≤ 1`. Their aperiodic quotient has order `e ∣ d`. If
`e = d`, the kernel caps of the shifted supports give `P u ≤ 1/90` (`band8_shifted_le`). A
proper `e ≤ 8` divides the target, so `e - 2 ≤ 6` copies of `r` would hit it. At 11 inside 22
and 13 inside 26 Kneser leaves at most two labels, so the profile is at most `u/p ≤ 1/90` when
`p` divides the target or no fiber modulo `p` is half full, and otherwise `p` has a half-full
fiber (`band8_twoLabels_cases`). At 9 inside 27 the labels modulo 9 are `0` and `r ≠ 0`, and 9
divides the target. The zero label is sparse, the least scale of `r` is at least `u/2`, and if
`r` had mass above `u/4` it would be dense in its span, so nine copies would fill the class of
the target below `n` (`spanDense_labelTail`). Hence `P u ≤ 3u/36 < 1/90`
(`band8_period9_le`, `band8_shifted_branch`).

With `band8_cases`, the profile at the join is at most `1/90`, or a missing order 11 or 13 has a
half-full fiber, or the top quotient has order at least 44 and no missing order below 30
dividing the least positive member has a half-full fiber (`band8_join_cases`). -/

@[expose] public section

namespace Erdos361

open Filter Certificates.LowBandsDense

/-- The divisors met by the shifted branch of band eight: an order below 30 missing `2520`,
other than 11 and 13, has besides itself only divisors at most 8 dividing `2520`, and 11 inside
22, 13 inside 26 and 9 inside 27. -/
theorem band8_shifted_divisors {d e : ℕ} (hd : d < 30) (hd0 : 0 < d) (hd2520 : ¬ d ∣ 2520)
    (hd11 : d ≠ 11) (hd13 : d ≠ 13) (hed : e ∣ d) :
    d = e ∨ (e ≤ 8 ∧ e ∣ 2520) ∨ (e = 11 ∧ d = 22) ∨ (e = 13 ∧ d = 26) ∨ (e = 9 ∧ d = 27) := by
  have he : e ≤ d := Nat.le_of_dvd hd0 hed
  interval_cases d <;> interval_cases e <;> omega

/-- **Two labels at 11 or 13.** At the join `11/90`, if 11 or 13 divides the least positive
members and the row modulo it has at most two labels, the profile is at most `1/90`, or that
order misses the targets and has a half-full fiber. -/
theorem band8_twoLabels_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 11 / 90) {p : ℕ} (hp : p = 11 ∨ p = 13)
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      (rowResidues (S n) p ⌊(11 / 90 : ℝ) * n⌋₊).card ≤ 2) :
    P (11 / 90) ≤ 1 / 90 ∨ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
      p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(11 / 90 : ℝ) * n⌋₊ r).card := by
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  -- The bound `u/p` is at most `1/90`.
  have hup : (11 / 90 : ℝ) / p ≤ 1 / 90 := by
    rcases hp with rfl | rfl <;> norm_num
  rcases U.em fun n => p ∣ n with hpn | hpn
  · have hle := profile_le_twoClass_of_dvd hP ha (by norm_num) (by norm_num)
      (by rcases hp with rfl | rfl <;> norm_num) ((hrow.and hpn).mono fun n h =>
        ⟨h.1.2.1, h.2, h.1.2.2⟩)
    exact Or.inl (hle.trans hup)
  · rcases sparse_or_exists_halfFull U S (11 / 90) p with hsparse | ⟨r, hr⟩
    · have hle := profile_le_of_sparse hP.toIsProfile (s := 11 / 90) (by norm_num) (m := 2) hp0
        ((hrow.and hsparse).mono fun n h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
      refine Or.inl (le_trans hle (le_of_eq_of_le ?_ hup))
      push_cast
      field_simp
    · exact Or.inr ⟨r, (hrow.and (hpn.and hr)).mono fun n h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩⟩

/-- **Band-eight quotient 9 inside 27.** At the join `11/90`, on targets divisible by `2520`, if
27 has a half-full fiber at `r` and the sums of six labels of the row modulo 9 are aperiodic and
miss the target less twice the image of `r`, the profile is at most `1/90`. -/
theorem band8_period9_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 11 / 90) (hn : ∀ᶠ n : ℕ in U, 2520 ∣ n)
    {r : ZMod 27}
    (h27 : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 27 ∣ leastPositive (S n) ∧
      ¬ 27 ∣ n ∧ leastPositive (S n) / 27 <
        2 * (windowFiber (S n) (leastPositive (S n)) 27 ⌊(11 / 90 : ℝ) * n⌋₊ r).card ∧
      Support 9 6 (rowResidues (S n) 9 ⌊(11 / 90 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 9 ⌊(11 / 90 : ℝ) * n⌋₊) 6
        ((n : ZMod 9) - (ZMod.cast r + ZMod.cast r))) :
    P (11 / 90) ≤ 1 / 90 := by
  have ht : (0 : ℝ) ≤ 11 / 90 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 9 ⌊(11 / 90 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 9
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 9
  have h9x : ∀ᶠ n : ℕ in U, 9 ∣ leastPositive (S n) :=
    h27.mono fun n h => (by norm_num : 9 ∣ 27).trans h.2.1
  obtain ⟨n, hn9, ⟨hx, -, -, hcard, hS, hW⟩, hAn, hbn⟩ := (hn.and (h27.and (hA.and hb))).exists
  rw [hAn] at hS hW
  have hn0 : (n : ZMod 9) = 0 :=
    (ZMod.natCast_eq_zero_iff n 9).mpr ((by norm_num : 9 ∣ 2520).trans hn9)
  obtain rfl : b = 0 := hbn.symm.trans hn0
  have hrows := packingRows_of_profile hP (by norm_num) ht ha h9x hL hA hb
  obtain ⟨c, hc⟩ : ∃ c : ZMod 9, c = ZMod.cast r := ⟨_, rfl⟩
  rw [← hc, hn0, zero_sub] at hW
  -- The image `c` of `r` is a nonzero label, and the labels are `0` and `c`.
  have hcA : c ∈ A := by
    rw [hc, ← hAn, ← image_cast_rowResidues (by norm_num : 9 ∣ 27)]
    exact Finset.mem_image_of_mem _ (mem_rowResidues_of_windowFiber (x := leastPositive (S n))
      (by omega))
  have hc0 : c ≠ 0 := fun h => hW ⟨[], by simp, by simp, by simp [h]⟩
  have hsub : A ⊆ {0, c} := by
    have heq : ({0, c} : Finset (ZMod 9)) = A := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hS.zero_mem (Finset.singleton_subset_iff.mpr hcA)) (by
        rw [Finset.card_pair (Ne.symm hc0)]
        have := hS.card
        omega)
    exact heq.ge
  have hsum := (sum_labelMass hP.toIsProfile hL).symm.trans (sum_eq_of_twoLabels hrows hsub hc0)
  -- The empty word hits the target, so the zero label is sparse.
  have h0 : 2 * μ 0 ≤ 11 / 90 := by
    by_contra hdense
    push Not at hdense
    have hrow := hrows.zero hdense [] (by simp) (by simp)
    simp only [List.map_nil, List.sum_nil, List.length_nil] at hrow
    push_cast at hrow
    linarith [hrows.le 0]
  -- A label of mass above `u/4` would be dense in its span: nine copies reach the target.
  have hcμ : 4 * μ c ≤ 11 / 90 := by
    by_contra hdense
    push Not at hdense
    have hμ : 0 < μ c := by linarith
    have hκ : labelCostScale (11 / 90) μ lam c = lam c := ite_eq_left hμ
    have hcc : c + c ∉ A := by
      intro hin
      rcases Finset.mem_insert.mp (hsub hin) with h | h
      · exact hc0 ((by decide : ∀ y : ZMod 9, y + y = 0 → y = 0) c h)
      · exact hc0 (by simpa using Finset.mem_singleton.mp h)
    have hclos := closure_cost_le hP (by norm_num) ht hL hA ![c, c]
      (fun i => by fin_cases i <;> exact hcA) (by simpa [Fin.sum_univ_two] using hcc)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hκ] at hclos
    obtain ⟨hpack, -⟩ := labelPacking (by norm_num) hP ht hL hμ
    have htail := spanDense_labelTail hP (by norm_num) ht h9x hL hμ (by linarith) (h := 9)
      (by norm_num) (by push_cast; linarith) (δ := 1 / 100) (by norm_num)
    rw [hκ] at htail
    have hrow := shiftedRows_of_labelTail hP (by norm_num) ht hL hA hb (by push_cast; nlinarith)
      htail [] (by simp) (by rw [List.sum_nil, add_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    simp only [List.map_nil, List.sum_nil, List.length_nil] at hrow
    push_cast at hrow
    linarith
  push_cast at hsum
  linarith

/-- **Band-eight shifted branch.** At the join `11/90`, on targets divisible by `2520`, a
half-full fiber at a label `r` modulo a missing order `d < 30` dividing the least positive
member gives `P u ≤ 1/90`, or a half-full fiber at a missing order 11 or 13. -/
theorem band8_shifted_branch {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 11 / 90) (hn : ∀ᶠ n : ℕ in U, 2520 ∣ n)
    {d : ℕ} (hd : d < 30) {r : ZMod d}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(11 / 90 : ℝ) * n⌋₊ r).card) :
    P (11 / 90) ≤ 1 / 90 ∨
      ∃ p, (p = 11 ∨ p = 13) ∧ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
          2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(11 / 90 : ℝ) * n⌋₊ r).card := by
  by_cases hex : d = 11 ∨ d = 13
  · exact Or.inr ⟨d, hex, r, hfib⟩
  push Not at hex
  obtain ⟨n₀, h₀, hx₀, hdx₀, hdn₀, -⟩ := (hn.and hfib).exists
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdx₀ hx₀
  have hd2520 : ¬ d ∣ 2520 := fun h => hdn₀ (h.trans h₀)
  have : NeZero d := ⟨hd0.ne'⟩
  have ht : (0 : ℝ) ≤ 11 / 90 := by norm_num
  have hfib' : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(11 / 90 : ℝ) * n⌋₊ r).card :=
    hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hmiss := eventually_not_wordSum_of_halfFull hP ht hd0 (k := 6) (by norm_num) hfib'
  have hr : ∀ᶠ n : ℕ in U, r ∈ rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊ :=
    hfib'.mono fun n h => mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
      have := (Nat.zero_le _).trans_lt h.2.2
      omega)
  -- The aperiodic quotient of the shifted sums has one order along the ultrafilter.
  have hquot (n : ℕ) : ∃ e, ¬ WordSum (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) 6
      ((n : ZMod d) - (r + r)) → e ∣ d ∧ 0 < e ∧
        Support e 6 ((rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊).image
          (ZMod.cast : ZMod d → ZMod e)) ∧
        ¬ WordSum ((rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊).image
          (ZMod.cast : ZMod d → ZMod e)) 6 (ZMod.cast ((n : ZMod d) - (r + r))) := by
    by_cases h : WordSum (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) 6 ((n : ZMod d) - (r + r))
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨e, he⟩ := exists_supportQuotient (by norm_num) (zero_mem_rowResidues _ _ _) h
      exact ⟨e, fun _ => he⟩
  choose E hE using hquot
  obtain ⟨e, -, hEe⟩ := Shared.boundedEventuallyConst U E d
    (hmiss.mono fun n h => Nat.le_of_dvd hd0 (hE n h).1)
  have hq : ∀ᶠ n : ℕ in U, e ∣ d ∧ 0 < e ∧
      Support e 6 (rowResidues (S n) e ⌊(11 / 90 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) e ⌊(11 / 90 : ℝ) * n⌋₊) 6
        ((n : ZMod e) - (ZMod.cast r + ZMod.cast r)) := by
    filter_upwards [hmiss, hEe] with n hmn hEn
    obtain ⟨hed, he0, hS, hW⟩ := hE n hmn
    rw [hEn] at hed he0 hS hW
    rw [image_cast_rowResidues hed] at hS hW
    rw [ZMod.cast_sub hed, ZMod.cast_add hed, ZMod.cast_natCast hed] at hW
    exact ⟨hed, he0, hS, hW⟩
  obtain ⟨n₁, hn₁, hr₁, hed, he0, hS₁, hW₁⟩ := (hn.and (hr.and hq)).exists
  have he2 : 2 ≤ e := by
    have := hS₁.card
    omega
  -- At 11 inside 22 and 13 inside 26, at most two labels modulo `e`.
  have htwo (p : ℕ) (hp : p = 11 ∨ p = 13) (hpe : p = e) (hpd : p ∣ d) :=
    band8_twoLabels_cases hP ha hp ((hfib.and hq).mono fun n h => ⟨h.1.1, hpd.trans h.1.2.1, by
      have := h.2.2.2.1.card
      rcases hp with rfl | rfl <;> rw [← hpe] at this <;> omega⟩)
  rcases band8_shifted_divisors hd hd0 hd2520 hex.1 hex.2 hed with
    rfl | ⟨he8, he2520⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- An aperiodic quotient of order `d` itself: the kernel caps of the shifted supports.
    refine Or.inl (band8_shifted_le hP ha hn hd hex.1 hex.2 (r := r) ?_)
    filter_upwards [hfib, hr, hq] with n ⟨hx, hdx, hdn, hcard⟩ hrn ⟨_, _, hS, hW⟩
    rw [ZMod.cast_id] at hW
    exact ⟨hx, hdx, hcard, hdn, hS, hrn, hW⟩
  · -- A small quotient divides the target, so the shifted sums would hit it.
    exfalso
    have : NeZero e := ⟨he0.ne'⟩
    have hr' : (ZMod.cast r : ZMod e) ∈ rowResidues (S n₁) e ⌊(11 / 90 : ℝ) * n₁⌋₊ := by
      rw [← image_cast_rowResidues hed]
      exact Finset.mem_image_of_mem _ hr₁
    exact hW₁ (wordSum_sub_two_of_dvd he2 (by omega) hr' (he2520.trans hn₁))
  · rcases htwo 11 (Or.inl rfl) rfl (by norm_num) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨11, Or.inl rfl, h⟩
  · rcases htwo 13 (Or.inr rfl) rfl (by norm_num) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨13, Or.inr rfl, h⟩
  · exact Or.inl (band8_period9_le hP ha hn ((hfib.and hq).mono fun n h =>
      ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.2.2.1, h.2.2.2.2⟩))

/-- **Band-eight join.** At the join `11/90`, on targets divisible by `2520`, the profile is at
most `1/90`, or a missing order 11 or 13 dividing the least positive member has a half-full
fiber, or Kneser's quotient of the row of `8` copies has order at least 44 and no missing order
below 30 dividing the least positive member has a half-full fiber. -/
theorem band8_join_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 11 / 90) (hn : ∀ᶠ n : ℕ in U, 2520 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    P (11 / 90) ≤ 1 / 90 ∨
      (∃ p, (p = 11 ∨ p = 13) ∧ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
          2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(11 / 90 : ℝ) * n⌋₊ r).card) ∨
      ((∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
          Support d 8 (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) ∧
          ¬ WordSum (rowResidues (S n) d ⌊(11 / 90 : ℝ) * n⌋₊) 8 (n : ZMod d)) ∧
        ∀ d, 0 < d → d < 30 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
          ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
            ⌊(11 / 90 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) := by
  rcases band8_cases hP ha hn hx with h | h | htop
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  by_cases hhalf : ∃ d < 30, ∃ r : ZMod d, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(11 / 90 : ℝ) * n⌋₊ r).card
  · obtain ⟨d, hd, r, hfib⟩ := hhalf
    rcases band8_shifted_branch hP ha hn hd hfib with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ⟨htop, fun d hd0 hd => ?_⟩)
  have : NeZero d := ⟨hd0.ne'⟩
  rcases U.em fun n => d ∣ leastPositive (S n) ∧ ¬ d ∣ n with hdiv | hdiv
  · rcases sparse_or_exists_halfFull U S (11 / 90) d with hsparse | ⟨r, hr⟩
    · exact hsparse.mono fun n h _ _ => h
    · exact absurd ⟨d, hd, r, (hx.and (hdiv.and hr)).mono fun n h =>
        ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩⟩ hhalf
  · exact hdiv.mono fun n h hdx hdn => absurd ⟨hdx, hdn⟩ h

end Erdos361
