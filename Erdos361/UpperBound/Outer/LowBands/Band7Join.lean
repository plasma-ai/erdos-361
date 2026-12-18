module

public import Erdos361.UpperBound.Outer.LowBands.Band7
public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.SpanDense
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases

/-! # Band seven at the join

At the join `u = 5/36`, on targets divisible by `840`, a half-full fiber at a label `r` modulo
a missing order `d < 32` dividing the least positive member makes the sums of five labels of the
row miss the target less `2r`, since `7u ≤ 1`. Their aperiodic quotient has order `e ∣ d`. If
`e = d`, the kernel caps of the shifted supports give `P u ≤ 1/72` (`band7_shifted_le`). A
proper `e ≤ 7` divides the target, so `e - 2 ≤ 5` copies of `r` would hit it. The other proper
quotients are 8 inside 16, 9 inside 18 and 27, 11 inside 22 and 13 inside 26
(`band7_shifted_divisors`).

* At 8, and at 9 when it divides the target, the labels are `0` and the image `c` of `r`, whose
  double is not a label. The zero label is sparse, and if `c` had mass above `u/4` it would be
  dense in its span, so `e` copies would fill the class of the target below `n`
  (`spanDense_labelTail`). Hence `P u ≤ 3u/(4e) < 1/72` (`band7_period_le`).
* Otherwise the order `p = 9, 11` or `13` misses the target and Kneser leaves at most two labels,
  or three at 13. With no half-full fiber modulo `p` the half strips bound the profile by `1/72`
  (`band7_sparse_le`), and otherwise `p` has a half-full fiber (`band7_fewLabels_cases`).

With `band7_cases`, the profile at the join is at most `1/72`, or a missing order 9, 11 or 13 has
a half-full fiber, or the top quotient has order at least 44 and no missing order below 32
dividing the least positive member has a half-full fiber (`band7_join_cases`). -/

@[expose] public section

namespace Erdos361

open Filter Certificates.LowBandsDense

/-- The divisors met by the shifted branch of band seven: an order below 32 missing `840`, other
than 9, 11 and 13, has besides itself only divisors at most 7 dividing `840`, and 8 inside 16,
9 inside 18 and 27, 11 inside 22 and 13 inside 26. -/
theorem band7_shifted_divisors {d e : ℕ} (hd : d < 32) (hd0 : 0 < d) (hd840 : ¬ d ∣ 840)
    (hd9 : d ≠ 9) (hd11 : d ≠ 11) (hd13 : d ≠ 13) (hed : e ∣ d) :
    d = e ∨ (e ≤ 7 ∧ e ∣ 840) ∨ (e = 8 ∧ d = 16) ∨ (e = 9 ∧ (d = 18 ∨ d = 27)) ∨
      (e = 11 ∧ d = 22) ∨ (e = 13 ∧ d = 26) := by
  have he : e ≤ d := Nat.le_of_dvd hd0 hed
  interval_cases d <;> interval_cases e <;> omega

/-- **Few labels at 9, 11 or 13.** At the join `5/36`, if `p = 9, 11` or `13` divides the least
positive members and misses the targets, and the row modulo `p` has at most `m` labels, with
`m ≤ 2`, or `m = 3` at 13, the profile is at most `1/72`, or `p` has a half-full fiber. -/
theorem band7_fewLabels_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) {p m : ℕ} (hp : p = 9 ∨ p = 11 ∨ p = 13)
    (hm : m ≤ 2 ∨ (p = 13 ∧ m = 3))
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      (rowResidues (S n) p ⌊(5 / 36 : ℝ) * n⌋₊).card ≤ m) :
    P (5 / 36) ≤ 1 / 72 ∨ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
      p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(5 / 36 : ℝ) * n⌋₊ r).card := by
  have : NeZero p := ⟨by rcases hp with rfl | rfl | rfl <;> norm_num⟩
  rcases sparse_or_exists_halfFull U S (5 / 36) p with hsparse | ⟨r, hr⟩
  · exact Or.inl (band7_sparse_le hP hp hm ((hrow.and hsparse).mono fun n h =>
      ⟨h.1.1, h.1.2.1, h.1.2.2.2, h.2⟩))
  · exact Or.inr ⟨r, (hrow.and hr).mono fun n h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩⟩

/-- **Band-seven quotients 8 and 9 dividing the target.** At the join `5/36`, if `e = 8` or `9`
divides the targets, `d` has a half-full fiber at `r` with `e ∣ d`, and the sums of five labels
of the row modulo `e` are aperiodic and miss the target less twice the image of `r`, the profile
is at most `1/72`. -/
theorem band7_period_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 36) {e d : ℕ} (he : e = 8 ∨ e = 9)
    (hed : e ∣ d) (hn : ∀ᶠ n : ℕ in U, e ∣ n) {r : ZMod d}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(5 / 36 : ℝ) * n⌋₊ r).card ∧
      Support e 5 (rowResidues (S n) e ⌊(5 / 36 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) e ⌊(5 / 36 : ℝ) * n⌋₊) 5
        ((n : ZMod e) - (ZMod.cast r + ZMod.cast r))) :
    P (5 / 36) ≤ 1 / 72 := by
  have he0 : 0 < e := by rcases he with rfl | rfl <;> norm_num
  have he8 : (8 : ℝ) ≤ e := by rcases he with rfl | rfl <;> norm_num
  have he9 : (e : ℝ) ≤ 9 := by rcases he with rfl | rfl <;> norm_num
  let : NeZero e := ⟨he0.ne'⟩
  have ht : (0 : ℝ) ≤ 5 / 36 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) e ⌊(5 / 36 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht e
  have hex : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) := hrow.mono fun n h => hed.trans h.2.1
  obtain ⟨n, hne, ⟨hx, hdx, hcard, hS, hW⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hdx hx).ne'⟩
  rw [hAn] at hS hW
  have hn0 : (n : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff n e).mpr hne
  obtain rfl : b = 0 := hbn.symm.trans hn0
  have hrows := packingRows_of_profile hP he0 ht ha hex hL hA hb
  obtain ⟨c, hc⟩ : ∃ c : ZMod e, c = ZMod.cast r := ⟨_, rfl⟩
  rw [← hc, hn0, zero_sub] at hW
  -- The image `c` of `r` is a label whose double is neither zero nor `c`.
  have hcA : c ∈ A := by
    rw [hc, ← hAn, ← image_cast_rowResidues hed]
    exact Finset.mem_image_of_mem _ (mem_rowResidues_of_windowFiber (x := leastPositive (S n))
      (by
        have := (Nat.zero_le _).trans_lt hcard
        omega))
  have hcc0 : c + c ≠ 0 := fun h => hW ⟨[], by simp, by simp, by rw [h, neg_zero, List.sum_nil]⟩
  have hc0 : c ≠ 0 := fun h => hcc0 (by rw [h, add_zero])
  have hsub : A ⊆ {0, c} := by
    have heq : ({0, c} : Finset (ZMod e)) = A := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hS.zero_mem (Finset.singleton_subset_iff.mpr hcA)) (by
        rw [Finset.card_pair (Ne.symm hc0)]
        have := hS.card
        rcases he with rfl | rfl <;> omega)
    exact heq.ge
  have hsum := (sum_labelMass hP.toIsProfile hL).symm.trans (sum_eq_of_twoLabels hrows hsub hc0)
  -- The empty word hits the target, so the zero label is sparse.
  have h0 : 2 * μ 0 ≤ 5 / 36 := by
    by_contra hdense
    push Not at hdense
    have hrow := hrows.zero hdense [] (by simp) (by simp)
    simp only [List.map_nil, List.sum_nil, List.length_nil] at hrow
    push_cast at hrow
    linarith [hrows.le 0]
  -- A label of mass above `u/4` would be dense in its span: `e` copies reach the target.
  have hcμ : 4 * μ c ≤ 5 / 36 := by
    by_contra hdense
    push Not at hdense
    have hμ : 0 < μ c := by linarith
    have hκ : labelCostScale (5 / 36) μ lam c = lam c := ite_eq_left hμ
    have hcc : c + c ∉ A := by
      intro hin
      rcases Finset.mem_insert.mp (hsub hin) with h | h
      · exact hcc0 h
      · exact hc0 (by simpa using Finset.mem_singleton.mp h)
    have hclos := closure_cost_le hP he0 ht hL hA ![c, c]
      (fun i => by fin_cases i <;> exact hcA) (by simpa [Fin.sum_univ_two] using hcc)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hκ] at hclos
    obtain ⟨hpack, -⟩ := labelPacking he0 hP ht hL hμ
    have hwide : a < e * μ c := by
      have := mul_le_mul_of_nonneg_right he8 hμ.le
      linarith
    have htail := spanDense_labelTail hP he0 ht hex hL hμ (by linarith) (h := e)
      (by rcases he with rfl | rfl <;> norm_num) hwide (δ := 1 / 100) (by norm_num)
    rw [hκ] at htail
    have hC : 0 ≤ ((e : ℝ) - 2) * lam c + 2 * (5 / 36 - μ c) + 1 / 100 := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ e - 2) (by linarith : 0 ≤ lam c)
      linarith [hrows.le c]
    have hrow := shiftedRows_of_labelTail hP he0 ht hL hA hb hC htail [] (by simp)
      (by rw [List.sum_nil, add_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    simp only [List.map_nil, List.sum_nil, List.length_nil] at hrow
    push_cast at hrow
    have h1 : ((e : ℝ) - 2) * lam c ≤ ((e : ℝ) - 2) * (5 / 36 - μ c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (e : ℝ) * (5 / 36 - μ c) ≤ 9 * (5 / 36 - μ c) :=
      mul_le_mul_of_nonneg_right he9 (by linarith [hrows.le c])
    linarith
  rcases he with rfl | rfl <;> push_cast at hsum <;> linarith

/-- **Band-seven shifted branch.** At the join `5/36`, on targets divisible by `840`, a
half-full fiber at a label `r` modulo a missing order `d < 32` dividing the least positive
member gives `P u ≤ 1/72`, or a half-full fiber at a missing order 9, 11 or 13. -/
theorem band7_shifted_branch {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 36) (hn : ∀ᶠ n : ℕ in U, 840 ∣ n)
    {d : ℕ} (hd : d < 32) {r : ZMod d}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(5 / 36 : ℝ) * n⌋₊ r).card) :
    P (5 / 36) ≤ 1 / 72 ∨
      ∃ p, (p = 9 ∨ p = 11 ∨ p = 13) ∧ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
          2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(5 / 36 : ℝ) * n⌋₊ r).card := by
  by_cases hex : d = 9 ∨ d = 11 ∨ d = 13
  · exact Or.inr ⟨d, hex, r, hfib⟩
  push Not at hex
  obtain ⟨n₀, h₀, hx₀, hdx₀, hdn₀, -⟩ := (hn.and hfib).exists
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdx₀ hx₀
  have hd840 : ¬ d ∣ 840 := fun h => hdn₀ (h.trans h₀)
  have : NeZero d := ⟨hd0.ne'⟩
  have ht : (0 : ℝ) ≤ 5 / 36 := by norm_num
  have hfib' : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(5 / 36 : ℝ) * n⌋₊ r).card :=
    hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hmiss := eventually_not_wordSum_of_halfFull hP ht hd0 (k := 5) (by norm_num) hfib'
  have hr : ∀ᶠ n : ℕ in U, r ∈ rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊ :=
    hfib'.mono fun n h => mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
      have := (Nat.zero_le _).trans_lt h.2.2
      omega)
  -- The aperiodic quotient of the shifted sums has one order along the ultrafilter.
  have hquot (n : ℕ) : ∃ e, ¬ WordSum (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) 5
      ((n : ZMod d) - (r + r)) → e ∣ d ∧ 0 < e ∧
        Support e 5 ((rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊).image
          (ZMod.cast : ZMod d → ZMod e)) ∧
        ¬ WordSum ((rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊).image
          (ZMod.cast : ZMod d → ZMod e)) 5 (ZMod.cast ((n : ZMod d) - (r + r))) := by
    by_cases h : WordSum (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) 5 ((n : ZMod d) - (r + r))
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨e, he⟩ := exists_supportQuotient (by norm_num) (zero_mem_rowResidues _ _ _) h
      exact ⟨e, fun _ => he⟩
  choose E hE using hquot
  obtain ⟨e, -, hEe⟩ := Shared.boundedEventuallyConst U E d
    (hmiss.mono fun n h => Nat.le_of_dvd hd0 (hE n h).1)
  have hq : ∀ᶠ n : ℕ in U, e ∣ d ∧ 0 < e ∧
      Support e 5 (rowResidues (S n) e ⌊(5 / 36 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) e ⌊(5 / 36 : ℝ) * n⌋₊) 5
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
  -- At a quotient `p = 9, 11` or `13` missing the targets, at most two labels, or three at 13.
  have hfew (p m : ℕ) (hp : p = 9 ∨ p = 11 ∨ p = 13) (hm : m ≤ 2 ∨ (p = 13 ∧ m = 3))
      (hpe : p = e) (hpd : p ∣ d) (hpn : ∀ᶠ n : ℕ in U, ¬ p ∣ n)
      (hcard : ∀ j, 5 * (j - 1) + 2 ≤ p → j ≤ m) :=
    band7_fewLabels_cases hP hp hm ((hfib.and (hq.and hpn)).mono fun n h =>
      ⟨h.1.1, hpd.trans h.1.2.1, h.2.2, hcard _ (by
        have := h.2.1.2.2.1.card
        rwa [← hpe] at this)⟩)
  -- An odd `p` with `2 p = d` misses the even targets.
  have hpn (p : ℕ) (hp2 : 2 * p = d) (hcop : Nat.Coprime 2 p) : ∀ᶠ n : ℕ in U, ¬ p ∣ n :=
    (hn.and hfib).mono fun n h hpn => h.2.2.2.1 (by
      rw [← hp2]
      exact hcop.mul_dvd_of_dvd_of_dvd ((by norm_num : 2 ∣ 840).trans h.1) hpn)
  rcases band7_shifted_divisors hd hd0 hd840 hex.1 hex.2.1 hex.2.2 hed with
    rfl | ⟨he7, he840⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hd'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- An aperiodic quotient of order `d` itself: the kernel caps of the shifted supports.
    refine Or.inl (band7_shifted_le hP ha hn hd hex.1 hex.2.1 hex.2.2 (r := r) ?_)
    filter_upwards [hfib, hr, hq] with n ⟨hx, hdx, hdn, hcard⟩ hrn ⟨_, _, hS, hW⟩
    rw [ZMod.cast_id] at hW
    exact ⟨hx, hdx, hcard, hdn, hS, hrn, hW⟩
  · -- A small quotient divides the target, so the shifted sums would hit it.
    exfalso
    have : NeZero e := ⟨he0.ne'⟩
    have hr' : (ZMod.cast r : ZMod e) ∈ rowResidues (S n₁) e ⌊(5 / 36 : ℝ) * n₁⌋₊ := by
      rw [← image_cast_rowResidues hed]
      exact Finset.mem_image_of_mem _ hr₁
    exact hW₁ (wordSum_sub_two_of_dvd he2 (by omega) hr' (he840.trans hn₁))
  · -- 8 inside 16 divides the target.
    exact Or.inl (band7_period_le hP ha (Or.inl rfl) hed
      (hn.mono fun n h => (by norm_num : 8 ∣ 840).trans h)
      ((hfib.and hq).mono fun n h => ⟨h.1.1, h.1.2.1, h.1.2.2.2, h.2.2.2.1, h.2.2.2.2⟩))
  · -- 9 inside 18 or 27.
    rcases U.em fun n => 9 ∣ n with h9 | h9
    · rcases hd' with rfl | rfl
      · exfalso
        obtain ⟨n, h840, h9n, -, -, hdn, -⟩ := (hn.and (h9.and hfib)).exists
        exact hdn (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 9)
          ((by norm_num : 2 ∣ 840).trans h840) h9n)
      · exact Or.inl (band7_period_le hP ha (Or.inr rfl) hed h9
          ((hfib.and hq).mono fun n h => ⟨h.1.1, h.1.2.1, h.1.2.2.2, h.2.2.2.1, h.2.2.2.2⟩))
    · rcases hfew 9 2 (Or.inl rfl) (Or.inl le_rfl) rfl hed h9 (fun j hj => by omega) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨9, Or.inl rfl, h⟩
  · -- 11 inside 22 misses the target.
    rcases hfew 11 2 (Or.inr (Or.inl rfl)) (Or.inl le_rfl) rfl hed (hpn 11 rfl (by decide))
      (fun j hj => by omega) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨11, Or.inr (Or.inl rfl), h⟩
  · -- 13 inside 26 misses the target.
    rcases hfew 13 3 (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, rfl⟩) rfl hed (hpn 13 rfl (by decide))
      (fun j hj => by omega) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨13, Or.inr (Or.inr rfl), h⟩

/-- **Band-seven join.** At the join `5/36`, on targets divisible by `840`, the profile is at
most `1/72`, or a missing order 9, 11 or 13 dividing the least positive member has a half-full
fiber, or Kneser's quotient of the row of `7` copies has order at least 44 and no missing order
below 32 dividing the least positive member has a half-full fiber. -/
theorem band7_join_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 5 / 36) (hn : ∀ᶠ n : ℕ in U, 840 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    P (5 / 36) ≤ 1 / 72 ∨
      (∃ p, (p = 9 ∨ p = 11 ∨ p = 13) ∧ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
          2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(5 / 36 : ℝ) * n⌋₊ r).card) ∨
      ((∀ᶠ n : ℕ in U, ∃ d, 44 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
          Support d 7 (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) ∧
          ¬ WordSum (rowResidues (S n) d ⌊(5 / 36 : ℝ) * n⌋₊) 7 (n : ZMod d)) ∧
        ∀ d, 0 < d → d < 32 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
          ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
            ⌊(5 / 36 : ℝ) * n⌋₊ r).card ≤ leastPositive (S n) / d) := by
  rcases band7_cases hP ha hn hx with h | h | htop
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  by_cases hhalf : ∃ d < 32, ∃ r : ZMod d, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(5 / 36 : ℝ) * n⌋₊ r).card
  · obtain ⟨d, hd, r, hfib⟩ := hhalf
    rcases band7_shifted_branch hP ha hn hd hfib with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ⟨htop, fun d hd0 hd => ?_⟩)
  have : NeZero d := ⟨hd0.ne'⟩
  rcases U.em fun n => d ∣ leastPositive (S n) ∧ ¬ d ∣ n with hdiv | hdiv
  · rcases sparse_or_exists_halfFull U S (5 / 36) d with hsparse | ⟨r, hr⟩
    · exact hsparse.mono fun n h _ _ => h
    · exact absurd ⟨d, hd, r, (hx.and (hdiv.and hr)).mono fun n h =>
        ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩⟩ hhalf
  · exact hdiv.mono fun n h hdx hdn => absurd ⟨hdx, hdn⟩ h

end Erdos361
