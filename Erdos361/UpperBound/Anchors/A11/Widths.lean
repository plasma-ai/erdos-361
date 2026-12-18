module

public import Erdos361.UpperBound.Anchors.A11.Statement
public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Rows.Row0.FixedWidths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Anchor A11: the width rows of a fixed bounded quotient

Along an ultrafilter, fix an order `e` dividing a padding member `Y n` of scale at most `4a`.
The occupied labels through the cutoff and the target label are eventually constant, and the
label masses in units of `n / e` satisfy `FourFullWidths`. A heavy pair of labels fills a tail
of its sum class: its pair sums cover a window longer than the padding, and padding fills
everything above it.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.A11

/-- The occupied labels through the cutoff and the target label modulo a fixed order are
eventually constant along an ultrafilter. -/
theorem exists_frozenLabels (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (s : ℝ) (e : ℕ)
    [NeZero e] : ∃ (A : Finset (ZMod e)) (b : ZMod e),
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ rowResidues (S n) e ⌊s * n⌋₊ = A := by
  have h : ∀ᶠ n : ℕ in U, ∃ A : Finset (ZMod e), ∃ b : ZMod e,
      (n : ZMod e) = b ∧ rowResidues (S n) e ⌊s * n⌋₊ = A :=
    Eventually.of_forall fun n => ⟨_, _, rfl, rfl⟩
  obtain ⟨A, hA⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp h
  obtain ⟨b, hb⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hA
  exact ⟨A, b, hb⟩

/-- **Pair sums by counting.** Let every positive member of `S` be at least `x`. A residue
`t ≡ i + j` is the sum of a label-`i` and a label-`j` member through `E` once the two fibers
outnumber the label sites that cannot pair into `t`. -/
theorem pair_mem_of_count {S : AddSubmonoid ℕ} {E e x t : ℕ} (he : 0 < e) {i j : ZMod e}
    (hx : ∀ z ∈ S, 0 < z → x ≤ z) (hne : (labelMembers S E e i).Nonempty)
    (ht : (t : ZMod e) = i + j)
    (hlow : t + 3 * e <
      e * (labelMembers S E e i).card + e * (labelMembers S E e j).card + 2 * x)
    (hhigh : 2 * E + 3 * e <
      e * (labelMembers S E e i).card + e * (labelMembers S E e j).card + t) :
    t ∈ S := by
  classical
  by_contra htS
  set F := labelMembers S E e i
  set G := labelMembers S E e j
  have hxE : x ≤ E := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨hz1, hzE, hzS, _⟩ := mem_labelMembers.mp hz
    exact (hx z hzS hz1).trans hzE
  let F₁ := F.filter (fun u => u + E < t)
  let F₂ := F.filter (fun u => t < u + x)
  let F₃ := F.filter (fun u => t ≤ u + E ∧ u + x ≤ t)
  have hsplit : F.card ≤ F₁.card + F₂.card + F₃.card := by
    refine (Finset.card_le_card fun u hu => ?_).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    simp only [Finset.mem_union, Finset.mem_filter, F₁, F₂, F₃]
    rcases lt_or_ge (u + E) t with h₁ | h₁
    · exact Or.inl (Or.inl ⟨hu, h₁⟩)
    rcases lt_or_ge t (u + x) with h₂ | h₂
    · exact Or.inl (Or.inr ⟨hu, h₂⟩)
    · exact Or.inr ⟨hu, h₁, h₂⟩
  have hF₁ : e * F₁.card ≤ t - E - 1 - x + e := by
    apply card_mul_le_of_same_label he F₁ i
    intro z hz
    obtain ⟨hzF, hzt⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1, _, hzS, hzi⟩ := mem_labelMembers.mp hzF
    have := hx z hzS hz1
    exact ⟨this, by omega, hzi⟩
  have hF₂ : e * F₂.card ≤ E - (t - x + 1) + e := by
    apply card_mul_le_of_same_label he F₂ i
    intro z hz
    obtain ⟨hzF, hzt⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, hzE, _, hzi⟩ := mem_labelMembers.mp hzF
    exact ⟨by omega, hzE, hzi⟩
  -- The reflections `t - u` of the pairable members avoid the label-`j` members.
  let H := F₃.image (fun u => t - u)
  have hH : H.card = F₃.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    simp only at huv
    omega
  have hdisj : Disjoint H G := by
    refine Finset.disjoint_left.mpr fun v hvH hvG => htS ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvH
    obtain ⟨huF, _, hut⟩ := Finset.mem_filter.mp hu
    have huS := (mem_labelMembers.mp huF).2.2.1
    have hvS := (mem_labelMembers.mp hvG).2.2.1
    have hsum := S.add_mem huS hvS
    rwa [Nat.add_sub_cancel' (by omega)] at hsum
  have hF₃ : e * (H ∪ G).card ≤ E - x + e := by
    apply card_mul_le_of_same_label he (H ∪ G) j
    intro z hz
    rcases Finset.mem_union.mp hz with hzH | hzG
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hzH
      obtain ⟨huF, hut, hux⟩ := Finset.mem_filter.mp hu
      have hui := (mem_labelMembers.mp huF).2.2.2
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.cast_sub (by omega), ht, hui, add_sub_cancel_left]
    · obtain ⟨hz1, hzE, hzS, hzj⟩ := mem_labelMembers.mp hzG
      exact ⟨hx z hzS hz1, hzE, hzj⟩
  rw [Finset.card_union_of_disjoint hdisj, hH, Nat.mul_add] at hF₃
  have hsplit' := Nat.mul_le_mul_left e hsplit
  rw [Nat.mul_add, Nat.mul_add] at hsplit'
  generalize e * F.card = cF at hsplit' hlow hhigh
  generalize e * G.card = cG at hF₃ hlow hhigh
  generalize e * F₁.card = c₁ at hsplit' hF₁
  generalize e * F₂.card = c₂ at hsplit' hF₂
  generalize e * F₃.card = c₃ at hsplit' hF₃
  omega

/-- Pair sums of two labels fill their sum class between `2s - μ i - μ j` and
`2a + μ i + μ j`, up to any fixed margin. -/
theorem eventually_pair_mem {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}
    {e : ℕ} [NeZero e] {μ lam : ZMod e → ℝ} (hP : StandingProfile U S P a) (hs : 0 ≤ s)
    (hl : LabelProfile U S s e μ lam) {i j : ZMod e} (hi : 0 < μ i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in U, ∀ t : ℕ, (t : ZMod e) = i + j → (2 * s - μ i - μ j + ε) * n ≤ t →
      (t : ℝ) ≤ (2 * a + μ i + μ j - ε) * n → t ∈ S n := by
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  filter_upwards [((hl.mass i).add (hl.mass j)).eventually
      (lt_mem_nhds (show μ i + μ j - ε / 3 < μ i + μ j by linarith)),
    hP.scale.eventually (lt_mem_nhds (show a - ε / 6 < a by linarith)),
    ((tendsto_const_div_atTop_nhds_zero_nat (3 * e : ℝ)).mono_left hP.le_atTop).eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith)),
    (hl.mass i).eventually (lt_mem_nhds hi), hP.le_atTop (eventually_gt_atTop 0)]
    with n hF hx h3 hne hn t ht hlo hhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← add_div, lt_div_iff₀ hn'] at hF
  rw [lt_div_iff₀ hn'] at hx
  rw [div_lt_iff₀ hn'] at h3
  have hE : (⌊s * n⌋₊ : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  apply pair_mem_of_count he (E := ⌊s * n⌋₊) (x := leastPositive (S n)) (fun z hz hz0 => Nat.sInf_le ⟨hz0, hz⟩)
    (Finset.card_pos.mp (by_contra fun h => by rw [not_lt, Nat.le_zero] at h; simp [h] at hne)) ht
  · have h : (t : ℝ) + 3 * e < e * (labelMembers (S n) ⌊s * n⌋₊ e i).card +
        e * (labelMembers (S n) ⌊s * n⌋₊ e j).card + 2 * leastPositive (S n) := by
      linarith
    exact_mod_cast h
  · have h : 2 * (⌊s * n⌋₊ : ℝ) + 3 * e < e * (labelMembers (S n) ⌊s * n⌋₊ e i).card +
        e * (labelMembers (S n) ⌊s * n⌋₊ e j).card + t := by
      linarith
    exact_mod_cast h

/-- **Heavy pairs fill a tail.** If two label widths sum beyond `s + a`, their sum class is
eventually filled from `2s - μ i - μ j` on: pair sums cover a window longer than the padding, a
multiple of `e`, and padding fills the rest. -/
theorem pairTail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a y : ℝ} {e : ℕ}
    [NeZero e] {Y : ℕ → ℕ} {μ lam : ZMod e → ℝ} (hP : StandingProfile U S P a) (hs : 0 ≤ s)
    (hl : LabelProfile U S s e μ lam) (hY : IsActualPeriod U S Y y) (hy : y ≤ 4 * a)
    (heY : ∀ᶠ n in U, e ∣ Y n) {i j : ZMod e} (hheavy : s + a < μ i + μ j)
    (hC : 0 ≤ 2 * s - μ i - μ j) :
    LabelTail U S e (i + j) (2 * s - μ i - μ j) := by
  intro ε hε
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  have hj := labelMass_le_width (Nat.pos_of_ne_zero (NeZero.ne e)) hP hs hl j
  rw [max_eq_right (by linarith)] at hj
  have hipos : 0 < μ i := by linarith
  set δ := μ i + μ j - (s + a) with hδdef
  have hδ : 0 < δ := by linarith
  set ε' := min ε (δ / 4)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'δ : ε' ≤ δ / 4 := min_le_right _ _
  filter_upwards [eventually_pair_mem hP hs hl hipos hε', hY.mem, heY,
    hY.tendsto.eventually (gt_mem_nhds (show y < 4 * a + δ by linarith)),
    hY.tendsto.eventually (lt_mem_nhds hY.pos),
    hP.le_atTop (eventually_gt_atTop 0)] with n hpair hYS hdvd hYn hYpos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at hYn
  rw [lt_div_iff₀ hn', zero_mul] at hYpos
  have hYpos' : 0 < Y n := by exact_mod_cast hYpos
  have hfill : ∀ z : ℕ, (z : ZMod e) = i + j → (2 * s - μ i - μ j + ε') * n ≤ z → z ∈ S n := by
    intro z
    induction z using Nat.strong_induction_on with
    | _ z ih =>
      intro hz hzlo
      by_cases hzhi : (z : ℝ) ≤ (2 * a + μ i + μ j - ε') * n
      · exact hpair z hz hzlo hzhi
      push Not at hzhi
      have hYz : Y n ≤ z := by
        have h : (Y n : ℝ) ≤ z := by nlinarith
        exact_mod_cast h
      have hlabel : ((z - Y n : ℕ) : ZMod e) = i + j := by
        rw [Nat.cast_sub hYz, hz, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, sub_zero]
      have hlo : (2 * s - μ i - μ j + ε') * n ≤ ((z - Y n : ℕ) : ℝ) := by
        rw [Nat.cast_sub hYz]
        nlinarith
      have hmem := (S n).add_mem (ih (z - Y n) (by omega) hlabel hlo) hYS
      rwa [Nat.sub_add_cancel hYz] at hmem
  intro z hz hzlo
  exact hfill z hz ((mul_le_mul_of_nonneg_right (by linarith) hn'.le).trans hzlo)

/-- Two label costs add. -/
private theorem labelCost_add {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {c c' : ZMod e}
    {κ κ' : ℝ} (h : LabelCost l S e c κ) (h' : LabelCost l S e c' κ') :
    LabelCost l S e (c + c') (κ + κ') := by
  have hsum := labelCost_sum (r := ![c, c']) (κ := ![κ, κ']) fun i => by
    fin_cases i
    · simpa using h
    · simpa using h'
  simpa [Fin.sum_univ_two] using hsum

/-- The sum of a list of labels costs at most the sum of their costs. -/
private theorem labelCost_list {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    {κ : ZMod e → ℝ} : ∀ rest : List (ZMod e), (∀ r ∈ rest, LabelCost l S e r (κ r)) →
      LabelCost l S e rest.sum (rest.map κ).sum
  | [], _ => by simpa using labelCost_zero (l := l) (S := S) e
  | r :: rest, h => by
    simp only [List.sum_cons, List.map_cons]
    exact labelCost_add (h r List.mem_cons_self)
      (labelCost_list rest fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

/-- **First representatives.** Every label occupied through the cutoff has a representative at
most `(s - μ r) n`, including labels of zero width. -/
theorem labelCost_occupied {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}
    {e : ℕ} [NeZero e] {μ lam : ZMod e → ℝ} (hP : StandingProfile U S P a) (hs : 0 ≤ s)
    (hl : LabelProfile U S s e μ lam) {r : ZMod e}
    (hr : ∀ᶠ n in U, r ∈ rowResidues (S n) e ⌊s * n⌋₊) : LabelCost U S e r (s - μ r) := by
  classical
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  by_cases hpos : 0 < μ r
  · obtain ⟨m, hm, hbound⟩ := labelCost_of_leastScale hP.le_atTop hl hpos
    have hpack := (labelPacking he hP hs hl hpos).1
    exact ⟨m, hm, fun ε hε => (hbound ε hε).mono fun n hn =>
      hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))⟩
  have hr0 : μ r = 0 := le_antisymm (not_lt.mp hpos) (labelMass_nonneg hl r)
  rw [hr0, sub_zero]
  let Q := fun (n m : ℕ) => m ∈ S n ∧ m ≤ ⌊s * n⌋₊ ∧ (m : ZMod e) = r
  have hex : ∀ᶠ n in U, ∃ m, Q n m := hr.mono fun n hn => by
    unfold rowResidues at hn
    obtain ⟨m, hm, hmr⟩ := Finset.mem_image.mp hn
    obtain ⟨hmE, hmS⟩ := Finset.mem_filter.mp hm
    exact ⟨m, hmS, Nat.lt_succ_iff.mp (Finset.mem_range.mp hmE), hmr⟩
  let m := fun n => if h : ∃ m, Q n m then h.choose else 0
  have hm : ∀ᶠ n in U, Q n (m n) := hex.mono fun n hn => by
    simp only [m, hn, ↓reduceDIte]
    exact hn.choose_spec
  refine ⟨m, hm.mono fun n hn => ⟨hn.1, hn.2.2⟩, fun ε hε => hm.mono fun n hn => ?_⟩
  calc
    (m n : ℝ) ≤ ⌊s * n⌋₊ := by exact_mod_cast hn.2.1
    _ ≤ s * n := Nat.floor_le (by positivity)
    _ ≤ (s + ε) * n := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

/-- **A11, fixed-order width rows.** Fix an order `e` dividing a padding `Y n` of scale at most
`4a`, and freeze the occupied labels `A` through `s n`, including zero, and the target label
`b`. The label masses in units of `n / e` sum to `e P(s)` over `A` and satisfy the width rows. -/
theorem fixedOrder_widths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a y : ℝ}
    {e : ℕ} [NeZero e] {Y : ℕ → ℕ} {A : Finset (ZMod e)} {b : ZMod e}
    (hP : StandingProfile U S P a) (has : a ≤ s) (hY : IsActualPeriod U S Y y)
    (hy : y ≤ 4 * a) (heY : ∀ᶠ n in U, e ∣ Y n)
    (hA : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ rowResidues (S n) e ⌊s * n⌋₊ = A) :
    ∃ w : ZMod e → ℝ, ∑ z ∈ A, w z = e * P s ∧ FourFullWidths s A b a w := by
  classical
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  have hs : 0 ≤ s := ha.trans has
  obtain ⟨μ, lam, hl⟩ := exists_labelProfile U hs e
  have hwidth (r : ZMod e) : μ r ≤ s - a := by
    have h := labelMass_le_width he hP hs hl r
    rwa [max_eq_right (by linarith)] at h
  have hzero (r : ZMod e) (hr : r ∉ A) : μ r = 0 := by
    have hz : ∀ᶠ n : ℕ in U, (e * (labelMembers (S n) ⌊s * n⌋₊ e r).card : ℝ) / n = 0 :=
      hA.mono fun n hn => by
        have hf : labelMembers (S n) ⌊s * n⌋₊ e r = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨_, hzt, hzS, hzr⟩ := mem_labelMembers.mp hz
          apply hr
          rw [← hn.2, ← hzr]
          exact natCast_mem_rowResidues hzS hzt
        simp [hf]
    exact tendsto_nhds_unique (hl.mass r)
      (tendsto_const_nhds.congr' (hz.mono fun n hn => hn.symm))
  have hocc (r : ZMod e) (hr : r ∈ A) : LabelCost U S e r (s - μ r) :=
    labelCost_occupied hP hs hl (hA.mono fun n hn => hn.2 ▸ hr)
  refine ⟨μ, ?_, ⟨labelMass_nonneg hl, hzero, fun r _ => hwidth r,
    fun x _ y _ => Row0.labelMass_translation hP ha hs hl x y, ?_⟩⟩
  · rw [← sum_labelMass hP.toIsProfile hl]
    exact Finset.sum_subset (Finset.subset_univ A) fun r _ hr => hzero r hr
  intro x _ y _ rest hrest hword
  by_cases hlight : μ x + μ y ≤ s + a
  · exact Or.inl hlight
  right
  push Not at hlight
  have hC : 0 ≤ 2 * s - μ x - μ y := by linarith [hwidth x, hwidth y]
  have htail := labelTail_add_labelCost hC (pairTail hP hs hl hY hy heY hlight hC)
    (labelCost_list (κ := fun r => s - μ r) rest fun r hr => hocc r (hrest r hr))
  rw [hword] at htail
  have hone := one_le_of_labelTail_target hP (hA.mono fun n hn => hn.1) htail
  have hmap (rest : List (ZMod e)) :
      (rest.map fun r => s - μ r).sum = rest.length * s - (rest.map μ).sum := by
    induction rest with
    | nil => simp
    | cons r rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      push_cast
      ring
  rw [hmap rest] at hone
  push_cast
  linarith

end Erdos361.A11
