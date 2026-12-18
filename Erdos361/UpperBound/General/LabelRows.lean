module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Rows for label tails and costs -/

@[expose] public section

open Filter Topology

namespace Erdos361

/-- The zero label has an element of cost zero. -/
theorem labelCost_zero {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} (e : ℕ) :
    LabelCost l S e 0 0 := by
  refine ⟨fun _ => 0, Eventually.of_forall fun n => ⟨(S n).zero_mem, by simp⟩, ?_⟩
  intro ε hε
  exact Eventually.of_forall fun n => by simpa using mul_nonneg hε.le (Nat.cast_nonneg n)

/-- A sum of labels with cost bounds has cost at most the sum of those bounds. -/
theorem labelCost_sum {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e h : ℕ}
    {r : Fin h → ZMod e} {κ : Fin h → ℝ} (hcost : ∀ i, LabelCost l S e (r i) (κ i)) :
    LabelCost l S e (∑ i, r i) (∑ i, κ i) := by
  classical
  choose m hm hbound using hcost
  refine ⟨fun n => ∑ i, m i n, ?_, ?_⟩
  · filter_upwards [eventually_all.2 hm] with n hn
    refine ⟨(S n).sum_mem fun i _ => (hn i).1, ?_⟩
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (hn i).2
  · intro ε hε
    let δ := ε / ((h : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hsmall : (h : ℝ) * δ ≤ ε := by
      calc
        (h : ℝ) * δ ≤ ((h : ℝ) + 1) * δ := by linarith
        _ = ε := by dsimp [δ]; field_simp
    filter_upwards [eventually_all.2 fun i => hbound i δ hδ] with n hn
    calc
      ((∑ i, m i n : ℕ) : ℝ) = ∑ i, (m i n : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ i, (κ i + δ) * n := Finset.sum_le_sum fun i _ => hn i
      _ = ((∑ i, κ i) + (h : ℝ) * δ) * n := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp
      _ ≤ ((∑ i, κ i) + ε) * n :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Add an element of the second label to the tail of the first. -/
theorem labelTail_add_labelCost {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    {c c' : ZMod e} {C κ : ℝ} (hC : 0 ≤ C) (htail : LabelTail l S e c C)
    (hcost : LabelCost l S e c' κ) : LabelTail l S e (c + c') (C + κ) := by
  obtain ⟨m, hm, hbound⟩ := hcost
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  filter_upwards [hm, hbound (ε / 2) hhalf, htail (ε / 2) hhalf] with n hmn hmε htn
  intro z hzr hz
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hzm : m n ≤ z := Nat.cast_le.mp (hmε.trans ((mul_le_mul_of_nonneg_right
    (show κ + ε / 2 ≤ C + κ + ε by linarith) hn).trans hz))
  have hmod : ((z - m n : ℕ) : ZMod e) = c := by
    rw [Nat.cast_sub hzm, hzr, hmn.2, add_sub_cancel_right]
  have hbudget : (C + ε / 2) * n ≤ ((z - m n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hzm]
    linarith
  simpa only [Nat.sub_add_cancel hzm] using (S n).add_mem (htn _ hmod hbudget) hmn.1

/-- The least scale of a positive-mass label is an element cost for that label. -/
theorem labelCost_of_leastScale {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {s : ℝ} {e : ℕ}
    {μ lam : ZMod e → ℝ} (hl : l ≤ atTop) (hL : LabelProfile l S s e μ lam)
    {r : ZMod e} (hμ : 0 < μ r) : LabelCost l S e r (lam r) := by
  obtain ⟨m, hm, hlim⟩ := hL.least r hμ
  refine ⟨m, ?_, ?_⟩
  · filter_upwards [hm] with n hn
    exact (mem_labelMembers.mp hn.1).2.2
  · intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds (show lam r < lam r + ε by linarith)),
      hl (eventually_gt_atTop 0)] with n hn hn0
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn0)).mp hn).le

/-- A tail at the complement of a repeated label constrains its least positive scale. -/
theorem labelLeastRow {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {e k : ℕ} {b r : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile l S P a) (hL : LabelProfile l S s e μ lam)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod e) = b) (hμ : 0 < μ r) (hC : 0 ≤ C)
    (htail : LabelTail l S e (b - k • r) C) : 1 - C ≤ (k : ℝ) * lam r := by
  have hcost : LabelCost l S e (k • r) ((k : ℝ) * lam r) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (labelCost_sum (h := k) fun _ => labelCost_of_leastScale hP.le_atTop hL hμ)
  have htarget : LabelTail l S e b (C + (k : ℝ) * lam r) := by
    simpa only [sub_add_cancel] using labelTail_add_labelCost hC htail hcost
  linarith [one_le_of_labelTail_target hP hb htarget]

/-- A tail at the complement of a word bounds the total mass of its labels, counted with
multiplicity. -/
theorem labelTailRow {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {e h : ℕ} {b : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile l S P a) (hL : LabelProfile l S s e μ lam) (hs : 0 ≤ s) (he : 0 < e)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod e) = b) (r : Fin h → ZMod e) (hμ : ∀ i, 0 < μ (r i))
    (hC : 0 ≤ C) (htail : LabelTail l S e (b - ∑ i, r i) C) :
    (∑ i, μ (r i)) ≤ (h : ℝ) * s - 1 + C := by
  have hcost := labelCost_sum fun i => labelCost_of_leastScale hP.le_atTop hL (hμ i)
  have htarget : LabelTail l S e b (C + ∑ i, lam (r i)) := by
    simpa only [sub_add_cancel] using labelTail_add_labelCost hC htail hcost
  have hpack := Finset.sum_le_sum (s := Finset.univ) fun i _ => (labelPacking he hP hs hL (hμ i)).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hpack
  linarith [one_le_of_labelTail_target hP hb htarget]

/-- A tail of a label through a nonnegative cutoff contributes at least the nonnegative interval
width to the normalized mass of that label. -/
theorem labelTail_lowerWidth {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {s C : ℝ} {e : ℕ} {r : ZMod e} {μ lam : ZMod e → ℝ} (hl : l ≤ atTop)
    (hL : LabelProfile l S s e μ lam) (he : 0 < e) (hC : 0 ≤ C)
    (htail : LabelTail l S e r C) : max 0 (s - C) ≤ μ r := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  apply max_le (labelMass_nonneg hL r)
  apply le_of_forall_sub_le
  intro ε hε
  have herr : Tendsto (fun n : ℕ => (2 * (e : ℝ) + 1) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hl
  have hlim : Tendsto (fun n : ℕ => (e * (labelMembers (S n) ⌊s * n⌋₊ e r).card : ℝ) / n +
      (2 * (e : ℝ) + 1) / n) l (𝓝 (μ r)) := by
    simpa only [add_zero] using (hL.mass r).add herr
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [htail ε hε, hl (eventually_gt_atTop 0)] with n htn hn
  let E := ⌊s * n⌋₊
  let L := ⌊(C + ε) * n⌋₊
  let I := Finset.Ico (L / e + 1) (E / e)
  have hcard : I.card ≤ (labelMembers (S n) E e r).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => e * j + r.val)
    · intro j hj
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
      have hpos := Nat.mul_le_mul_left e hlo
      have htop := Nat.mul_le_mul_left e (Nat.succ_le_of_lt hhi)
      have hdivL := Nat.div_add_mod L e
      have hmodL := Nat.mod_lt L he
      have hdivE := Nat.div_add_mod E e
      have hval := ZMod.val_lt r
      rw [Nat.mul_add, Nat.mul_one] at hpos
      rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at htop
      have hlo' : L < e * j + r.val := by omega
      have hr : ((e * j + r.val : ℕ) : ZMod e) = r := by simp
      change e * j + r.val ∈ labelMembers (S n) E e r
      exact mem_labelMembers.mpr ⟨by omega, by omega,
        htn _ hr (Nat.lt_of_floor_lt hlo').le, hr⟩
    · intro j _ j' _ hj
      exact Nat.eq_of_mul_eq_mul_left he (Nat.add_right_cancel hj)
  have hlen := Nat.mul_le_mul_left e hcard
  rw [show I.card = E / e - (L / e + 1) by simp [I], Nat.mul_sub, Nat.mul_add, Nat.mul_one] at hlen
  have hdivL := Nat.div_add_mod L e
  have hdivE := Nat.div_add_mod E e
  have hmodE := Nat.mod_lt E he
  have hcount : E ≤ L + e * (labelMembers (S n) E e r).card + 2 * e := by omega
  have hcount' : (E : ℝ) ≤ (L : ℝ) + e * (labelMembers (S n) E e r).card + 2 * e := by
    exact_mod_cast hcount
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL' : (L : ℝ) ≤ (C + ε) * n := Nat.floor_le (by positivity)
  have hE' : s * n < (E : ℝ) + 1 := Nat.lt_floor_add_one _
  change s - C - ε ≤ (e * (labelMembers (S n) E e r).card : ℝ) / n + (2 * (e : ℝ) + 1) / n
  rw [← add_div, le_div_iff₀ hn']
  linarith

/-- An upper bound valid with every sufficiently small positive slack holds at zero slack. -/
private theorem le_of_labelSlack {x y cap : ℝ} (hcap : 0 < cap)
    (h : ∀ δ, 0 < δ → δ < cap → x ≤ y + 2 * δ) : x ≤ y := by
  by_contra! hxy
  let δ := min (cap / 2) ((x - y) / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδcap : δ < cap := (min_le_left _ _).trans_lt (by linarith)
  have hδxy : δ ≤ (x - y) / 4 := min_le_right _ _
  linarith [h δ hδ hδcap]

/-- The larger of two natural cutoffs lies below the larger real cutoff when one is nonnegative. -/
private theorem cast_max_floor_mul_le {s : ℝ} (hs : 0 ≤ s) (C : ℝ) (n : ℕ) :
    ((max ⌊s * n⌋₊ ⌊C * n⌋₊ : ℕ) : ℝ) ≤ max s C * n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ max s C := hs.trans (le_max_left _ _)
  have hfloor : max ⌊s * n⌋₊ ⌊C * n⌋₊ ≤ ⌊max s C * n⌋₊ :=
    max_le (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hn))
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hn))
  exact (Nat.cast_le.mpr hfloor).trans (Nat.floor_le (mul_nonneg hm hn))

/-- Subtracting a member at most the omitted target produces another omitted target. -/
private theorem omitted_sub {S : AddSubmonoid ℕ} {n m : ℕ} (hn : n ∉ S)
    (hm : m ∈ S) (hle : m ≤ n) : n - m ∉ S := by
  simpa only [List.sum_singleton] using
    (Shared.reflection S n hn).1 [m]
      (fun z hz => by simpa only [List.mem_singleton.mp hz] using hm)
      (by simpa only [List.sum_singleton] using hle)

/-- The occupied receiver sites and the reflected low sums are disjoint in `[x, K]`. -/
private theorem card_reflections_add_receiver {S : AddSubmonoid ℕ} {e E K τ x : ℕ}
    (he : 0 < e) (hτ : τ ∉ S) (hEK : E ≤ K) (A : Finset ℕ) (c : ZMod e)
    (hmin : ∀ z ∈ labelMembers S E e c, x ≤ z)
    (hA : ∀ z ∈ A, 0 < z ∧ z + x ≤ τ ∧ z ∈ S ∧ (z : ZMod e) = (τ : ZMod e) - c)
    (htail : ∀ z : ℕ, K < z → z < τ → (z : ZMod e) = c → z ∈ S) :
    e * (A.card + (labelMembers S E e c).card) ≤ K - x + e := by
  classical
  let D := A.image (fun z => τ - z)
  have hD : ∀ z ∈ D, x ≤ z ∧ z ≤ K ∧ (z : ZMod e) = c ∧ z ∉ S := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hw0, hwτ, hwS, hwr⟩ := hA w hw
    have hwle : w ≤ τ := by omega
    have hn := omitted_sub hτ hwS hwle
    have hlabel : ((τ - w : ℕ) : ZMod e) = c := by
      rw [Nat.cast_sub hwle, hwr]
      abel
    exact ⟨by omega, le_of_not_gt fun hz => hn (htail _ hz (by omega) hlabel), hlabel, hn⟩
  have hdisj : Disjoint D (labelMembers S E e c) := by
    rw [Finset.disjoint_left]
    intro z hzD hzB
    exact (hD z hzD).2.2.2 (mem_labelMembers.mp hzB).2.2.1
  have hcard := card_mul_le_of_same_label (lo := x) (hi := K) he
    (D ∪ labelMembers S E e c) c (fun z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · exact ⟨(hD z hz).1, (hD z hz).2.1, (hD z hz).2.2.1⟩
      · exact ⟨hmin z hz, (mem_labelMembers.mp hz).2.1.trans hEK, (mem_labelMembers.mp hz).2.2.2⟩)
  have hinj : Set.InjOn (fun z : ℕ => τ - z) A := by
    intro u hu v hv huv
    change τ - u = τ - v at huv
    have hu' := (hA u hu).2.1
    have hv' := (hA v hv).2.1
    omega
  rw [Finset.card_union_of_disjoint hdisj, show D.card = A.card from Finset.card_image_of_injOn hinj]
    at hcard
  exact hcard

/-- Split the word sumset at `τ - x`. The low sums reflect into vacancies of the receiver
label. The high sums use at most the positive part of the excess budget, up to a rounding term. -/
private theorem labelSumRowFinite (hGrowth : Shared.SumsetGrowth)
    {S : AddSubmonoid ℕ} {e E K τ x h : ℕ} (he : 0 < e) (hh : 1 ≤ h) (hτ : τ ∉ S)
    (hEK : E ≤ K) (hxE : x ≤ E) (r : Fin h → ZMod e) (c : ZMod e)
    (hr : ∑ i, r i = (τ : ZMod e) - c) (hne : ∀ i, (labelMembers S E e (r i)).Nonempty)
    (hmin : ∀ z ∈ labelMembers S E e c, x ≤ z)
    (htail : ∀ z : ℕ, K < z → z < τ → (z : ZMod e) = c → z ∈ S) :
    (e : ℝ) * ((labelMembers S E e c).card + ∑ i, ((labelMembers S E e (r i)).card : ℝ)) ≤
      (K : ℝ) - x + max 0 ((h : ℝ) * E - τ + x) + ((h : ℝ) + 1) * e := by
  classical
  let X (i : Fin h) := labelMembers S E e (r i)
  let Y := OpenMathAgents.sumFinset X
  let low := Y.filter (fun z => z + x ≤ τ)
  let high := Y.filter (fun z => ¬ z + x ≤ τ)
  have hY : ∀ z ∈ Y, 0 < z ∧ z ≤ h * E ∧ z ∈ S ∧ (z : ZMod e) = (τ : ZMod e) - c := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hz
    have hv' (i : Fin h) := mem_labelMembers.mp (hv i)
    refine ⟨Finset.sum_pos (fun i _ => (hv' i).1) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩,
      ?_, S.sum_mem fun i _ => (hv' i).2.2.1, ?_⟩
    · calc
        (∑ i, v i) ≤ ∑ _i : Fin h, E := Finset.sum_le_sum fun i _ => (hv' i).2.1
        _ = h * E := by simp
    · rw [Nat.cast_sum, ← hr]
      exact Finset.sum_congr rfl fun i _ => (hv' i).2.2.2
  have hlow := card_reflections_add_receiver he hτ hEK low c hmin (fun z hz => by
    obtain ⟨hzY, hzτ⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz0, _, hzS, hzr⟩ := hY z hzY
    exact ⟨hz0, hzτ, hzS, hzr⟩) htail
  have hhigh := card_mul_le_of_same_label (lo := τ - x) (hi := h * E) he high ((τ : ZMod e) - c)
    (fun z hz => by
      obtain ⟨hzY, hzτ⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, hzE, _, hzr⟩ := hY z hzY
      exact ⟨by omega, hzE, hzr⟩)
  have hcast : ((h * E - (τ - x) : ℕ) : ℝ) ≤ max 0 ((h : ℝ) * E - τ + x) := by
    by_cases hle : τ - x ≤ h * E
    · have hτx : (τ : ℝ) ≤ ((τ - x : ℕ) : ℝ) + x := by
        exact_mod_cast (show τ ≤ τ - x + x by omega)
      rw [Nat.cast_sub hle, Nat.cast_mul]
      exact le_max_of_le_right (by linarith)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
      exact le_max_left _ _
  have hhigh' : (e : ℝ) * high.card ≤ ((h * E - (τ - x) : ℕ) : ℝ) + e := by
    exact_mod_cast hhigh
  have hlow' : (e : ℝ) * (low.card + (labelMembers S E e c).card) ≤ (K : ℝ) - x + e := by
    rw [← Nat.cast_sub (hxE.trans hEK)]
    exact_mod_cast hlow
  have hsplit : low.card + high.card = Y.card := Finset.card_filter_add_card_filter_not _
  have hgrow : ∑ i, (X i).card ≤ low.card + high.card + (h - 1) := by
    rw [hsplit]
    exact hGrowth h X hh hne
  have hgrow' : (∑ i, ((X i).card : ℝ)) ≤ (low.card : ℝ) + high.card + ((h : ℝ) - 1) := by
    have hsub : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub hh, Nat.cast_one]
    rw [← hsub]
    exact_mod_cast hgrow
  change (e : ℝ) * ((labelMembers S E e c).card + ∑ i, ((X i).card : ℝ)) ≤ _
  nlinarith only [hhigh', hcast, hlow', mul_le_mul_of_nonneg_left hgrow' (Nat.cast_nonneg (α := ℝ) e)]

/-- A positive-mass label eventually has at least one member in the prefix. -/
private theorem eventually_labelMembers_nonempty {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {s : ℝ} {e : ℕ} {μ lam : ZMod e → ℝ} (hL : LabelProfile l S s e μ lam)
    {r : ZMod e} (hμ : 0 < μ r) : ∀ᶠ n in l, (labelMembers (S n) ⌊s * n⌋₊ e r).Nonempty := by
  obtain ⟨m, hm, -⟩ := hL.least r hμ
  exact hm.mono fun n hn => ⟨m n, hn.1⟩

/-- Apply the finite split of the word sumset with the zero label as receiver and lower endpoint
zero. -/
theorem labelDeficitRow {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C κ : ℝ} {e h : ℕ} {b : ZMod e} {μ lam : ZMod e → ℝ}
    (hGrowth : Shared.SumsetGrowth) (hP : StandingProfile l S P a)
    (hL : LabelProfile l S s e μ lam) (hs : 0 ≤ s) (he : 0 < e)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod e) = b) (hh : 1 ≤ h) (r : Fin h → ZMod e)
    (hμ : ∀ i, 0 < μ (r i)) (hκ : κ < 1) (hcost : LabelCost l S e (b - ∑ i, r i) κ)
    (htail : LabelTail l S e 0 C) :
    μ 0 + ∑ i, μ (r i) ≤ s + max 0 ((h : ℝ) * s + κ - 1) + max 0 (C - s) := by
  let E (n : ℕ) := ⌊s * n⌋₊
  let Δ := max 0 ((h : ℝ) * s + κ - 1)
  let B := max s C + Δ
  have hB : B = s + Δ + max 0 (C - s) := by
    dsimp [B]
    simp only [max_def]
    split_ifs <;> linarith
  change μ 0 + ∑ i, μ (r i) ≤ s + Δ + max 0 (C - s)
  rw [← hB]
  obtain ⟨m, hm, hcost⟩ := hcost
  have hne : ∀ᶠ n in l, ∀ i, (labelMembers (S n) (E n) e (r i)).Nonempty :=
    eventually_all.2 fun i => eventually_labelMembers_nonempty hL (hμ i)
  have hsum := (hL.mass 0).add (tendsto_finsetSum Finset.univ fun i _ => hL.mass (r i))
  have herr : Tendsto (fun n : ℕ => ((h : ℝ) + 1) * e / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
  apply le_of_labelSlack (cap := 1 - κ) (by linarith)
  intro δ hδ hδκ
  have hlim : Tendsto (fun n : ℕ => B + 2 * δ + ((h : ℝ) + 1) * e / n) l (𝓝 (B + 2 * δ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add herr
  apply le_of_tendsto_of_tendsto hsum hlim
  filter_upwards [hP.omits, hb, hm, hcost δ hδ, htail δ hδ, hne,
    hP.le_atTop (eventually_gt_atTop 0)] with n hskip hbn hmn hmnδ htn hne hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (m n : ℝ) < n := hmnδ.trans_lt (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (show κ + δ < 1 by linarith) hn')
  have hmnle : m n ≤ n := Nat.cast_le.mp hmR.le
  let τ := n - m n
  let K := max (E n) ⌊(C + δ) * n⌋₊
  have hτ : τ ∉ S n := omitted_sub hskip hmn.1 hmnle
  have hτr : (∑ i, r i) = (τ : ZMod e) - 0 := by
    dsimp [τ]
    rw [Nat.cast_sub hmnle, hbn, hmn.2]
    abel
  have hKtail (z : ℕ) (hz : K < z) (_ : z < τ) (hzr : (z : ZMod e) = 0) :
      z ∈ S n := htn z hzr (Nat.lt_of_floor_lt ((le_max_right _ _).trans_lt hz)).le
  have hfin := labelSumRowFinite hGrowth he hh hτ (le_max_left _ _) (Nat.zero_le (E n))
    r 0 hτr hne (fun _ _ => Nat.zero_le _) hKtail
  simp only [Nat.cast_zero, sub_zero, add_zero] at hfin
  have hK' := cast_max_floor_mul_le hs (C + δ) n
  have hKbound : (K : ℝ) ≤ (max s C + δ) * n := hK'.trans (mul_le_mul_of_nonneg_right
    (max_le (by linarith [le_max_left s C]) (by linarith [le_max_right s C])) hn'.le)
  have hE' : (E n : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs hn'.le)
  have hbudget : (h : ℝ) * (E n : ℝ) - τ ≤ (Δ + δ) * n := by
    have htop := mul_le_mul_of_nonneg_left hE' (Nat.cast_nonneg (α := ℝ) h)
    have hd := mul_le_mul_of_nonneg_right (le_max_right 0 ((h : ℝ) * s + κ - 1)) hn'.le
    change _ - ((n - m n : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sub hmnle]
    dsimp [Δ]
    nlinarith
  have hmax : max 0 ((h : ℝ) * (E n : ℝ) - τ) ≤ (Δ + δ) * n :=
    max_le (mul_nonneg (add_nonneg (le_max_left _ _) hδ.le) hn'.le) hbudget
  change (e * (labelMembers (S n) (E n) e 0).card : ℝ) / n +
    (∑ i, (e * ((labelMembers (S n) (E n) e (r i)).card : ℝ)) / n) ≤
      B + 2 * δ + ((h : ℝ) + 1) * e / n
  rw [← Finset.sum_div, ← Finset.mul_sum, ← add_div, ← mul_add, div_le_iff₀ hn', add_mul,
    div_mul_cancel₀ _ hn'.ne']
  dsimp [B]
  linarith

/-- Reflect the low sums of the other slots into the receiver's residue class. Its least scale
allows any lower bound `o ≤ lam (r 0)`. -/
theorem labelReceiverRow {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C κ o : ℝ} {e h : ℕ} {b : ZMod e} {μ lam : ZMod e → ℝ}
    (hGrowth : Shared.SumsetGrowth) (hP : StandingProfile l S P a)
    (hL : LabelProfile l S s e μ lam) (hs : 0 < s) (he : 0 < e)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod e) = b) (hh : 2 ≤ h) (r : Fin h → ZMod e)
    (hμ : ∀ i, 0 < μ (r i)) (hκ : κ < 1)
    (hcost : LabelCost l S e (b - ∑ i, r i) κ)
    (htail : LabelTail l S e (r ⟨0, by omega⟩) C) (ho : o ≤ lam (r ⟨0, by omega⟩)) :
    ∑ i, μ (r i) ≤ (h : ℝ) * s + κ - 1 + max 0 (C - s) +
      max 0 (1 - κ - ((h : ℝ) - 1) * s - o) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  simp only [Nat.cast_succ, add_sub_cancel_right]
  let E (n : ℕ) := ⌊s * n⌋₊
  let first : Fin k.succ := 0
  change o ≤ lam (r first) at ho
  let A := (k : ℝ) * s - 1 + κ
  let B := max s C + max (-o) A
  have hB : B = ((k : ℝ) + 1) * s + κ - 1 + max 0 (C - s) + max 0 (1 - κ - (k : ℝ) * s - o) := by
    dsimp [B, A]
    simp only [max_def]
    split_ifs <;> linarith
  rw [← hB]
  obtain ⟨x, hx, hxlim⟩ := hL.least (r first) (hμ first)
  obtain ⟨m, hm, hcost⟩ := hcost
  have hnonempty : ∀ᶠ n in l, ∀ i, (labelMembers (S n) (E n) e (r i)).Nonempty :=
    eventually_all.2 fun i => eventually_labelMembers_nonempty hL (hμ i)
  have hsum := tendsto_finsetSum Finset.univ fun i _ => hL.mass (r i)
  have herr : Tendsto (fun n : ℕ => ((k : ℝ) + 1) * e / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
  apply le_of_labelSlack (cap := 1 - κ) (by linarith)
  intro δ hδ hδκ
  have hlim : Tendsto (fun n : ℕ => B + 2 * δ + ((k : ℝ) + 1) * e / n) l
      (𝓝 (B + 2 * δ)) := by simpa only [add_zero] using tendsto_const_nhds.add herr
  apply le_of_tendsto_of_tendsto hsum hlim
  have hxo : ∀ᶠ n in l, o - δ < (x n : ℝ) / n :=
    hxlim.eventually (lt_mem_nhds (show o - δ < lam (r first) by linarith))
  filter_upwards [hP.omits, hb, hm, hcost δ hδ, htail δ hδ, hx, hxo, hnonempty,
    hP.le_atTop (eventually_gt_atTop 0)] with n hskip hbn hmn hmnδ htn hxn hxon hne hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (m n : ℝ) < n := hmnδ.trans_lt (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (show κ + δ < 1 by linarith) hn')
  have hmnle : m n ≤ n := Nat.cast_le.mp hmR.le
  let τ := n - m n
  let K := max (E n) ⌊(C + δ) * n⌋₊
  have hτ : τ ∉ S n := omitted_sub hskip hmn.1 hmnle
  have hτr : (∑ i, r i) = (τ : ZMod e) := by
    dsimp [τ]
    rw [Nat.cast_sub hmnle, hbn, hmn.2]
    abel
  have hEK : E n ≤ K := le_max_left _ _
  have hKtail (z : ℕ) (hz : K < z) (_ : z < τ) (hzr : (z : ZMod e) = r first) :
      z ∈ S n := htn z hzr (Nat.lt_of_floor_lt ((le_max_right _ _).trans_lt hz)).le
  have hE : x n ≤ E n := (mem_labelMembers.mp hxn.1).2.1
  have hτtail : ∑ i : Fin k, r i.succ = (τ : ZMod e) - r first := by
    rw [Fin.sum_univ_succ] at hτr
    rw [← hτr]
    dsimp [first]
    abel
  have hfin := labelSumRowFinite hGrowth he (show 1 ≤ k by omega) hτ hEK hE
    (fun i : Fin k => r i.succ) (r first) hτtail (fun i => hne i.succ) hxn.2 hKtail
  have hmaxRewrite (X Y : ℝ) : -X + max 0 (Y + X) = max (-X) Y := by
    simp only [max_def]
    split_ifs <;> linarith
  have hfin' : (e : ℝ) * ∑ i, ((labelMembers (S n) (E n) e (r i)).card : ℝ) ≤
      (K : ℝ) + max (-(x n : ℝ)) ((k : ℝ) * (E n : ℝ) - τ) + ((k : ℝ) + 1) * e := by
    rw [Fin.sum_univ_succ, ← hmaxRewrite]
    exact hfin.trans_eq (by ring)
  have hK' := cast_max_floor_mul_le hs.le (C + δ) n
  have hKbound : (K : ℝ) ≤ (max s C + δ) * n := hK'.trans (mul_le_mul_of_nonneg_right
    (max_le (by linarith [le_max_left s C]) (by linarith [le_max_right s C])) hn'.le)
  have hxbound : -(x n : ℝ) ≤ (max (-o) A + δ) * n := by
    rw [lt_div_iff₀ hn'] at hxon
    have ho' := mul_le_mul_of_nonneg_right (le_max_left (-o) A) hn'.le
    nlinarith
  have hE' : (E n : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs.le hn'.le)
  have hbudget : (k : ℝ) * (E n : ℝ) - τ ≤ (max (-o) A + δ) * n := by
    have hi := mul_le_mul_of_nonneg_left hE' (Nat.cast_nonneg (α := ℝ) k)
    have ha' := mul_le_mul_of_nonneg_right (le_max_right (-o) A) hn'.le
    change _ - ((n - m n : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sub hmnle]
    dsimp [A] at ha'
    nlinarith
  have hmax := max_le hxbound hbudget
  change (∑ i, (e * ((labelMembers (S n) (E n) e (r i)).card : ℝ)) / n) ≤
    B + 2 * δ + ((k : ℝ) + 1) * e / n
  rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  dsimp [B]
  linarith

end Erdos361
