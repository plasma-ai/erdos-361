module

public import Erdos361.Certificates.T4Generator.HighRate
public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Rows.Row19.EarlyTop

import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.OccupiedFiberCost
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Rows.Row19.Windows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The high-rate block rows

A high-rate block row caps `w` consecutive windows, that is the window of length `Y = w a` at
the cutoff `t`, by the rate `p/d` of its length. The period `w x` is an actual period of scale
`Y`, and `h` copies of the window fit the budget `h t ≤ 1 + Y`. Word omission and Kneser in
the stabilizer quotient give an order `e ∤ n` where the projected window `A ∋ 0` has an
`h`-fold sumset that misses the target and at most `highRankCap h e` labels.

Suppose the window holds more than `p/d` of `Y`. Then `|A| > p e/d`, so the order is below
`highOrderBound h p d`, and at the orders the kernel check `highOrdersOK` allows, `A` is a
listed saturated support whose fibers miss less than `δ = |A| - p e/d < 1/4` of one fiber in
all. Any two fibers fill their sum label from `2 t - (2 - 2 δ) Y`, and every fiber is more
than half full, so its label costs at most `t - Y/2`. The witnesses of the support then bound
the least members of every label, and the label masses put the profile at the run's cutoff at
most the benchmark, which the kernel check `highTupleOK` confirms. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator
open Erdos361.Certificates.T4Receivers (maskSet mem_maskSet)
open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-! ### The word cap -/

/-- A family sumset is the pointwise sum of the family of finsets. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- The sumset of `k` copies of one finset is its `k`-fold sumset. -/
private theorem sumFinset_const {G : Type} [AddCommMonoid G] [DecidableEq G] (k : ℕ)
    (A : Finset G) : sumFinset (fun _ : Fin k => A) = k • A := by
  rw [sumFinset_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- **Word cap of one window.** For a word of `h ≥ 1` copies of one window, pass to the
stabilizer quotient. The projected window `A ∋ 0` has an `h`-fold sumset that misses the
target, Kneser gives `h |A| + 2 ≤ e + h`, and at an even target the half-word reflection
for even `h` bounds `|A|` by `highRankCap h e`. Each label contributes at most one label
period. -/
theorem highWordWindowCap {S : AddSubmonoid ℕ} {n x T h : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hn : n ∉ S) (hnE : Even n) (hh : 1 ≤ h) (hbudget : h * T + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧ ¬ e ∣ n ∧ 0 ∈ topLabels S x T e ∧
      (n : ZMod e) ∉ h • topLabels S x T e ∧ h * (topLabels S x T e).card + 2 ≤ e + h ∧
      (topLabels S x T e).card ≤ highRankCap h e ∧
      (rowResidues S x T).card ≤ (topLabels S x T e).card * (x / e) := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let R := fun _ : Fin h => rowResidues S x T
  have ht : ∑ _i : Fin h, T = h * T := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmiss := Shared.wordOmission S n x _ (fun _ : Fin h => T) hn hxS hx (by rwa [ht])
  obtain ⟨e, hex, he, hpre, -, hpref, hplain, hsize⟩ :=
    Shared.kneserZModQuotient x h R hh (fun _ => ⟨0, zero_mem_rowResidues S x T⟩)
  let _ : NeZero e := ⟨he.ne'⟩
  let π : ZMod x → ZMod e := ZMod.cast
  let A := topLabels S x T e
  have h0 : (0 : ZMod e) ∈ A :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x T, ZMod.cast_zero⟩
  have hAmiss : (n : ZMod e) ∉ h • A := by
    intro hmem
    apply hmiss
    apply (hpre (n : ZMod x)).mpr
    change π (n : ZMod x) ∈ sumFinset (fun _ : Fin h => A)
    rwa [sumFinset_const, show π (n : ZMod x) = (n : ZMod e) from ZMod.cast_natCast hex n]
  have hndvd : ¬ e ∣ n := by
    intro hdvd
    apply hAmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr hdvd]
    simpa using Finset.nsmul_mem_nsmul (n := h) h0
  have hplainA : h * A.card + 2 ≤ e + h := by
    have h1 := hplain (n : ZMod x) hmiss
    simp only [R, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact h1
  have hA1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hsplit (m : ℕ) : m * (A.card - 1) + m = m * A.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hA1]
  have hcap : A.card ≤ highRankCap h e := by
    by_cases hodd : h % 2 = 1
    · simp only [highRankCap, hodd, ↓reduceIte]
      have hmul : (A.card - 1) * h ≤ e - 2 := by
        have := hsplit h
        rw [Nat.mul_comm]
        omega
      have := (Nat.le_div_iff_mul_le (by omega : 0 < h)).mpr hmul
      omega
    · simp only [highRankCap, hodd, ↓reduceIte]
      obtain ⟨m, hm⟩ : ∃ m, h = m + m := ⟨h / 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hXmiss : (n : ZMod e) ∉ m • A + m • A := by rwa [← add_nsmul, ← hm]
      have hK : m * A.card ≤ (m • A).card + (m - 1) := by
        have h1 := (hpref m (by omega) hm1).2
        simp only [R, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        change m * A.card ≤ (sumFinset fun _ : Fin m => A).card + (m - 1) at h1
        rwa [sumFinset_const] at h1
      have hparity := Shared.halfWordZMod e n (m • A) hXmiss
      generalize hf : (if e % 2 = 1 then 1 else 2) = f
      have hupper : 2 * (m • A).card + f ≤ e := by
        rw [← hf]
        split_ifs with he2
        · exact hparity.1 (Nat.odd_iff.mpr he2)
        · exact hparity.2 (Nat.even_iff.mpr (by omega)) hnE
      have hmul : (A.card - 1) * h ≤ e - 2 - f := by
        have := hsplit m
        rw [show (A.card - 1) * h = 2 * (m * (A.card - 1)) by rw [hm]; ring]
        omega
      have := (Nat.le_div_iff_mul_le (by omega : 0 < h)).mpr hmul
      omega
  have hcount : (rowResidues S x T).card ≤ A.card * (x / e) := by
    apply Nat.le_of_mul_le_mul_right _ he
    rw [Nat.mul_assoc, Nat.div_mul_cancel hex]
    exact hsize ⟨0, hh⟩
  exact ⟨e, he, hex, hndvd, h0, hAmiss, hplainA, hcap, hcount⟩

/-! ### The saturated window -/

/-- The saturated high-rate window at the order `e`: the top labels `A ∋ 0` have the least
rank above `p e/d`, their `h`-fold sumset misses the target, a listed support with valid
witnesses is `A`, the deficit `δ = |A| d - p e` is below `d/4`, any two fibers miss at most
`2 δ/d` of one fiber, and every fiber is more than half full. -/
structure HighSaturated (cases : List (ℕ × ℕ × List HighSupport)) (S : AddSubmonoid ℕ)
    (n y T h p d e : ℕ) : Prop where
  pos : 0 < e
  dvd : e ∣ y
  not_dvd : ¬ e ∣ n
  zero_mem : 0 ∈ topLabels S y T e
  card : (topLabels S y T e).card = highSize p d e
  listed : ∃ s ∈ highSupports cases e (n % e), witnessOK e (n % e) h s = true ∧
    ∀ [NeZero e], maskSet e s.mask = topLabels S y T e
  small : 4 * (highSize p d e * d - p * e) < d
  holes : ∀ α ∈ topLabels S y T e, ∀ α' ∈ topLabels S y T e,
    d * (windowHoles S y e T α + windowHoles S y e T α') ≤
      2 * (highSize p d e * d - p * e) * (y / e)
  half : ∀ α ∈ topLabels S y T e, y / e < 2 * (windowFiber S y e T α).card

/-- **Saturated high-rate window, finite form.** If `h` copies of the window fit the budget
and the window holds more than `p/d` of the period, then at the orders and target classes that
`highOrdersOK` checks, the window is saturated at an order below `highOrderBound h p d`. -/
theorem highRate_saturated {cases : List (ℕ × ℕ × List HighSupport)} {S : AddSubmonoid ℕ}
    {n y T h p d : ℕ} (hcases : highOrdersOK h p d cases = true) (hd : 0 < d) (hyS : y ∈ S)
    (hy : 0 < y) (hn : n ∉ S) (h420 : 420 ∣ n) (hbudget : h * T + 1 ≤ n + y)
    (hR : p * y < d * (rowResidues S y T).card) :
    ∃ e ≤ highOrderBound h p d, HighSaturated cases S n y T h p d e := by
  classical
  simp only [highOrdersOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcases
  obtain ⟨⟨h3, hdh⟩, horders⟩ := hcases
  have hnE : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans h420)
  obtain ⟨e, he, hey, hne, h0, hmiss, hplain, hcap, hcount⟩ :=
    highWordWindowCap hyS hy hn hnE (by omega) hbudget
  have : NeZero e := ⟨he.ne'⟩
  set A := topLabels S y T e with hAdef
  set k := y / e with hk
  have hek : e * k = y := Nat.mul_div_cancel' hey
  have hk0 : 0 < k := Nat.div_pos (Nat.le_of_dvd hy hey) he
  set R := (rowResidues S y T).card with hRdef
  -- A rate above `p/d` needs more than `p e/d` labels.
  have hpe : p * e < d * A.card := by
    have h1 : p * e * k < d * A.card * k := by
      calc p * e * k = p * y := by rw [← hek, Nat.mul_assoc]
        _ < d * R := hR
        _ ≤ d * (A.card * k) := Nat.mul_le_mul_left d hcount
        _ = d * A.card * k := (Nat.mul_assoc _ _ _).symm
    exact Nat.lt_of_mul_lt_mul_right h1
  have hK : highSize p d e ≤ A.card := by
    have := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [Nat.mul_comm A.card d])
    unfold highSize
    omega
  -- Kneser then bounds the order.
  have hbound : e ≤ highOrderBound h p d := by
    by_contra hlt
    rw [not_le] at hlt
    unfold highOrderBound at hlt
    have hlt' := (Nat.div_lt_iff_lt_mul (by omega : 0 < h * p - d)).mp hlt
    have h1 := Nat.mul_le_mul_left d hplain
    have h2 := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hpe)
    zify [show 2 ≤ h by omega, hdh.le] at hlt' h1 h2
    nlinarith
  -- The order and the target class pass the case check.
  have hnd : ¬ e ∣ 420 := fun h' => hne (h'.trans h420)
  have hb0 : n % e ≠ 0 := fun h' => hne (Nat.dvd_of_mod_eq_zero h')
  have hbg : n % e % Nat.gcd e 420 = 0 :=
    Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (Nat.gcd_dvd_left e 420)).mpr
      ((Nat.gcd_dvd_right e 420).trans h420))
  have he' := List.all_eq_true.mp horders e (List.mem_range.mpr (Nat.lt_succ_of_le hbound))
  simp only [highOrderOK, Bool.or_eq_true, beq_iff_eq, he.ne', false_or] at he'
  rcases he' with h420e | he'
  · exact absurd (Nat.dvd_of_mod_eq_zero h420e) hnd
  have hb := List.all_eq_true.mp he' (n % e) (List.mem_range.mpr (Nat.mod_lt _ he))
  simp only [highClassOK, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hb
  rcases hb with (hb | hb) | hb
  · exact absurd hb hb0
  · exact absurd hbg hb
  simp only [highCaseOK, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, beq_iff_eq] at hb
  rcases hb with hlt | ⟨⟨hrank, hsearch⟩, hwit⟩
  · omega
  have hAK : A.card = highSize p d e := by omega
  -- The search lists `A`.
  have hK1 : 1 ≤ highSize p d e := Nat.le_add_left _ _
  obtain ⟨mask, hmask, hmaskA⟩ := highSearch_root (b := n % e) (h := h)
    (k := highSize p d e - 1) (Nat.mod_lt _ he) h0 (by rw [Nat.sub_add_cancel hK1]; exact hAK)
    (by rwa [ZMod.natCast_mod])
  have hm := List.all_eq_true.mp hsearch mask hmask
  simp only [Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, beq_iff_eq] at hm
  obtain ⟨hsmall, s, hs, hsm⟩ := hm
  -- The holes of the fibers make up `|A| k - |R|`, less than `δ k / d`.
  have hsum := Shared.sum_card_windowFiber (T := T) hyS hy hey
  change ∑ α ∈ A, (windowFiber S y e T α).card = R at hsum
  have hfib (α : ZMod e) : (windowFiber S y e T α).card ≤ k :=
    Shared.card_windowFiber_le_div he hey T α
  have hholes : ∑ α ∈ A, windowHoles S y e T α + R = A.card * k := by
    rw [← hsum, ← Finset.sum_add_distrib]
    simp only [windowHoles]
    rw [Finset.sum_congr rfl fun α _ => Nat.sub_add_cancel (hfib α)]
    simp
  set H := ∑ α ∈ A, windowHoles S y e T α with hHdef
  have hone (α : ZMod e) (hα : α ∈ A) : windowHoles S y e T α ≤ H :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα
  set δ := highSize p d e * d - p * e with hδdef
  have hδ : p * e + δ = highSize p d e * d := by
    have : p * e < highSize p d e * d := by rw [← hAK, Nat.mul_comm _ d]; exact hpe
    omega
  have hdH : d * H < δ * k := by
    have h1 : d * H + d * R = highSize p d e * d * k := by
      rw [← Nat.mul_add, hholes, hAK]
      ring
    have h2 : p * e * k < d * R := by rw [Nat.mul_assoc, hek]; exact hR
    have h3 : (p * e + δ) * k = highSize p d e * d * k := by rw [hδ]
    nlinarith
  refine ⟨e, hbound, he, hey, hne, h0, hAK, ⟨s, hs, List.all_eq_true.mp hwit s hs,
    fun {_} => hsm ▸ hmaskA⟩, hsmall, fun α hα α' hα' => ?_, fun α hα => ?_⟩
  · have h1 := Nat.mul_le_mul_left d (hone α hα)
    have h2 := Nat.mul_le_mul_left d (hone α' hα')
    nlinarith
  · have hkd : 4 * δ * k < d * k := Nat.mul_lt_mul_of_pos_right hsmall hk0
    have h1 := Nat.mul_le_mul_left d (hone α hα)
    have h4 : d * (4 * windowHoles S y e T α) < d * k :=
      calc d * (4 * windowHoles S y e T α) = 4 * (d * windowHoles S y e T α) := by ring
        _ < 4 * (δ * k) := by omega
        _ = 4 * δ * k := by ring
        _ < d * k := hkd
    have h5 := Nat.lt_of_mul_lt_mul_left h4
    have h6 : windowHoles S y e T α + (windowFiber S y e T α).card = k := by
      simp only [windowHoles]
      exact Nat.sub_add_cancel (hfib α)
    omega

/-! ### Label bounds -/

/-- A label cost persists at any larger bound. -/
private theorem labelCost_mono {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {c : ZMod e}
    {κ κ' : ℝ} (h : LabelCost l S e c κ) (hκ : κ ≤ κ') : LabelCost l S e c κ' := by
  obtain ⟨m, hm, hbound⟩ := h
  exact ⟨m, hm, fun ε hε => (hbound ε hε).mono fun n hn =>
    hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))⟩

/-- Two label costs add. -/
private theorem labelCost_add {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {c c' : ZMod e}
    {κ κ' : ℝ} (h : LabelCost l S e c κ) (h' : LabelCost l S e c' κ') :
    LabelCost l S e (c + c') (κ + κ') := by
  have hsum := labelCost_sum (r := ![c, c']) (κ := ![κ, κ']) fun i => by
    fin_cases i
    · simpa using h
    · simpa using h'
  simpa [Fin.sum_univ_two] using hsum

/-- A label of the `k`-fold sumset of labels costing at most `κ` costs at most `k κ`. -/
private theorem labelCost_mem_nsmul {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    {A : Finset (ZMod e)} {κ : ℝ} (hA : ∀ α ∈ A, LabelCost l S e α κ) :
    ∀ k : ℕ, ∀ ν ∈ k • A, LabelCost l S e ν (k * κ)
  | 0, ν, hν => by
    rw [zero_nsmul, Finset.mem_zero] at hν
    rw [hν, Nat.cast_zero, zero_mul]
    exact labelCost_zero e
  | k + 1, ν, hν => by
    rw [succ_nsmul] at hν
    obtain ⟨ν', hν', α, hα, rfl⟩ := Finset.mem_add.mp hν
    rw [Nat.cast_succ, add_mul, one_mul]
    exact labelCost_add (labelCost_mem_nsmul hA k ν' hν') (hA α hα)

/-- The least-member bound of a label is at most any nonnegative `L` that each witness
`(m, j)` bounds through `1 - π₂ - (m - 2) π₁ ≤ j L`. -/
private theorem highLeast_le {p d e : ℕ} {tp : HighTuple} {L : ℝ} (hL : 0 ≤ L) :
    ∀ {ws : List (ℕ × ℕ)}, (∀ w ∈ ws, 1 ≤ w.2 ∧
      1 - (((highPair p d e tp).val : ℝ) + ((w.1 - 2 : ℕ) : ℝ) * (highSingle tp).val) ≤
        w.2 * L) → ((highLeast p d e tp ws).val : ℝ) ≤ L
  | [], _ => by simpa [highLeast, NQ.val_ofNat] using hL
  | w :: ws, h => by
    rw [show highLeast p d e tp (w :: ws) = NQ.max (highLeast p d e tp ws)
      (NQ.divNat (NQ.tsub (NQ.ofNat 1)
        (NQ.add (highPair p d e tp) (NQ.nsmul (w.1 - 2) (highSingle tp)))) w.2) from rfl]
    rw [NQ.val_max, Rat.cast_max]
    refine max_le (highLeast_le hL fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) ?_
    obtain ⟨hj, hw⟩ := h w List.mem_cons_self
    have hj' : (0 : ℝ) < w.2 := by exact_mod_cast hj
    rw [NQ.val_divNat, NQ.val_tsub, NQ.val_ofNat, NQ.val_add, NQ.val_nsmul]
    push_cast
    rw [div_le_iff₀ hj']
    exact max_le (by linarith) (by positivity)

/-- A list of nonnegative rationals added by `foldr` has the sum of their values. -/
private theorem val_foldr_add (f : ℕ → NQ) : ∀ l : List ℕ,
    (((l.foldr (fun r acc => NQ.add (f r) acc) (NQ.ofNat 0)).val : ℚ) : ℝ) =
      (l.map fun r => ((f r).val : ℝ)).sum
  | [] => by simp [NQ.val_ofNat]
  | r :: l => by
    rw [List.foldr_cons, NQ.val_add, Rat.cast_add, val_foldr_add f l, List.map_cons,
      List.sum_cons]

/-- A sum over `List.range` is the sum over `Finset.range`. -/
private theorem sum_list_range (g : ℕ → ℝ) : ∀ e : ℕ,
    ((List.range e).map g).sum = ∑ i ∈ Finset.range e, g i
  | 0 => by simp
  | e + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ,
      sum_list_range g e]
    simp

/-- A sum over the residues modulo `e` of a function of their values is the sum over
`range e`. -/
private theorem sum_zmod_val {e : ℕ} [NeZero e] (g : ℕ → ℝ) :
    ∑ r : ZMod e, g r.val = ∑ i ∈ Finset.range e, g i := by
  refine Finset.sum_nbij (fun r => r.val) (fun r _ => Finset.mem_range.mpr (ZMod.val_lt r))
    (fun r _ r' _ h => ZMod.val_injective e h) (fun i hi => ?_) (fun _ _ => rfl)
  refine ⟨(i : ZMod e), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hi))]

/-! ### The high-rate window -/

/-- **High-rate window.** Let `h` copies of the window of length `Y = w a` at `t` fit
the budget `h t ≤ 1 + Y`, and let a tuple passing `highTupleOK` have a top at least `t`, a
length at most `Y` and a benchmark below the profile at its cutoff. If the orders pass
`highOrdersOK`, the window holds at most `p/d` of its length. -/
theorem windowMass_le_highRate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    {h p d w : ℕ} {cases : List (ℕ × ℕ × List HighSupport)}
    (hcases : highOrdersOK h p d cases = true) (hd : 0 < d) {tp : HighTuple}
    (htp : highTupleOK p d cases tp = true) (hw : 0 < w) {t : ℝ} (ht : 0 ≤ t)
    (hbudget : (h : ℝ) * t ≤ 1 + w * a) (htop : t ≤ tp.top.val)
    (hscale : (tp.scale.val : ℝ) ≤ w * a) (hB : (tp.bench.val : ℝ) < P tp.cutoff.val) :
    windowMass P (w * a) t ≤ w * a * (p / d) := by
  classical
  have h3 : 3 ≤ h := by
    simp only [highOrdersOK, Bool.and_eq_true, Nat.ble_eq] at hcases
    exact hcases.1.1
  set Y : ℝ := w * a with hYdef
  have hY : 0 < Y := by positivity
  -- The period `w x` of scale `Y`.
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ, IsActualPeriod U S y Y := by
    have hx := leastPositive_actualPeriod hP ha
    refine ⟨fun n => w * leastPositive (S n), hx.mem.mono fun n hn => ?_, ?_, hY⟩
    · simpa only [smul_eq_mul] using (S n).nsmul_mem hn w
    · simpa only [Nat.cast_mul, mul_div_assoc] using
        (tendsto_const_nhds (x := (w : ℝ))).mul hx.tendsto
  have hy₀ : ∀ᶠ n in U, 0 < y n := by
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds hY)] with n hn
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [h0] at hn
  -- Trim the `h` cutoffs to integers with the exact budget.
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨Tf, -, hlim, htrim, hmono, hmass⟩ := Shared.inwardTrim U S P y Y (fun n => n) 1 h
    (fun _ => t) hP.toIsProfile hy hone (by linarith) (fun _ => ht) (by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using hbudget)
  let i₀ : Fin h := ⟨0, by omega⟩
  set T := Tf i₀ with hTdef
  have hTeq (i : Fin h) (n : ℕ) : Tf i n = T n :=
    le_antisymm (hmono i i₀ le_rfl n) (hmono i₀ i le_rfl n)
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) := hlim i₀
  have hbud : ∀ᶠ n in U, h * T n + 1 ≤ n + y n := by
    filter_upwards [htrim] with n hn
    simpa only [hTeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      using hn
  have hR : Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
      (𝓝 (windowMass P Y t)) := hmass i₀
  by_contra! hW
  -- Eventually the window holds more than `p/d` of the period, so it is saturated.
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hgap : 0 < d * windowMass P Y t - p * Y := by
    have h1 := mul_lt_mul_of_pos_left hW hd'
    have h2 : (d : ℝ) * (Y * (p / d)) = p * Y := by field_simp
    linarith
  have hlimgap : Tendsto (fun n => (d : ℝ) * (((rowResidues (S n) (y n) (T n)).card : ℝ) / n) -
      p * ((y n : ℝ) / n)) U (𝓝 (d * windowMass P Y t - p * Y)) :=
    (hR.const_mul _).sub (hy.tendsto.const_mul _)
  have hsat : ∀ᶠ n in U, ∃ e ≤ highOrderBound h p d,
      HighSaturated cases (S n) n (y n) (T n) h p d e := by
    filter_upwards [hlimgap.eventually (lt_mem_nhds hgap), hP.le_atTop (eventually_gt_atTop 0),
      hy.mem, hy₀, hP.omits, h420, hbud] with n hgn hn₀ hyS hy0 hmiss hdiv hbn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have h1 := mul_pos hgn hn'
    have e1 : ((d : ℝ) * (((rowResidues (S n) (y n) (T n)).card : ℝ) / n) -
        p * ((y n : ℝ) / n)) * n = d * (rowResidues (S n) (y n) (T n)).card - p * y n := by
      field_simp
    rw [e1] at h1
    have hRn : p * y n < d * (rowResidues (S n) (y n) (T n)).card := by
      exact_mod_cast (show ((p * y n : ℕ) : ℝ) <
        ((d * (rowResidues (S n) (y n) (T n)).card : ℕ) : ℝ) by push_cast; linarith)
    exact highRate_saturated hcases hd hyS hy0 hmiss hdiv hbn hRn
  -- Fix the order, the top labels and the target label.
  obtain ⟨e, -, hsatE⟩ := exists_eventually_of_bounded hsat
  obtain ⟨n₁, hn₁⟩ := hsatE.exists
  have he : 0 < e := hn₁.pos
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨A, hA⟩ := exists_eventually_eq U fun n => topLabels (S n) (y n) (T n) e
  obtain ⟨β, hβ⟩ := eventually_targetLabel U e
  obtain ⟨n₀, hsat₀, hA₀, hβ₀⟩ := (hsatE.and (hA.and hβ)).exists
  have hnb : n₀ % e = β.val := by rw [← hβ₀, ZMod.val_natCast]
  obtain ⟨s, hs, hwit, hsA⟩ := hsat₀.listed
  rw [hnb] at hs hwit
  have hsA' : maskSet e s.mask = A := hA₀ ▸ hsA
  have hsmall := hsat₀.small
  simp only [highSupports, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq] at hs
  obtain ⟨c, ⟨hc, hce, -⟩, hsc⟩ := hs
  have hwidth : ((highWidth p d e s tp).val : ℝ) ≤ e * tp.bench.val := by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp htp c hc) s hsc
    rw [hce] at h1
    have h2 := cast_le h1
    rw [NQ.val_nsmul] at h2
    push_cast at h2
    exact h2
  -- Pair tails from the holes, and single costs from the half-full fibers.
  set δ := highSize p d e * d - p * e with hδdef
  have htail : ∀ α ∈ A, ∀ α' ∈ A,
      LabelTail U S e (α + α') (t + t - (2 - ((2 * δ : ℕ) : ℝ) / d) * Y) := by
    intro α hα α' hα'
    refine labelTail_of_filled_windowHoles (p := 2 * δ) (q := d) hP.le_atTop
      (hy₀.and hy.mem) he (by omega) hy.tendsto hT hT ?_
    filter_upwards [hsatE, hA] with n hn hAn
    exact ⟨hn.dvd, hn.holes α (hAn ▸ hα) α' (hAn ▸ hα')⟩
  have hcost : ∀ α ∈ A, LabelCost U S e α (t - Y / 2) := by
    intro α hα
    refine labelCost_of_halfFullWindow hP.le_atTop he hy.tendsto hT ?_
    filter_upwards [hsatE, hA] with n hn hAn
    exact ⟨hn.dvd, hn.half α (hAn ▸ hα)⟩
  set π₂ : ℝ := max (t + t - (2 - ((2 * δ : ℕ) : ℝ) / d) * Y) 0 with hπ₂def
  set π₁ : ℝ := max (t - Y / 2) 0 with hπ₁def
  have hcoef : ((⟨2 * d - 2 * δ, d - 1⟩ : NQ).val : ℝ) = 2 - ((2 * δ : ℕ) : ℝ) / d := by
    simp only [NQ.val, NQ.den, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
    push_cast [show 2 * δ ≤ 2 * d by omega]
    field_simp
  have hcoef0 : (0 : ℝ) ≤ 2 - ((2 * δ : ℕ) : ℝ) / d := by
    rw [← hcoef]
    exact_mod_cast NQ.val_nonneg _
  have hπ₂ : π₂ ≤ (highPair p d e tp).val := by
    have key := mul_le_mul_of_nonneg_left hscale hcoef0
    rw [highPair, NQ.val_tsub, Rat.cast_max, NQ.val_nsmul, NQ.val_mul, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_mul, hcoef]
    push_cast at key ⊢
    refine max_le_max ?_ le_rfl
    push_cast
    linarith
  have hπ₁ : π₁ ≤ (highSingle tp).val := by
    have h1 : ((highSingle tp).val : ℝ) = max ((tp.top.val : ℝ) - tp.scale.val / 2) 0 := by
      rw [highSingle, NQ.val_tsub, NQ.val_divNat]
      push_cast
      rfl
    rw [h1, hπ₁def]
    exact max_le_max (by linarith) le_rfl
  -- The label profile at the run's cutoff.
  set C : ℝ := (tp.cutoff.val : ℝ) with hCdef
  have hC : 0 ≤ C := by rw [hCdef]; exact_mod_cast NQ.val_nonneg _
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hC e
  have hlam : ∀ r : ZMod e, 0 < μ r →
      ((highLeast p d e tp (s.wit.getD r.val [])).val : ℝ) ≤ lam r := by
    intro r hr
    have hpack := labelPacking he hP hC hL hr
    refine highLeast_le (ha.le.trans hpack.2) fun w hw => ?_
    have hwr := List.all_eq_true.mp (List.all_eq_true.mp hwit r.val
      (List.mem_range.mpr (ZMod.val_lt r))) w hw
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hwr
    obtain ⟨⟨⟨h2m, -⟩, hj⟩, hbit⟩ := hwr
    refine ⟨hj, ?_⟩
    -- The label `b - j r` lies in the `m`-fold sumset of `A`.
    have hmem : β - w.2 • r ∈ w.1 • A := by
      have h1 := (testBit_iff_mem (Nat.mod_lt _ he)).mp hbit
      rw [maskSet_maskNsmul, hsA'] at h1
      convert h1 using 1
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (ZMod.val_lt r).le,
        ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, nsmul_eq_mul]
      ring
    obtain ⟨m', hm'⟩ : ∃ m', w.1 = m' + 2 := ⟨w.1 - 2, by omega⟩
    rw [hm', add_nsmul, two_nsmul] at hmem
    obtain ⟨ν', hν', ρ, hρ, hsum⟩ := Finset.mem_add.mp hmem
    obtain ⟨α, hα, α', hα', rfl⟩ := Finset.mem_add.mp hρ
    have hc' := labelCost_mem_nsmul (fun γ hγ => labelCost_mono (hcost γ hγ)
      (le_max_left _ _ : t - Y / 2 ≤ π₁)) m' ν' hν'
    have ht2 := labelTail_mono (htail α hα α' hα') (le_max_left _ _ : _ ≤ π₂)
    have htt := labelTail_add_labelCost (le_max_right _ _ : 0 ≤ π₂) ht2 hc'
    rw [show α + α' + ν' = β - w.2 • r by rw [← hsum]; abel] at htt
    have hlr := labelLeastRow hP hL hβ hr
      (add_nonneg (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))) htt
    rw [hm', Nat.add_sub_cancel]
    have hm0 : (0 : ℝ) ≤ m' := Nat.cast_nonneg _
    nlinarith
  -- The label masses: `e P(C) ≤ ∑ (C - L_r)₊ = highWidth ≤ e B`.
  have hmassC : (e : ℝ) * P C ≤ e * tp.bench.val := by
    rw [← sum_labelMass hP.toIsProfile hL]
    calc ∑ r : ZMod e, μ r
        ≤ ∑ r : ZMod e, ((NQ.tsub tp.cutoff
            (highLeast p d e tp (s.wit.getD r.val []))).val : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
          by_cases hr : 0 < μ r
          · exact le_max_of_le_left (by linarith [(labelPacking he hP hC hL hr).1, hlam r hr])
          · exact le_max_of_le_right (le_of_not_gt hr)
      _ = ((highWidth p d e s tp).val : ℝ) := by
          rw [sum_zmod_val (fun i => ((NQ.tsub tp.cutoff
            (highLeast p d e tp (s.wit.getD i []))).val : ℝ)), highWidth, val_foldr_add,
            sum_list_range]
      _ ≤ e * tp.bench.val := hwidth
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have := le_of_mul_le_mul_left hmassC he'
  linarith

end Erdos361.Row19
