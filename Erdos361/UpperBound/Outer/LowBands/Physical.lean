module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical rows of a bounded quotient

Fix a modulus `d` and a cutoff `t`. Along an ultrafilter the labels modulo `d` of the members
of `S` through `t n` form a fixed set `A ∋ 0`, and each label has a limiting mass `μ r` in units
of `n / d` (`LabelProfile`). Each occupied label has a cost: the limiting least scale of a
positive-mass label, and `t` for a label of zero mass. Mass and cost of a label fit below `t`.

The row bounds follow from costs and tails. A word of occupied labels whose sum is not occupied
costs at least `t` (closure). A tail of label `c` at height `C` makes every word with sum
`b - c` cost at least `1 - C`, where `b` is the target label. Tails come from a dense zero
label, by doubling the zero progression, and from a half-full fiber of the prefix modulo the
least positive member, by doubling the fiber, and from a label with more than half the cutoff as
mass, by Lev's limiting block. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared

/-- The least positive member of a submonoid belongs to it when it is positive. -/
theorem leastPositive_mem {S : AddSubmonoid ℕ} (h : 0 < leastPositive S) : leastPositive S ∈ S := by
  have hne : {x | 0 < x ∧ x ∈ S}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [leastPositive, hempty] at h
  exact (Nat.sInf_mem hne).2

/-- A label is in the row of residues through `Y` exactly when a member through `Y` has it. -/
theorem mem_rowResidues_iff {S : AddSubmonoid ℕ} {x Y : ℕ} {r : ZMod x} :
    r ∈ rowResidues S x Y ↔ ∃ y, y ≤ Y ∧ y ∈ S ∧ (y : ZMod x) = r := by
  classical
  simp only [rowResidues, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, and_assoc]

/-- The cost of a label: its limiting least scale if it has positive mass, and `t` otherwise. -/
noncomputable def labelCostScale {d : ℕ} (t : ℝ) (μ lam : ZMod d → ℝ) (r : ZMod d) : ℝ :=
  if 0 < μ r then lam r else t

section Rows

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ} {d : ℕ}
  {μ lam : ZMod d → ℝ} {A : Finset (ZMod d)}

/-- A label outside the eventual set of occupied labels has mass zero. -/
theorem labelMass_eq_zero_of_notMem (hL : LabelProfile U S t d μ lam)
    (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊t * n⌋₊ = A) {r : ZMod d} (hr : r ∉ A) : μ r = 0 := by
  refine tendsto_nhds_unique (hL.mass r) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hA] with n hn
  have hempty : labelMembers (S n) ⌊t * n⌋₊ d r = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun z hz => hr ?_
    obtain ⟨-, hzE, hzS, hzr⟩ := mem_labelMembers.mp hz
    rw [← hn]
    exact mem_rowResidues_iff.mpr ⟨z, hzE, hzS, hzr⟩
  simp [hempty]

/-- **Costs of occupied labels.** Every occupied label has its cost as an element cost, and its
mass and cost fit below the cutoff. -/
theorem occupied_labelCost (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hL : LabelProfile U S t d μ lam) (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊t * n⌋₊ = A)
    {r : ZMod d} (hr : r ∈ A) :
    LabelCost U S d r (labelCostScale t μ lam r) ∧ μ r + labelCostScale t μ lam r ≤ t ∧
      0 ≤ labelCostScale t μ lam r := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  by_cases hμ : 0 < μ r
  · simp only [labelCostScale, ite_eq_left hμ]
    obtain ⟨hpack, hleast⟩ := labelPacking hd hP ht hL hμ
    exact ⟨labelCost_of_leastScale hP.le_atTop hL hμ, by linarith, ha.trans hleast⟩
  simp only [labelCostScale, ite_eq_right hμ]
  have hμ0 : μ r = 0 := le_antisymm (not_lt.mp hμ) (labelMass_nonneg hL r)
  refine ⟨?_, by linarith, ht⟩
  have hex (n : ℕ) : ∃ m : ℕ, r ∈ rowResidues (S n) d ⌊t * n⌋₊ →
      m ≤ ⌊t * n⌋₊ ∧ m ∈ S n ∧ (m : ZMod d) = r := by
    by_cases h : r ∈ rowResidues (S n) d ⌊t * n⌋₊
    · obtain ⟨m, hm⟩ := mem_rowResidues_iff.mp h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hex
  have hocc : ∀ᶠ n in U, m n ≤ ⌊t * n⌋₊ ∧ m n ∈ S n ∧ (m n : ZMod d) = r := by
    filter_upwards [hA] with n hn
    exact hm n (hn ▸ hr)
  refine ⟨m, hocc.mono fun n hn => hn.2, fun ε hε => ?_⟩
  filter_upwards [hocc] with n hn
  calc (m n : ℝ) ≤ ⌊t * n⌋₊ := by exact_mod_cast hn.1
    _ ≤ t * n := Nat.floor_le (by positivity)
    _ ≤ (t + ε) * n := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

/-- **Closure row.** A word of occupied labels whose sum is unoccupied costs at least the
cutoff: a cheaper sum would be a member through `t n` with an unoccupied label. -/
theorem closure_cost_le (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hL : LabelProfile U S t d μ lam) (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊t * n⌋₊ = A)
    {h : ℕ} (r : Fin h → ZMod d) (hr : ∀ i, r i ∈ A) (hsum : ∑ i, r i ∉ A) :
    t ≤ ∑ i, labelCostScale t μ lam (r i) := by
  obtain ⟨m, hm, hbound⟩ := labelCost_sum fun i => (occupied_labelCost hP hd ht hL hA (hr i)).1
  by_contra hlt
  push Not at hlt
  have hε : 0 < (t - ∑ i, labelCostScale t μ lam (r i)) / 2 := by linarith
  have hfalse : ∀ᶠ n in (U : Filter ℕ), False := by
    filter_upwards [hm, hbound _ hε, hA] with n hmn hmb hn
    have hmt : (m n : ℝ) ≤ t * n :=
      hmb.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    have hmem := natCast_mem_rowResidues (x := d) hmn.1 (Nat.le_floor hmt)
    rw [hn, hmn.2] at hmem
    exact hsum hmem
  obtain ⟨_, hf⟩ := hfalse.exists
  exact hf

/-- **Target row.** A tail of label `c` at height `C ≥ 0` makes every word of occupied labels
with sum `b - c` cost at least `1 - C`. -/
theorem one_le_tail_add_cost (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hL : LabelProfile U S t d μ lam) (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊t * n⌋₊ = A)
    {b c : ZMod d} (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b) {C : ℝ} (hC : 0 ≤ C)
    (htail : LabelTail U S d c C) {h : ℕ} (r : Fin h → ZMod d) (hr : ∀ i, r i ∈ A)
    (hsum : c + ∑ i, r i = b) : 1 ≤ C + ∑ i, labelCostScale t μ lam (r i) := by
  have hcost := labelCost_sum fun i => (occupied_labelCost hP hd ht hL hA (hr i)).1
  have htarget := labelTail_add_labelCost hC htail hcost
  rw [hsum] at htarget
  exact one_le_of_labelTail_target hP hb htarget

/-- **Dense zero label.** A zero label with more than half the cutoff as mass has a tail at
twice its deficit, with any positive slack. -/
theorem zero_labelTail (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t) (hat : a ≤ t)
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) (hL : LabelProfile U S t d μ lam)
    (hdense : t < 2 * μ 0) {δ : ℝ} (hδ : 0 < δ) : LabelTail U S d 0 (2 * (t - μ 0) + δ) := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  by_contra hno
  have h := denseZeroClass_labelMass_le hP hd ht hat hdvd hL hno
  rcases le_total (t - (2 * (t - μ 0) + δ) / 2) (t / 2 - a / 4) with h' | h'
  · rw [max_eq_right h'] at h
    linarith
  · rw [max_eq_left h'] at h
    linarith

/-- **Half-full fiber.** If the members through `t n` with label `r` modulo `d` occupy more than
half of the residues of that label modulo the least positive member, the doubled label has a
tail at `2 t`. -/
theorem halfFull_labelTail {r : ZMod d} (hd : 0 < d) (ht : 0 ≤ t)
    (hfib : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊t * n⌋₊ r).card) :
    LabelTail U S d (r + r) (2 * t) := by
  intro ε hε
  filter_upwards [hfib] with n hn
  intro z hz hbound
  obtain ⟨hx, hdx, hcard⟩ := hn
  have hT : ((⌊t * n⌋₊ + ⌊t * n⌋₊ : ℕ) : ℝ) ≤ z := by
    push_cast
    have := Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg n))
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]
  have hT' : ⌊t * n⌋₊ + ⌊t * n⌋₊ ≤ z := by exact_mod_cast hT
  exact mem_of_halfFull_windowFiber (leastPositive_mem hx) hx hd hdx hcard hz (by omega)

/-- **Dense label.** A label `i` with more than half the cutoff as mass has, for `h ≥ 2`, a tail
of label `h • i` at `h - 2` times its cost plus twice its deficit, with any positive slack. The
members have difference step `d` and Lev parameter one. Their twofold interval has limiting
width greater than twice the least scale of the label, which is at least the least positive
scale. The interval for larger arities is at least as long. -/
theorem dense_labelTail_of_two_le (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) (hL : LabelProfile U S t d μ lam) {i : ZMod d}
    (hdense : t < 2 * μ i) {h : ℕ} (hh : 2 ≤ h) {δ : ℝ} (hδ : 0 < δ) :
    LabelTail U S d (h • i) (((h : ℝ) - 2) * labelCostScale t μ lam i + 2 * (t - μ i) + δ) := by
  classical
  have hμ : 0 < μ i := by linarith
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  have hlama := (labelPacking hd hP ht hL hμ).2
  simp only [labelCostScale, ite_eq_left hμ]
  obtain ⟨lo, hlo, hlam⟩ := hL.least i hμ
  let X (n : ℕ) := labelMembers (S n) ⌊t * n⌋₊ d i
  let hi (n : ℕ) := (X n).sup id
  have hn0 : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hdata : ∀ᶠ n in U, lo n ∈ X n ∧ hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n) := by
    filter_upwards [hlo] with n hn
    obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup (X n) ⟨lo n, hn.1⟩ id
    refine ⟨hn.1, ?_, fun z hz => Finset.mem_Icc.mpr ⟨hn.2 z hz, Finset.le_sup (f := id) hz⟩⟩
    change (X n).sup id ∈ X n
    rw [hyeq]
    exact hy
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (μ i / d)) := by
    refine ((hL.mass i).div_const (d : ℝ)).congr fun n => ?_
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hdR.ne']
  obtain ⟨w, hw0, -, hw⟩ := boundedTendsto U (fun n => ((hi n - lo n : ℕ) : ℝ) / n) 0 t (by
    filter_upwards [hdata, hn0] with n hn hn0'
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0'
    have hhi := (mem_labelMembers.mp hn.2.1).2.1
    refine ⟨by positivity, (div_le_iff₀ hn').mpr ?_⟩
    calc ((hi n - lo n : ℕ) : ℝ) ≤ ⌊t * n⌋₊ := by exact_mod_cast (Nat.sub_le _ _).trans hhi
      _ ≤ t * n := Nat.floor_le (by positivity))
  -- The members of the label lie in `[lam n, t n]`.
  have hwlam : w + lam i ≤ t := by
    refine le_of_tendsto_of_tendsto (hw.add hlam) tendsto_const_nhds ?_
    filter_upwards [hdata, hn0] with n hn hn0'
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0'
    have hhi := (mem_labelMembers.mp hn.2.1).2.1
    have hlohi := (Finset.mem_Icc.mp (hn.2.2 hn.2.1)).1
    rw [← add_div, div_le_iff₀ hn']
    calc ((hi n - lo n : ℕ) : ℝ) + lo n = hi n := by rw [Nat.cast_sub hlohi]; ring
      _ ≤ ⌊t * n⌋₊ := by exact_mod_cast hhi
      _ ≤ t * n := Nat.floor_le (by positivity)
  obtain ⟨e, j, ρ, he, hj, -, -, hparams, hpack, -, hint, hends⟩ :=
    levLimitingBlock U X lo hi (μ i / d) (lam i) w hP.le_atTop hdata hcard (div_pos hμ hdR) hlam hw
  -- The difference step is a multiple of `d`, and the mass leaves room for only one step.
  have hde : d ∣ e := by
    obtain ⟨n, hn, hp⟩ := (hdata.and hparams).exists
    rw [← hp.1]
    refine Finset.dvd_gcd fun z hz => ?_
    have hle := (Finset.mem_Icc.mp (hn.2.2 hz)).1
    exact (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp
      ((mem_labelMembers.mp hn.1).2.2.2.trans (mem_labelMembers.mp hz).2.2.2.symm))
  obtain ⟨m, hm⟩ := hde
  have hmj : m * j < 2 := by
    have hprod : (e : ℝ) * j * (μ i / d) = ((m * j : ℕ) : ℝ) * μ i := by
      rw [hm]
      push_cast
      field_simp
    have hlt : ((m * j : ℕ) : ℝ) * μ i < 2 * μ i := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right hlt hμ.le
  have hm1 : m = 1 := by
    have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hmle : m ≤ m * j := Nat.le_mul_of_pos_right m hj
    omega
  have hj1 : j = 1 := by
    rw [hm1, one_mul] at hmj
    omega
  have hed : e = d := by rw [hm, hm1, mul_one]
  subst hed hj1
  have hρ : ρ = i := by
    obtain ⟨n, hp, hn⟩ := (hparams.and hlo).exists
    exact hp.2.2.symm.trans (mem_labelMembers.mp hn.1).2.2.2
  subst hρ
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hleft : Tendsto (fun n => ((h * lo n + e * levEndpoint ((hi n - lo n) / e) (X n).card : ℕ) :
      ℝ) / n) U (𝓝 (h * lam ρ + 2 * w - 2 * μ ρ)) := by
    convert (hends h).1 using 2
    push_cast
    field_simp
    ring
  have hright : Tendsto (fun n => ((h * hi n : ℕ) : ℝ) / n -
      ((e * levEndpoint ((hi n - lo n) / e) (X n).card : ℕ) : ℝ) / n) U
      (𝓝 (h * lam ρ + (h - 2) * w + 2 * μ ρ)) := by
    convert (hends h).2 using 2
    push_cast
    field_simp
    ring
  intro ε hε
  have hgap := (hright.sub hleft).sub hP.scale
  have hgap0 : 0 < h * lam ρ + (h - 2) * w + 2 * μ ρ - (h * lam ρ + 2 * w - 2 * μ ρ) - a := by
    have hdouble : a < 4 * μ ρ - 2 * w := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh') hw0]
  filter_upwards [hdata, hdvd, hint h (by omega), hn0,
    hleft.eventually (gt_mem_nhds (show h * lam ρ + 2 * w - 2 * μ ρ <
      ((h : ℝ) - 2) * lam ρ + 2 * (t - μ ρ) + δ + ε by linarith)),
    hgap.eventually (lt_mem_nhds hgap0)] with n hn hdx hfill hn0' hl hg
  intro z hz hbound
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0'
  have hXS : ∀ y ∈ X n, y ∈ S n := fun y hy => (mem_labelMembers.mp hy).2.2.1
  have hlomem := mem_labelMembers.mp hn.1
  have hx : 0 < leastPositive (S n) := (Nat.sInf_mem (s := {x | 0 < x ∧ x ∈ S n}) ⟨lo n, hlomem.1, hlomem.2.2.1⟩).1
  set x := leastPositive (S n)
  set γ := e * levEndpoint ((hi n - lo n) / e) (X n).card
  -- The left end of the filled interval lies below `z`, and the interval is longer than `x`.
  have hlz : h * lo n + γ ≤ z := by
    have := (div_lt_iff₀ hn').mp hl
    exact_mod_cast (this.trans_le hbound).le
  have hlong : h * lo n + γ + x + γ ≤ h * hi n := by
    rw [← sub_div, ← sub_div, ← sub_div, lt_div_iff₀ hn', zero_mul] at hg
    have hreal : ((h * lo n + γ : ℕ) : ℝ) + x + (γ : ℝ) < (h * hi n : ℕ) := by linarith
    exact_mod_cast hreal.le
  -- Reduce `z` modulo `x` into the interval.
  obtain ⟨q, hq⟩ : ∃ q, q = (z - (h * lo n + γ)) / x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = h * lo n + γ + (z - (h * lo n + γ)) % x := ⟨_, rfl⟩
  have hzy : z = y + x * q := by
    have := Nat.mod_add_div (z - (h * lo n + γ)) x
    rw [← hq] at this
    omega
  have hylt : y < h * lo n + γ + x := by
    have := Nat.mod_lt (z - (h * lo n + γ)) hx
    omega
  have hxd : (x : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff x e).mpr hdx
  have hyclass : (y : ZMod e) = h * ρ := by
    rw [hzy] at hz
    push_cast at hz
    rw [hxd, zero_mul, add_zero, nsmul_eq_mul] at hz
    exact hz
  have hyS := mem_of_mem_nsmul hXS (hfill y hyclass (by omega) (by omega))
  rw [hzy]
  exact (S n).add_mem hyS (by
    rw [mul_comm, ← smul_eq_mul]
    exact (S n).nsmul_mem (leastPositive_mem hx) q)

/-- The dense-label tail for at least three copies. -/
theorem dense_labelTail (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) (hL : LabelProfile U S t d μ lam) {i : ZMod d}
    (hdense : t < 2 * μ i) {h : ℕ} (hh : 3 ≤ h) {δ : ℝ} (hδ : 0 < δ) :
    LabelTail U S d (h • i) (((h : ℝ) - 2) * labelCostScale t μ lam i + 2 * (t - μ i) + δ) :=
  dense_labelTail_of_two_le hP hd ht hdvd hL hdense (h := h) (by omega) hδ

end Rows

end Erdos361
