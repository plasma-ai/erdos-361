module

public import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A label dense in its own span

`dense_labelTail` asks for a label with more than half the cutoff as mass. Lev's limiting block
needs less: more than half of the label's own span, from its least scale to the cutoff, and a
filled interval longer than the least positive member. At arities two and three the span bound
controls the interval width (`spanDense_labelTail_of_width`). For `h ≥ 4` copies the filled
interval has length at least `h` times the mass, so `a < h μ` suffices (`spanDense_labelTail`). -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ} {d : ℕ}
  {μ lam : ZMod d → ℝ}

/-- **Label dense in its span.** A label with mass greater than half an upper bound `W` for
its span has a filled interval from Lev's parameter-one case. At arity `h ≥ 2`, its limiting
width is `(h - 4) w + 4 μ_i` for an actual span `w ∈ [μ_i, W]`. If this is greater than the
least positive scale, the interval pads to a tail. -/
theorem spanDense_labelTail_of_width (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) (hL : LabelProfile U S t d μ lam) {i : ZMod d}
    (hμ : 0 < μ i) {W : ℝ} (hspan : t - lam i ≤ W) (hdense : W < 2 * μ i)
    {h : ℕ} (hh : 2 ≤ h) (hwide : ∀ w : ℝ, μ i ≤ w → w ≤ W → a < ((h : ℝ) - 4) * w + 4 * μ i)
    {δ : ℝ} (hδ : 0 < δ) :
    LabelTail U S d (h • i) (((h : ℝ) - 2) * labelCostScale t μ lam i + 2 * (t - μ i) + δ) := by
  classical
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
  -- The mass is at most the span, so a wide label gives a filled interval longer than `a`.
  have hwμ : μ ρ ≤ w := by
    have he0 : (e : ℝ) ≠ 0 := hdR.ne'
    have hpe : (e : ℝ) * (1 : ℕ) * (μ ρ / e) = μ ρ := by
      rw [Nat.cast_one, mul_one]
      field_simp
    linarith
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
    nlinarith [hwide w hwμ (by linarith)]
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

/-- For at least four copies, the interval is at least the arity times the label mass. -/
theorem spanDense_labelTail (hP : StandingProfile U S P a) (hd : 0 < d) (ht : 0 ≤ t)
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) (hL : LabelProfile U S t d μ lam) {i : ZMod d}
    (hμ : 0 < μ i) (hspan : t - lam i < 2 * μ i) {h : ℕ} (hh : 4 ≤ h) (hwide : a < h * μ i)
    {δ : ℝ} (hδ : 0 < δ) :
    LabelTail U S d (h • i) (((h : ℝ) - 2) * labelCostScale t μ lam i + 2 * (t - μ i) + δ) := by
  have hh' : (4 : ℝ) ≤ h := by exact_mod_cast hh
  refine spanDense_labelTail_of_width hP hd ht hdvd hL hμ le_rfl hspan (h := h) (by omega) ?_ hδ
  intro w hw _
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ h - 4 by linarith) (sub_nonneg.mpr hw)]

end Erdos361
