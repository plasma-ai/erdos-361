module

public import Erdos361.Certificates.Row6O1.Sound
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Hits
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Lev threshold of the O1 donor

The right endpoint of a Lev block increases with its arity. The largest compatible arity up
to `13` whose right endpoint is at most `1`, or `0` when there is none, gives the threshold
used by the checked branch constraints. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

open Certificates Certificates.Row6O1

/-- A checked empty branch cannot satisfy its constraints. -/
theorem o1_lev_empty_false {c : Case} {a p w : ℝ} {d k g t : ℕ} (hkind : c.kind = .empty d k g t)
    (hc : c.ok = true) (hcons : ∀ r ∈ c.kind.cons c.lo c.hi c.p0, 0 ≤ r.real a p w) : False := by
  rw [hkind] at hcons
  have hcomb := comb_nonneg c.lam _ hcons
  generalize h : comb c.lam ((Kind.empty d k g t).cons c.lo c.hi c.p0) = r at hcomb
  simp only [Case.ok, hkind, h, Bool.and_eq_true] at hc
  obtain ⟨-, ⟨⟨⟨ha, hp⟩, hw⟩, h₀⟩⟩ := hc
  simp only [Aff3.real] at hcomb
  rw [eqv_val ha, eqv_val hp, eqv_val hw] at hcomb
  rw [SQ.lt_iff] at h₀
  have h₀' : (r.c₀.val : ℝ) < 0 := by exact_mod_cast (by simpa [SQ.val_ofNat] using h₀)
  simp [SQ.val_ofNat] at hcomb
  exact h₀'.not_ge (by exact_mod_cast hcomb)

/-- The omission alternatives for compatible donor arities give one checked Lev threshold. -/
theorem o1_lev_threshold {a p w : ℝ} {d k g : ℕ} (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : d * k ≤ 7) (hg : 1 ≤ g) (hgd : g ∣ d)
    (hno : ∀ h : ℕ, 2 * k ≤ h → h ≤ 13 → d / g ∣ h →
      (h : ℝ) * a + ((h : ℝ) - 2 * k) * w + k * (k + 1) * d * p ≤ 1 ∨
      1 ≤ (h : ℝ) * a + 2 * k * w - k * (k + 1) * d * p) :
    ∃ t : ℕ, (d, k, g, t) ∈ levTypes ∧ ∀ r ∈ levCons d k g t, 0 ≤ r.real a p w := by
  classical
  let R (h : ℕ) : ℝ := h * a + ((h : ℝ) - 2 * k) * w + k * (k + 1) * d * p
  let H := (Finset.range 14).filter fun h => 2 * k ≤ h ∧ d / g ∣ h ∧ R h ≤ 1
  let t := H.sup id
  have ht (hne : H.Nonempty) : 2 * k ≤ t ∧ t ≤ 13 ∧ d / g ∣ t ∧ R t ≤ 1 := by
    have htH : t ∈ H := by
      simpa [t] using Finset.sup_mem_of_nonempty (f := id) hne
    obtain ⟨ht₁, ht₂, ht₃, ht₄⟩ := Finset.mem_filter.mp htH
    exact ⟨ht₂, by have := Finset.mem_range.mp ht₁; omega, ht₃, ht₄⟩
  refine ⟨t, mem_levTypes hd hk hdk hg hgd ?_, ?_⟩
  · rcases H.eq_empty_or_nonempty with h | h
    · left
      simp [t, h]
    · exact Or.inr ⟨(ht h).1, (ht h).2.1, (ht h).2.2.1⟩
  · intro r hr
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hr
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq,
      ← Nat.dvd_iff_mod_eq_zero] at hh
    obtain ⟨h₁, h₂, h₃⟩ := hh
    have h₄ : h ≤ 13 := by omega
    by_cases hht : h ≤ t
    · have hne : H.Nonempty := by
        rcases H.eq_empty_or_nonempty with hH | hH
        · have ht0 : t = 0 := by simp [t, hH]
          omega
        · exact hH
      have hRt := (ht hne).2.2.2
      have hR : R h ≤ R t := by
        have hht' : (h : ℝ) ≤ t := by exact_mod_cast hht
        dsimp [R]
        linarith [mul_le_mul_of_nonneg_right hht' ha,
          mul_le_mul_of_nonneg_right (sub_le_sub_right hht' (2 * (k : ℝ))) hw]
      have hR1 := hR.trans hRt
      simp only [hht, ite_true, Aff3.real, con, one_val, SQ.val_ofNat, SQ.val_negate, SQ.val_sub]
      push_cast
      dsimp [R] at hR1
      linarith
    · have hL := (hno h h₂ h₄ h₃).resolve_left (fun hR => hht (Finset.le_sup (f := id)
        (s := H) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₁, h₂, h₃, hR⟩)))
      simp only [hht, ite_false, Aff3.real, con, neg1_val, SQ.val_ofNat, SQ.val_negate]
      push_cast
      linarith

/-- Every small positive difference step divides the target class. -/
private theorem smallStep_dvd {d : ℕ} (hd : 1 ≤ d) (hd₇ : d ≤ 7) : d ∣ 4620 := by
  interval_cases d <;> norm_num

/-- The compatible powers of a positive donor with small Lev product give a checked O1 type. -/
theorem o1_lev_type_of_intervals {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a p w : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 0 ≤ a) (hw : 0 ≤ w) {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hdk : d * k ≤ 7)
    {r : ZMod d} (hblock : ∀ h : ℕ, 2 * k ≤ h → ∃ A Z : ℕ → ℝ,
      Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * k * w - k * (k + 1) * d * p)) ∧
      Tendsto (fun n => Z n / n) U (𝓝 (h * a + (h - 2 * (k : ℝ)) * w + k * (k + 1) * d * p)) ∧
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * r → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
    ∃ g t : ℕ, (d, k, g, t) ∈ levTypes ∧ ∀ r ∈ levCons d k g t, 0 ≤ r.real a p w := by
  have hd₀ : 0 < d := by omega
  have : NeZero d := ⟨hd₀.ne'⟩
  let g := Nat.gcd d r.val
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hd₀
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have hgr : g ∣ r.val := Nat.gcd_dvd_right _ _
  have hd₇ : d ≤ 7 := by nlinarith
  have hdD := smallStep_dvd hd hd₇
  refine ⟨g, o1_lev_threshold ha hw hd hk hdk hg hgd (fun h hh _ hdh => ?_)⟩
  by_contra! hno
  have hmul : d ∣ h * r.val := by
    obtain ⟨q, hq⟩ := hdh
    obtain ⟨u, hu⟩ := hgr
    refine ⟨q * u, ?_⟩
    rw [hq, hu]
    calc d / g * q * (g * u) = g * (d / g) * (q * u) := by ring
      _ = d * (q * u) := by rw [Nat.mul_div_cancel' hgd]
  have hzero : (h : ZMod d) * r = 0 := by
    calc (h : ZMod d) * r = ((h * r.val : ℕ) : ZMod d) := by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hmul
  obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h hh
  have hhit := Shared.strictStraddle U S d A Z _ _ hP.le_atTop hA hZ hno.2 hno.1 (by
    filter_upwards [hclass, hfill] with n hn hf
    intro z hzA hzZ hz
    have hnzero := (ZMod.natCast_eq_zero_iff n d).mpr (hdD.trans hn)
    exact hf z (hz.trans (hnzero.trans hzero.symm)) hzA hzZ)
  obtain ⟨n, hn, hn'⟩ := (hP.omits.and hhit).exists
  exact hn hn'

end Erdos361.Row6
