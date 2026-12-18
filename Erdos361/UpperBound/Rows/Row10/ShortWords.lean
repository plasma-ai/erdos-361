module

public import Erdos361.UpperBound.Rows.Row10.ShortConductor
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Word and zero-label vacancy bounds from a short-prefix conductor -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row10

/-- Multiplication by the residue modulus as an additive homomorphism. -/
private def mulHom (d : ℕ) : ℕ →+ ℕ where
  toFun := (d * ·)
  map_zero' := Nat.mul_zero d
  map_add' := Nat.mul_add d

/-- Division by the modulus identifies the zero label with the normalized prefix. -/
private theorem zero_label_card {S : AddSubmonoid ℕ} {E d : ℕ} (hd : 0 < d) :
    (labelMembers S E d 0).card = semigroupPrefixCard (S.comap (mulHom d)) (E / d) := by
  classical
  let F := labelMembers S E d 0
  let G := (Finset.Icc 1 (E / d)).filter (· ∈ S.comap (mulHom d))
  have hdiv (z : ℕ) (hz : z ∈ F) : d ∣ z :=
    (ZMod.natCast_eq_zero_iff _ _).mp (Shared.mem_labelMembers.mp hz).2.2
  have hInj : Set.InjOn (fun z : ℕ => z / d) F := by
    intro z hz z' hz' heq
    change z / d = z' / d at heq
    have hz'₁ := Nat.mul_div_cancel' (hdiv z hz)
    have hz'₂ := Nat.mul_div_cancel' (hdiv z' hz')
    rw [heq, hz'₂] at hz'₁
    exact hz'₁.symm
  have heq : F.image (· / d) = G := by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨⟨hlo, hhi⟩, hS, -⟩ := Shared.mem_labelMembers.mp hz
      have h := Nat.mul_div_cancel' (hdiv z hz)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hhi⟩, ?_⟩
      · change 0 < z / d
        apply Nat.pos_of_ne_zero
        intro hz0
        rw [hz0, mul_zero] at h
        omega
      · change d * (z / d) ∈ S
        rwa [h]
    · intro hw
      obtain ⟨hI, hS⟩ := Finset.mem_filter.mp hw
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
      change d * w ∈ S at hS
      have hpos := Nat.mul_pos hd (show 0 < w by omega)
      have hle : d * w ≤ E := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hd).mp hhi
      exact ⟨d * w, Shared.mem_labelMembers.mpr ⟨⟨hpos, hle⟩, hS,
        (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right d w)⟩, Nat.mul_div_cancel_left w hd⟩
  change F.card = G.card
  rw [← heq, Finset.card_image_of_injOn hInj]

/-- A missing positive multiple of `d` forces about half the sites up to it in label zero
to be vacant, even when more zero-label members are counted above it. -/
theorem zero_label_hole_count {S : AddSubmonoid ℕ} {E τ d : ℕ} (hd : 0 < d) (hτ : 0 < τ)
    (hdτ : d ∣ τ) (hE : τ ≤ E) (hmiss : τ ∉ S) :
    2 * (d * (labelMembers S E d 0).card) + τ ≤ 2 * E + d := by
  let T := S.comap (mulHom d)
  let M := τ / d
  have hM : d * M = τ := Nat.mul_div_cancel' hdτ
  have hMpos : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.mul_zero] at hM
    omega
  have hmiss' : M ∉ T := by
    intro h
    apply hmiss
    change d * M ∈ S at h
    rwa [hM] at h
  have hpair := Shared.pairCount_prefix (a := 0) (b := M - 1) hmiss' (by omega) (by omega)
  simp only [Nat.sub_zero] at hpair
  rw [Shared.semigroupPrefixCard_zero, show M - (M - 1) - 1 = 0 by omega, Shared.semigroupPrefixCard_zero] at hpair
  have hcut : M - 1 ≤ E / d := (Nat.sub_le M 1).trans (Nat.div_le_div_right hE)
  have hcount := Shared.semigroupPrefixCard_le_add T hcut
  have hlin : 2 * semigroupPrefixCard T (E / d) + M ≤ 2 * (E / d) + 1 := by omega
  rw [zero_label_card hd]
  have hfin := Nat.mul_le_mul_left d hlin
  have hex : d * (E / d) ≤ E := by simpa [Nat.mul_comm] using Nat.div_mul_le_self E d
  rw [show d * (2 * semigroupPrefixCard T (E / d) + M) =
      2 * (d * semigroupPrefixCard T (E / d)) + d * M by ring,
    show d * (2 * (E / d) + 1) = 2 * (d * (E / d)) + d by ring, hM] at hfin
  exact hfin.trans (by omega)

/-- A word of scale strictly below one leaves a complement of scale `1 - h`. -/
private theorem complement_limit {U : Ultrafilter ℕ} {W : ℕ → ℕ} {h : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hW : Tendsto (fun n => (W n : ℝ) / n) U (𝓝 h))
    (ht : h < 1) : Tendsto (fun n => ((n - W n : ℕ) : ℝ) / n) U (𝓝 (1 - h)) := by
  have hlim : Tendsto (fun n : ℕ => 1 - (W n : ℝ) / n) U (𝓝 (1 - h)) :=
    tendsto_const_nhds.sub hW
  refine hlim.congr' ?_
  filter_upwards [hW.eventually (gt_mem_nhds ht), hU (eventually_gt_atTop 0)] with n hn hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ hnR, one_mul] at hn
  have hle : W n ≤ n := by exact_mod_cast hn.le
  simp only [Nat.cast_sub hle, sub_div, div_self hnR.ne']

/-- The limiting height of a target-residue word is at least one minus the conductor
ceiling, and at least one minus twice the zero-label vacancy. This applies also to words
of one or two slots, which are impossible when their minima are strictly below the cutoff. -/
theorem shortWord_bounds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {d : ℕ} {C c w h : ℝ}
    {W : ℕ → ℕ} (hd : 0 < d) (hC0 : 0 ≤ C) (hCc : C ≤ c) (hw : 0 ≤ w)
    (hU : (U : Filter ℕ) ≤ atTop) (hmiss : ∀ᶠ n in (U : Filter ℕ), n ∉ S n)
    (hC : HasConductor U S d C)
    (hW : ∀ᶠ n in (U : Filter ℕ), W n ∈ S n ∧ (W n : ZMod d) = n)
    (hh : Tendsto (fun n => (W n : ℝ) / n) U (𝓝 h))
    (hzero : Tendsto (fun n => (d : ℝ) * (labelMembers (S n) ⌊c * n⌋₊ d 0).card / n) U
      (𝓝 (c - w))) : 1 - C ≤ h ∧ 1 ≤ h + 2 * w := by
  have hcomp (ht : h < 1) : ∀ᶠ n in (U : Filter ℕ),
      d ∣ n - W n ∧ 0 < n - W n ∧ n - W n ∉ S n := by
    filter_upwards [hW, hmiss, hh.eventually (gt_mem_nhds ht), hU (eventually_gt_atTop 0)]
      with n hnW hnmiss hn hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hnR, one_mul] at hn
    have hlt : W n < n := by exact_mod_cast hn
    have hdiv : (↑(n - W n : ℕ) : ZMod d) = 0 := by rw [Nat.cast_sub hlt.le, hnW.2, sub_self]
    refine ⟨(ZMod.natCast_eq_zero_iff _ _).mp hdiv, by omega, fun h => hnmiss ?_⟩
    have hsum := (S n).add_mem hnW.1 h
    rwa [Nat.add_sub_of_le hlt.le] at hsum
  have hlo : 1 - C ≤ h := by
    by_contra! hbad
    have ht : h < 1 := by linarith
    obtain ⟨θ, hθC, hθ⟩ := exists_between (show C < 1 - h by linarith)
    have hbad' : ∀ᶠ n in (U : Filter ℕ), False := by
      filter_upwards [hcomp ht, hC θ hθC, (complement_limit hU hh ht).eventually (lt_mem_nhds hθ),
        hU (eventually_gt_atTop 0)] with n hn htail hθn hn0
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      exact hn.2.2 (htail (n - W n) hn.1 (((lt_div_iff₀ hnR).mp hθn).le))
    exact hbad'.exists.elim fun _ h => h
  refine ⟨hlo, ?_⟩
  by_cases ht : h < 1
  · have hlim := complement_limit hU hh ht
    let E' (n : ℕ) := max ⌊c * n⌋₊ (n - W n)
    have hE : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) U (𝓝 c) :=
      Shared.tendsto_div_of_abs_sub_le hU (Eventually.of_forall (Shared.abs_floor_sub_le (hC0.trans hCc)))
    have hE' : Tendsto (fun n => (E' n : ℝ) / n) U (𝓝 c) := by
      have hmax := hE.max hlim
      rw [max_eq_left (show 1 - h ≤ c by linarith)] at hmax
      refine hmax.congr' (Eventually.of_forall fun n => ?_)
      simp only [E', Nat.cast_max, max_div_div_right (show (0 : ℝ) ≤ n by positivity)]
    have hL := (hzero.const_mul 2).add hlim
    have h1n : Tendsto (fun n : ℕ => (d : ℝ) / n) U (𝓝 0) := by
      have ho := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
      simpa [div_eq_mul_inv] using ho.const_mul (d : ℝ)
    have hR := (hE'.const_mul 2).add h1n
    have hcount := le_of_tendsto_of_tendsto hL hR ?_
    · linarith
    filter_upwards [hcomp ht, hU (eventually_gt_atTop 0)] with n hn hn0
    have hcard := zero_label_hole_count hd hn.2.1 hn.1 (le_max_right ⌊c * n⌋₊ (n - W n)) hn.2.2
    have hmono : (labelMembers (S n) ⌊c * n⌋₊ d 0).card ≤ (labelMembers (S n) (E' n) d 0).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨⟨hz1, hzE⟩, hzS, hzr⟩ := Shared.mem_labelMembers.mp hz
      exact Shared.mem_labelMembers.mpr ⟨⟨hz1, hzE.trans (le_max_left _ _)⟩, hzS, hzr⟩
    have hfin := (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hmono)) _).trans hcard
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    simp only [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hnR]
    exact_mod_cast hfin
  · linarith

end Erdos361.Row10
