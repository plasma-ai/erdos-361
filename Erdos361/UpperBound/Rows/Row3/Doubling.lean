module

public import Erdos361.UpperBound.Outer.Rows
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 3: the doubled projection

The comparisons of range D of row 3 double the projection `R(q)` of the prefix
through `q n` modulo `x_n`. With `2q < 1 + a` the doubled row misses the target, and the
Kneser bound in the stabilizer quotient of order `e` gives one of two cases along the ultrafilter.
Either the order diverges and `Z(2q) ≥ 2 Z(q)`, or it is fixed, with `e ∤ 60060`, a projection
`B ∋ 0` of `R(q)` and the label `b ∉ 2B` of the targets: then `R(q) + R(q)` fills the preimage
of `2B`, so `e Z(2q) ≥ (2|B| - 1) a`, every label of `2B` is filled from `2q - a`, and the
prefix through `y ≤ q` lies in `|B|` labels. -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row3

open Shared A1

/-- Residues of the rows through `T` and `T'` add into the row through `T + T'`. -/
theorem add_mem_rowResidues {S : AddSubmonoid ℕ} {x T T' : ℕ} {r r' : ZMod x}
    (hr : r ∈ rowResidues S x T) (hr' : r' ∈ rowResidues S x T') :
    r + r' ∈ rowResidues S x (T + T') := by
  classical
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hr'
  obtain ⟨hmT, hmS⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmT', hmS'⟩ := Finset.mem_filter.mp hm'
  rw [Finset.mem_range] at hmT hmT'
  simpa using natCast_mem_rowResidues (x := x) (S.add_mem hmS hmS')
    (show m + m' ≤ T + T' by omega)

/-- A member `s` of `S` puts every `y ≡ s` modulo a member `x` with `s < y + x` in `S`. -/
theorem mem_of_natCast_eq {S : AddSubmonoid ℕ} {x s y : ℕ} (hxS : x ∈ S) (hs : s ∈ S)
    (hsy : (y : ZMod x) = s) (hlt : s < y + x) : y ∈ S := by
  have hmod : y ≡ s [MOD x] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hsy
  have hle : s ≤ y := by
    by_contra! h
    have hdvd := (Nat.modEq_iff_dvd' h.le).mp hmod
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  have hy : y = s + x * k := by rw [← hk, Nat.add_sub_cancel' hle]
  rw [hy]
  exact S.add_mem hs (by simpa [smul_eq_mul, mul_comm] using S.nsmul_mem hxS k)

/-- **The doubled quotient.** At one target with `2T < n + x`, some order `e ∣ x` carries the
projection `Q` of `R(T)`: the label of `n` misses `Q + Q`, the doubled row `R(T) + R(T)` is the
full preimage of `Q + Q` and fills `(2|Q| - 1) x / e` residues of `R(2T)`, and
`|R(T)| e ≤ |Q| x`. -/
theorem doubled_quotient (S : AddSubmonoid ℕ) (n x T : ℕ) :
    ∃ e : ℕ, n ∉ S → x ∈ S → 0 < x → 2 * T + 1 ≤ n + x →
      0 < e ∧ e ∣ x ∧
      (n : ZMod e) ∉ (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) +
        (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) ∧
      (∀ r : ZMod x, (r.cast : ZMod e) ∈ (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) +
          (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) →
        r ∈ rowResidues S x T + rowResidues S x T) ∧
      (2 * ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card - 1) * x ≤
        (rowResidues S x (2 * T)).card * e ∧
      (rowResidues S x T).card * e ≤
        ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card * x := by
  classical
  by_cases hyp : n ∉ S ∧ x ∈ S ∧ 0 < x ∧ 2 * T + 1 ≤ n + x
  swap
  · exact ⟨0, fun h₁ h₂ h₃ h₄ => absurd ⟨h₁, h₂, h₃, h₄⟩ hyp⟩
  obtain ⟨hn, hx, hx₀, hbudget⟩ := hyp
  have : NeZero x := ⟨hx₀.ne'⟩
  set R := rowResidues S x T
  have hR : (0 : ZMod x) ∈ R := zero_mem_rowResidues S x T
  obtain ⟨e, he, he₀, hpre, -, hpartial, -, hcard⟩ :=
    kneserZModQuotient x 2 (fun _ => R) (by decide) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  set Q := R.image (ZMod.cast : ZMod x → ZMod e)
  have hpre' (r : ZMod x) : r ∈ R + R ↔ (r.cast : ZMod e) ∈ Q + Q := by
    have := hpre r
    rwa [sumFinset_const, sumFinset_const, two_nsmul, two_nsmul] at this
  have hmiss : (n : ZMod x) ∉ R + R := by
    have := natCast_notMem_sumFinset_rowResidues (h := 2) (Y := T) hx hn (by omega)
    rwa [sumFinset_const, two_nsmul] at this
  have hQmiss : (n : ZMod e) ∉ Q + Q := by
    rw [← ZMod.cast_natCast he n]
    exact mt (hpre' _).mpr hmiss
  -- Kneser's bound `2|Q| ≤ |Q + Q| + 1` in the quotient.
  have hgrow : 2 * Q.card ≤ (Q + Q).card + 1 := by
    have := (hpartial 2 le_rfl (by norm_num)).2
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      sumFinset_const, two_nsmul] using this
  -- The complement of `R + R` maps into the complement of `Q + Q`.
  let ψ := (ZMod.castHom he (ZMod e)).toAddMonoidHom
  have hψ : Function.Surjective ψ := ZMod.castHom_surjective he
  have hcast : (ψ : ZMod x → ZMod e) = ZMod.cast := by
    funext z
    simp [ψ, ZMod.castHom_apply]
  have hcomp := card_mul_card_le_card_image_mul ψ hψ (R + R)ᶜ
  have himg : ((R + R)ᶜ.image ψ) ⊆ (Q + Q)ᶜ := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_compl] at hr ⊢
    rw [hcast]
    exact fun h => hr ((hpre' r).mpr h)
  have hle := Finset.card_le_card himg
  rw [Finset.card_compl, ZMod.card] at hle
  rw [Finset.card_compl, ZMod.card, ZMod.card] at hcomp
  have hRR : (R + R).card ≤ x := by
    simpa [ZMod.card] using Finset.card_le_univ (R + R)
  have hQQ : (Q + Q).card ≤ e := by
    simpa [ZMod.card] using Finset.card_le_univ (Q + Q)
  have hkey : (Q + Q).card * x ≤ (R + R).card * e := by
    have h₁ : (x - (R + R).card) * e ≤ (e - (Q + Q).card) * x :=
      hcomp.trans (Nat.mul_le_mul_right _ hle)
    rw [Nat.sub_mul, Nat.sub_mul] at h₁
    have h₂ : (R + R).card * e ≤ x * e := Nat.mul_le_mul_right _ hRR
    have h₃ : (Q + Q).card * x ≤ e * x := Nat.mul_le_mul_right _ hQQ
    rw [mul_comm e x] at h₁ h₃
    omega
  have hsub : R + R ⊆ rowResidues S x (2 * T) := fun r hr => by
    obtain ⟨r₁, h₁, r₂, h₂, rfl⟩ := Finset.mem_add.mp hr
    simpa [two_mul] using add_mem_rowResidues h₁ h₂
  refine ⟨e, fun _ _ _ _ => ⟨he₀, he, hQmiss, fun r hr => (hpre' r).mpr hr, ?_, hcard 0⟩⟩
  calc (2 * Q.card - 1) * x ≤ (Q + Q).card * x := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (R + R).card * e := hkey
    _ ≤ (rowResidues S x (2 * T)).card * e := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)

/-- **The doubled dichotomy**. On multiples of `D` with `0 ≤ q` and `2q < 1 + a`, either
`Z(2q) ≥ 2 Z(q)`, or a fixed order `e ∤ D` and projection `B ∋ 0` of `R(q)` give
`e Z(2q) ≥ (2|B| - 1) a`, the prefix bound `e P(y) ≤ |B| (y - a)` for `a ≤ y ≤ q`, targets
outside `B + B`, tails from each `H₀ > 2q - a` in the labels of `B + B`, and the members
through `q n` have labels in `B`, each label of `B` with one of them. -/
theorem doubled_dichotomy {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a q : ℝ} {D : ℕ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hD : ∀ᶠ n in U, D ∣ n) (hq : 0 ≤ q)
    (hq2 : 2 * q < 1 + a) :
    2 * windowMass P a q ≤ windowMass P a (2 * q) ∨
      ∃ (e : ℕ) (B : Finset (ZMod e)), 0 < e ∧ ¬e ∣ D ∧ (0 : ZMod e) ∈ B ∧
        ((2 * B.card - 1 : ℕ) : ℝ) * a ≤ e * windowMass P a (2 * q) ∧
        (∀ y, a ≤ y → y ≤ q → P y * e ≤ B.card * (y - a)) ∧
        (∀ᶠ n : ℕ in U, (n : ZMod e) ∉ B + B) ∧
        (∀ H₀, 2 * q - a < H₀ →
          ∀ᶠ n : ℕ in U, ∀ y : ℕ, (y : ZMod e) ∈ B + B → H₀ * n ≤ y → y ∈ S n) ∧
        (∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ℝ) ≤ q * n → (z : ZMod e) ∈ B) ∧
        ∀ᶠ n : ℕ in U, ∀ r ∈ B, ∃ z ∈ S n, (z : ℝ) ≤ q * n ∧ (z : ZMod e) = r := by
  classical
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  set T : ℕ → ℕ := fun n => ⌊q * n⌋₊ with hTdef
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 q) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hq))
  have hT2 : Tendsto (fun n => ((2 * T n : ℕ) : ℝ) / n) U (𝓝 (2 * q)) :=
    (hT.const_mul 2).congr fun n => by push_cast; ring
  have hz := projectedPrefixLimit U S P _ a hP.toIsProfile hx T q hT
  have hz2 := projectedPrefixLimit U S P _ a hP.toIsProfile hx (fun n => 2 * T n) (2 * q) hT2
  -- Eventually `2 T + 1 ≤ n + x_n`.
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have hf : Tendsto (fun n => ((2 * T n + 1 : ℕ) : ℝ) / n) U (𝓝 (2 * q)) := by
    refine tendsto_div_of_abs_sub_le hl (K := 5) (Eventually.of_forall fun n => ?_)
    have := abs_floor_sub_le hq n
    rw [abs_le] at this ⊢
    push_cast
    constructor <;> linarith
  have hg : Tendsto (fun n => ((n + leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (1 + a)) :=
    (tendsto_add_div hone hx.tendsto).congr fun n => by push_cast; ring
  have hbud : ∀ᶠ n in U, 2 * T n + 1 ≤ n + leastPositive (S n) := by
    filter_upwards [eventually_lt_of_tendsto hl hf hg hq2] with n hn
    exact_mod_cast hn.le
  have hgood : ∀ᶠ n in U, n ∉ S n ∧ leastPositive (S n) ∈ S n ∧ 0 < leastPositive (S n) ∧
      2 * T n + 1 ≤ n + leastPositive (S n) ∧ D ∣ n := by
    filter_upwards [hP.omits, hx.mem, hx.tendsto.eventually (lt_mem_nhds ha), hbud, hD]
      with n hnS hxS hxn hb h6
    refine ⟨hnS, hxS, Nat.pos_of_ne_zero fun h0 => ?_, hb, h6⟩
    rw [h0, Nat.cast_zero, zero_div] at hxn
    exact lt_irrefl 0 hxn
  choose E hE using fun n => doubled_quotient (S n) n (leastPositive (S n)) (T n)
  by_cases hbdd : ∃ N : ℕ, ∀ᶠ n in U, E n ≤ N
  · -- A fixed order.
    right
    obtain ⟨N, hN⟩ := hbdd
    obtain ⟨e, -, hEc⟩ := boundedEventuallyConst U E N hN
    have he0 : 0 < e := by
      obtain ⟨n, hn, hEn⟩ := (hgood.and hEc).exists
      exact hEn ▸ (hE n hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1).1
    have : NeZero e := ⟨he0.ne'⟩
    obtain ⟨B, hB⟩ := exists_eventually_eq_of_finite U (fun n =>
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e))
    have hfix : ∀ᶠ n in U, n ∉ S n ∧ leastPositive (S n) ∈ S n ∧ D ∣ n ∧
        e ∣ leastPositive (S n) ∧ (n : ZMod e) ∉ B + B ∧
        (∀ r : ZMod (leastPositive (S n)), (r.cast : ZMod e) ∈ B + B →
          r ∈ rowResidues (S n) (leastPositive (S n)) (T n) +
            rowResidues (S n) (leastPositive (S n)) (T n)) ∧
        (2 * B.card - 1) * leastPositive (S n) ≤
          (rowResidues (S n) (leastPositive (S n)) (2 * T n)).card * e ∧
        (rowResidues (S n) (leastPositive (S n)) (T n)).image
          (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = B := by
      filter_upwards [hgood, hEc, hB] with n hn hEn hBn
      have key := hE n hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
      rw [hEn] at key
      simp only [hBn] at key
      obtain ⟨-, hdvd, hmiss, hfull, hgrow, -⟩ := key
      exact ⟨hn.1, hn.2.1, hn.2.2.2.2, hdvd, hmiss, hfull, hgrow, hBn⟩
    obtain ⟨n₀, hn₀⟩ := hfix.exists
    have h0B : (0 : ZMod e) ∈ B := hn₀.2.2.2.2.2.2.2 ▸
      Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
    have heD : ¬e ∣ D := fun hd => hn₀.2.2.2.2.1 (by
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans hn₀.2.2.1)]
      simpa using Finset.add_mem_add h0B h0B)
    have hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B := by
      filter_upwards [hfix] with n hn z hz hzT
      rw [← hn.2.2.2.2.2.2.2]
      exact Finset.mem_image.mpr
        ⟨_, natCast_mem_rowResidues hz hzT, ZMod.cast_natCast hn.2.2.2.1 z⟩
    -- Each label of `B` has a member through `q n`.
    have hrep : ∀ᶠ n : ℕ in U, ∀ r ∈ B, ∃ z ∈ S n, (z : ℝ) ≤ q * n ∧ (z : ZMod e) = r := by
      filter_upwards [hfix] with n hn r hr
      rw [← hn.2.2.2.2.2.2.2] at hr
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hr
      unfold rowResidues at hρ
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
      refine ⟨z, hzS, ?_, (ZMod.cast_natCast hn.2.2.2.1 z).symm⟩
      exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hzT))).trans
        (Nat.floor_le (mul_nonneg hq (Nat.cast_nonneg _)))
    refine ⟨e, B, he0, heD, h0B, ?_, fun y hay hyq => prefix_le_window hP hT hlab ha.le hay hyq,
      hfix.mono fun _ hn => hn.2.2.2.2.1, fun H₀ hH₀ => ?_,
      hlab.mono fun n hn z hz hzq => hn z hz (Nat.le_floor hzq), hrep⟩
    · refine le_of_eventually_le_div (tendsto_mul_div _ hx.tendsto) (tendsto_mul_div _ hz2) ?_
      filter_upwards [hfix] with n hn
      have := hn.2.2.2.2.2.2.1
      rw [mul_comm (e : ℝ)]
      exact_mod_cast this
    · -- Every label of `B + B` is filled above `2 T - x_n`.
      have hgx : Tendsto (fun n => (H₀ * n + leastPositive (S n) : ℝ) / n) U (𝓝 (H₀ + a)) :=
        tendsto_add_div (tendsto_div_of_abs_sub_le (K := 0) hl
          (Eventually.of_forall fun n => by simp)) hx.tendsto
      filter_upwards [hfix, eventually_lt_of_tendsto hl hT2 hgx (by linarith)]
        with n hn hlt y hy hyH
      obtain ⟨-, hxS, -, hdvd, -, hfull, -, -⟩ := hn
      have hr := hfull (y : ZMod (leastPositive (S n))) (by rwa [ZMod.cast_natCast hdvd])
      obtain ⟨r₁, h₁, r₂, h₂, hr₁₂⟩ := Finset.mem_add.mp hr
      obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp h₂
      obtain ⟨hm₁T, hm₁S⟩ := Finset.mem_filter.mp hm₁
      obtain ⟨hm₂T, hm₂S⟩ := Finset.mem_filter.mp hm₂
      rw [Finset.mem_range] at hm₁T hm₂T
      refine mem_of_natCast_eq hxS ((S n).add_mem hm₁S hm₂S) (by push_cast; exact hr₁₂.symm) ?_
      have : ((2 * T n : ℕ) : ℝ) < y + leastPositive (S n) := by
        push_cast at hlt ⊢
        linarith
      have : 2 * T n < y + leastPositive (S n) := by exact_mod_cast this
      omega
  · -- A diverging order.
    left
    push Not at hbdd
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (a / ε)
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg ha.le hε.le) hN
    have haN : a / N ≤ ε := by
      rw [div_le_iff₀ hN0]
      rw [div_lt_iff₀ hε] at hN
      linarith
    suffices h : 2 * windowMass P a q ≤ windowMass P a (2 * q) + a / N by linarith
    have hgN : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (2 * T n)).card +
        leastPositive (S n) / N : ℝ) / n) U (𝓝 (windowMass P a (2 * q) + a / N)) := by
      refine tendsto_add_div hz2 ((hx.tendsto.div_const (N : ℝ)).congr fun n => ?_)
      ring
    refine le_of_eventually_le_div (tendsto_mul_div 2 hz) hgN ?_
    filter_upwards [hgood, hbdd N] with n hn hEN
    obtain ⟨-, -, -, -, hgrow, hcard⟩ := hE n hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    set j := ((rowResidues (S n) (leastPositive (S n)) (T n)).image
      (ZMod.cast : ZMod (leastPositive (S n)) → ZMod (E n))).card
    have hj : 1 ≤ j := Finset.card_pos.mpr
      ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues _ _ _)⟩
    have hgrow' : ((2 * j - 1 : ℕ) : ℝ) * leastPositive (S n) ≤
        (rowResidues (S n) (leastPositive (S n)) (2 * T n)).card * E n := by
      exact_mod_cast hgrow
    have hcard' : ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) * E n ≤
        j * leastPositive (S n) := by
      exact_mod_cast hcard
    rw [Nat.cast_sub (by omega), Nat.cast_mul] at hgrow'
    have hE0 : (N : ℝ) < E n := by exact_mod_cast hEN
    have hEpos : (0 : ℝ) < E n := hN0.trans hE0
    have hx0 : (0 : ℝ) ≤ leastPositive (S n) := Nat.cast_nonneg _
    have hxN : (leastPositive (S n) : ℝ) / E n ≤ leastPositive (S n) / N :=
      div_le_div_of_nonneg_left hx0 hN0 hE0.le
    have h2 : (2 * (rowResidues (S n) (leastPositive (S n)) (T n)).card -
        (rowResidues (S n) (leastPositive (S n)) (2 * T n)).card : ℝ) * E n ≤
        leastPositive (S n) := by
      push_cast at hgrow'
      nlinarith
    have h3 := (le_div_iff₀ hEpos).mpr h2
    linarith

end Erdos361.Row3
