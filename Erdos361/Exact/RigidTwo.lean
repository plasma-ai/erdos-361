module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.Reciprocal.Lower
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.RigidTwoArithmetic
import Erdos361.Exact.RigidTwoPacking
import Erdos361.Exact.RigidTwoPadding
import Erdos361.Exact.RigidTwoSelect
import Erdos361.Exact.RigidTwoTransfer
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limiting counts for submonoids supported on two classes

A positive density keeps the modulus bounded. After fixing it and the
multiplier that reaches the target residue, the finite packing bounds
and the shift into the second class determine both possible shapes.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

/-- A positive limiting density bounds the order of a two-class projection. -/
private theorem bounded_order {U : Ultrafilter ℕ} {N m D : ℕ → ℕ} {p : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : 0 < p)
    (hm : Tendsto (fun n => (m n : ℝ) / n) U (𝓝 p))
    (hbound : ∀ᶠ n in (U : Filter ℕ), N n ≤ n ∧ D n * m n ≤ 2 * N n + D n) :
    ∃ d : ℕ, ∀ᶠ n in (U : Filter ℕ), D n = d := by
  have hone : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  obtain ⟨C, hC⟩ := exists_nat_gt (2 / (p / 2))
  have hC' := (div_lt_iff₀ (by linarith : 0 < p / 2)).mp hC
  suffices hd : ∀ᶠ n in (U : Filter ℕ), D n ≤ C by
    obtain ⟨d, -, hd⟩ := Shared.boundedEventuallyConst U D C hd
    exact ⟨d, hd⟩
  filter_upwards [hbound, hU (eventually_gt_atTop 0),
    (hm.sub hone).eventually (lt_mem_nhds (by linarith : p / 2 < p - 0))]
    with n hn hpos hlarge
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  have hineq : (D n : ℝ) * m n ≤ 2 * (n : ℝ) + D n := by
    exact_mod_cast (show D n * m n ≤ 2 * n + D n by omega)
  rw [← sub_div, lt_div_iff₀ hn'] at hlarge
  by_contra! h
  have hlt : (C : ℝ) < D n := by exact_mod_cast h
  have hbig : 2 < (D n : ℝ) * (p / 2) :=
    hC'.trans (mul_lt_mul_of_pos_right hlt (by linarith))
  nlinarith only [mul_lt_mul_of_pos_right hbig hn',
    mul_le_mul_of_nonneg_left hlarge.le (Nat.cast_nonneg (α := ℝ) (D n)), hineq]

/-- Normalizing a nonnegative integer count bounded by the target. -/
private theorem count_limit {U : Ultrafilter ℕ} {f : ℕ → ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hf : ∀ᶠ n in (U : Filter ℕ), f n ≤ n) :
    ∃ x : ℝ, 0 ≤ x ∧ Tendsto (fun n => (f n : ℝ) / n) U (𝓝 x) := by
  obtain ⟨x, hx, -, ht⟩ := Shared.boundedTendsto U (fun n => (f n : ℝ) / n) 0 1 (by
    filter_upwards [hf, hU (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    exact ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hn)⟩)
  exact ⟨x, hx, ht⟩

/-- Normalized length of the interval on which a missing multiple halves the count. -/
private theorem deficit_limit {U : Ultrafilter ℕ} {N X : ℕ → ℕ} {A T : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 A))
    (hX : Tendsto (fun n => (X n : ℝ) / n) U (𝓝 T)) (h : ℕ) :
    Tendsto (fun n => ((min (n - h * X n) (N n) : ℕ) : ℝ) / n) U
      (𝓝 (min (max 0 (1 - h * T)) A)) := by
  have ht := (tendsto_const_nhds (x := (0 : ℝ))).max
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hX.const_mul (h : ℝ)))
  refine (ht.min hN).congr' ?_
  filter_upwards [hU (eventually_gt_atTop 0)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Nat.cast_min, ← min_div_div_right hn'.le]
  congr 1
  rw [← mul_div_assoc]
  rcases le_total (h * X n) n with hle | hle
  · have hle' : (h : ℝ) * X n ≤ n := by exact_mod_cast hle
    rw [Nat.cast_sub hle, Nat.cast_mul, sub_div, div_self hn'.ne', max_eq_right]
    exact sub_nonneg.mpr ((div_le_one hn').mpr hle')
  · have hle' : (n : ℝ) ≤ h * X n := by exact_mod_cast hle
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, zero_div, max_eq_left]
    exact sub_nonpos.mpr ((one_le_div hn').mpr hle')

/-- Carry the two finite packing bounds to the limits with fixed order and multiplier. -/
private theorem packing_limit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {N X : ℕ → ℕ} {d h : ℕ} {A M T H W : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hd : 0 < d)
    (hg : ∀ᶠ n in (U : Filter ℕ), n ∉ S n ∧ X n ∈ S n ∧ 0 < X n ∧ X n ≤ N n ∧
      (∀ m ∈ S n, 0 < m → m ≤ N n → ¬ d ∣ m → X n ≤ m ∧ m ≡ X n [MOD d]) ∧
      h * X n ≡ n [MOD d])
    (hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 A))
    (hm : Tendsto (fun n => (semigroupPrefixCard (S n) (N n) : ℝ) / n) U (𝓝 M))
    (hX : Tendsto (fun n => (X n : ℝ) / n) U (𝓝 T))
    (hH : Tendsto (fun n => (twoH (S n) (N n) d (X n) : ℝ) / n) U (𝓝 H))
    (hW : Tendsto (fun n => (twoW (S n) n (N n) d (X n) h : ℝ) / n) U (𝓝 W)) :
    2 * d * (M + H) + 2 * T + min (max 0 (1 - h * T)) A ≤ 4 * A ∧
      d * (M + H) + T + min (max 0 (1 - h * T)) A ≤ 2 * A + d * W := by
  have hdef := deficit_limit hU hN hX h
  have hdz : Tendsto (fun n : ℕ => (d : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left hU
  have hboth := hg.mono fun _ ⟨hn, hXS, hpos, htop, hclass, hhit⟩ =>
    rigid_two_packing hn hd hXS hpos htop hclass hhit
  constructor
  · have hlim := (hN.const_mul 4).add (hdz.const_mul 2)
    simp only [mul_zero, add_zero] at hlim
    apply le_of_tendsto_of_tendsto
      ((((hm.add hH).const_mul (2 * (d : ℝ))).add (hX.const_mul 2)).add hdef) hlim
    filter_upwards [hboth] with n hboth
    simp only [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hboth.1) (by positivity)
  · have hlim := ((hN.const_mul 2).add hdz).add (hW.const_mul (d : ℝ))
    simp only [add_zero] at hlim
    apply le_of_tendsto_of_tendsto ((((hm.add hH).const_mul (d : ℝ)).add hX).add hdef) hlim
    filter_upwards [hboth] with n hboth
    simp only [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hboth.2) (by positivity)

/-- Below the least nondivisor, the reciprocal cutoff is exact. -/
private theorem cutoff_limit {U : Ultrafilter ℕ} {k : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hq : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n)
    (hk : 2 ≤ k) : Tendsto (fun n => ((n / k : ℕ) : ℝ) / n) U (𝓝 (1 / (k : ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hq, hU (eventually_gt_atTop 0)] with n hn hpos
  have hkn := dvd_of_lt_leastNondivisor (show 0 < k by omega) hn
  rw [Nat.cast_div_charZero hkn, div_right_comm, div_self (by positivity)]

/-- A fixed order and multiplier, with the first nonmultiple at each target. -/
private structure TwoWitness (S : AddSubmonoid ℕ) (n k d h X : ℕ) : Prop where
  div : d ∣ leastPositive S
  mem : X ∈ S
  pos : 0 < X
  top : X ≤ n / k
  large : n / k < 2 * X
  unit : Nat.Coprime X d
  second : ∀ m ∈ S, 0 < m → m ≤ n / k → ¬ d ∣ m → X ≤ m ∧ m ≡ X [MOD d]
  hit : h * X ≡ n [MOD d]

/-- The density gives a bounded modulus. The multiplier is smaller still. -/
private theorem fix_witness {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hU : (U : Filter ℕ) ≤ atTop)
    (hp : 0 < p)
    (hm : Tendsto (fun n => (semigroupPrefixCard (S n) (n / k) : ℝ) / n) U (𝓝 p))
    (hS : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n ∧ 0 < leastPositive (S n))
    (htwo : ∀ᶠ n in (U : Filter ℕ), ∃ d : ℕ, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      ∃ u : ℕ, ∀ m ∈ S n, m ≤ n / k → d ∣ m ∨ m ≡ u [MOD d])
    (hgcd : ∀ᶠ n in (U : Filter ℕ), ((Finset.Icc 1 (n / k)).filter (· ∈ S n)).gcd id = 1) :
    ∃ (d h : ℕ) (X : ℕ → ℕ), k < d ∧ 1 ≤ h ∧ h < d ∧
      ∀ᶠ n in (U : Filter ℕ), TwoWitness (S n) n k d h (X n) := by
  let good (n : ℕ) (d h X : ℕ) :=
    k < d ∧ d * semigroupPrefixCard (S n) (n / k) ≤ 2 * (n / k) + d ∧
      1 ≤ h ∧ h < d ∧ TwoWitness (S n) n k d h X
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ d h X, good n d h X := by
    filter_upwards [hS, htwo, hgcd] with n hs ht hg
    obtain ⟨d, hdx, hdn, u, hu⟩ := ht
    obtain ⟨hd, hb, X, h, hXS, hX0, hX, hlarge, hcop, hclass, hh, hh', hhit⟩ :=
      rigid_two_select hk hs.1 hdx hs.2 hdn hu hg
    exact ⟨d, h, X, hd, hb, hh, hh', hdx, hXS, hX0, hX, hlarge, hcop, hclass, hhit⟩
  have hev : ∃ D H X : ℕ → ℕ, ∀ᶠ n in (U : Filter ℕ), good n (D n) (H n) (X n) := by
    have hall : ∀ n, (∃ d h X, good n d h X) → ∃ d h X, good n d h X := fun _ ht => ht
    choose! D H X hgood using hall
    exact ⟨D, H, X, hex.mono fun n hn => hgood n hn⟩
  obtain ⟨D, H, X, hw⟩ := hev
  obtain ⟨d, hd⟩ := bounded_order (N := fun n => n / k) (D := D) hU hp hm
    (hw.mono fun n hn => ⟨Nat.div_le_self n _, hn.2.1⟩)
  obtain ⟨h, -, hh⟩ := Shared.boundedEventuallyConst U H d
    ((hw.and hd).mono fun _ hn => hn.1.2.2.2.1.le.trans_eq hn.2)
  have hfixed : ∀ᶠ n in (U : Filter ℕ), good n d h (X n) := by
    filter_upwards [hw, hd, hh] with n hgood hd hh
    rwa [← hd, ← hh]
  obtain ⟨_, hsome⟩ := hfixed.exists
  exact ⟨d, h, X, hsome.1, hsome.2.2.1, hsome.2.2.2.1, hfixed.mono fun _ hn => hn.2.2.2.2⟩

/-- For a profile of scale zero supported on two classes modulo an order
that does not divide the target, only a vanishing proportion lies outside
one of the two modular models. -/
theorem rigid_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hP : StandingProfile U S P 0)
    (hm : 1 / ((k : ℝ) * (k + 1)) ≤ P (1 / (k : ℝ)))
    (hS : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n ∧ 0 < leastPositive (S n))
    (htwo : ∀ᶠ n in (U : Filter ℕ), ∃ d : ℕ, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      ∃ u : ℕ, ∀ m ∈ S n, m ≤ n / k → d ∣ m ∨ m ≡ u [MOD d])
    (hgcd : ∀ᶠ n in (U : Filter ℕ), ((Finset.Icc 1 (n / k)).filter (· ∈ S n)).gcd id = 1) :
    Tendsto (fun n => ((((Finset.Icc 1 (n / k)).filter (· ∈ S n)) \
      multiplesInInterval (n / k) (k + 1)).card : ℝ) / n) U (𝓝 0) ∨
    (3 ≤ k ∧ (∀ᶠ n in (U : Filter ℕ), Nat.Coprime n (k + 2)) ∧
      Tendsto (fun n => ((((Finset.Icc 1 (n / k)).filter (· ∈ S n)) \
        (multiplesInInterval (n / k) (k + 2) ∪
         ((Finset.Ioc (n / (k + 1)) (n / k)).filter fun x => (k + 2) ∣ x + n))).card : ℝ) / n)
        U (𝓝 0)) := by
  let N (n : ℕ) := n / k
  have hq := hS.mono fun _ h => h.1
  have hU := hP.le_atTop
  have hN := cutoff_limit hU hq hk
  have hM := Shared.profileAlongCutoffs U S P hP.toIsProfile N _ hN
  have hk0 : 0 < k := by omega
  obtain ⟨d, h, X, hd, hh, hhd, hw⟩ := fix_witness hk hU (lt_of_lt_of_le (by positivity) hm)
    hM hS htwo hgcd
  -- Take limits of the starting point, the holes and the available small multiples.
  have hNt (n : ℕ) : N n ≤ n := Nat.div_le_self n k
  obtain ⟨T, -, hX⟩ := count_limit (f := X) hU (hw.mono fun n hx => hx.top.trans (hNt n))
  obtain ⟨H, hH0, hH⟩ := count_limit (f := fun n => twoH (S n) (N n) d (X n)) hU (by
    filter_upwards [hw] with n hx
    apply le_trans (Finset.card_filter_le _ _)
    rw [Nat.card_Icc]
    have := hx.pos
    have := hNt n
    omega)
  obtain ⟨W, -, hW⟩ := count_limit (f := fun n => twoW (S n) n (N n) d (X n) h) hU (by
    apply Eventually.of_forall
    intro n
    apply le_trans (Finset.card_filter_le _ _)
    rw [Nat.card_Icc]
    have := hNt n
    omega)
  have hx : 1 / (k : ℝ) ≤ 2 * T := by
    apply le_of_tendsto_of_tendsto hN (hX.const_mul 2)
    filter_upwards [hw] with n hx
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hx.large.le) (by positivity)
  have ht : T ≤ 1 / (k : ℝ) := by
    apply le_of_tendsto_of_tendsto hX hN
    filter_upwards [hw] with n hx
    exact div_le_div_of_nonneg_right (by exact_mod_cast hx.top) (by positivity)
  have hd0 : 0 < d := by omega
  obtain ⟨hpack, hcount⟩ := packing_limit (S := S) hU hd0 (by
    filter_upwards [hP.omits, hw] with n hn hw
    exact ⟨hn, hw.mem, hw.pos, hw.top, hw.second, hw.hit⟩) hN hM hX hH hW
  have hshift := rigid_two_shift (S := S) hU hh (by
    filter_upwards [hP.omits, hw, hS] with n hn hw hs
    have hmem := Nat.sInf_mem
      (show {w | 0 < w ∧ w ∈ S n}.Nonempty from ⟨X n, hw.pos, hw.mem⟩)
    exact ⟨hn, hmem.2, hs.2, hw.div, hw.mem, hw.hit⟩) hP.scale hN hX hW hH
  apply rigid_two_transfer (S := S) (d := d) (h := h) hU hk hq
    (hw.mono fun _ hw => ⟨hw.unit, hw.second, hw.hit⟩) hX
  apply rigid_two_arithmetic hk hd hh hhd hx ht hH0 _ _ hshift
  · exact le_trans (by gcongr) hpack
  · exact le_trans (by gcongr) hcount

end Erdos361.Reciprocal
