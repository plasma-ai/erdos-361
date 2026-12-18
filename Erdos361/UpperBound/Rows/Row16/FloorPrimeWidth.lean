module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Primes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Width of a label with a direct target word -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row16

open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-- A label whose `h`-fold residue equals the omitted target has width at most
its farther distance from the physical reciprocal point `1/h`. -/
theorem direct_label_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e h : ℕ} [NeZero e] {r : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hh : 2 ≤ h)
    (hL : LabelProfile U S s e μ lam) (hμ : 0 < μ r)
    (hr : ∀ᶠ n : ℕ in U, (n : ZMod e) = h • r) :
    μ r ≤ max (s - 1 / (h : ℝ)) (1 / (h : ℝ) - lam r) := by
  classical
  let L (n : ℕ) := labelMembers (S n) ⌊s * n⌋₊ e r
  let F (n : ℕ) := (L n).image fun z => z / e
  let τ (n : ℕ) := (n - h * r.val) / e
  let y := lam r
  let lo := y / e
  let hi := s / e
  let R := max ((h : ℝ) * hi - 1 / e) (1 / e - (h : ℝ) * lo)
  have he : 0 < e := NeZero.pos e
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh₀ : (0 : ℝ) < h := by linarith only [hhR]
  obtain ⟨m, hm, hlim⟩ := hL.least r hμ
  have hys : y ≤ s := by linarith only [(labelPacking he hP hs hL hμ).1, hμ]
  have hlohi : lo ≤ hi := div_le_div_of_nonneg_right hys heR.le
  have hPos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hcoord {n z : ℕ} (hz : z ∈ L n) : z = e * (z / e) + r.val := by
    have hrmod : z % e = r.val := by
      have heq := congrArg ZMod.val (mem_labelMembers.mp hz).2.2.2
      simpa only [ZMod.val_natCast] using heq
    simpa only [hrmod, Nat.mul_comm e] using (Nat.div_add_mod z e).symm
  have hcard (n : ℕ) : (F n).card = (L n).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hEq
    change i / e = j / e at hEq
    rw [hcoord hi, hcoord hj, hEq]
  have hτeq : ∀ᶠ n : ℕ in U, n = e * τ n + h * r.val := by
    filter_upwards [hr, hP.le_atTop (eventually_ge_atTop (h * r.val))] with n hn hsmall
    have hmod : h * r.val ≡ n [MOD e] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hn])
    have hdvd : e ∣ n - h * r.val := (Nat.modEq_iff_dvd' hsmall).mp hmod
    have hd := Nat.mul_div_cancel' hdvd
    change n = e * ((n - h * r.val) / e) + h * r.val
    omega
  have hConst (c : ℝ) : Tendsto (fun n : ℕ => c / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hP.le_atTop
  have hτlim : Tendsto (fun n : ℕ => (τ n : ℝ) / n) U (𝓝 (1 / (e : ℝ))) := by
    have hlim' := (tendsto_const_nhds (x := (1 : ℝ))).sub (hConst (h * r.val : ℕ))
    have hd := hlim'.div_const (e : ℝ)
    rw [sub_zero] at hd
    apply hd.congr'
    filter_upwards [hτeq, hPos] with n hn hn₀
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hEq : ((τ n : ℕ) : ℝ) * e = n - (h * r.val : ℕ) := by
      have hn' : (n : ℝ) = (e : ℝ) * τ n + (h * r.val : ℕ) := by exact_mod_cast hn
      linarith only [hn']
    symm
    rw [eq_div_iff heR.ne', div_mul_eq_mul_div, hEq, sub_div, div_self hnR.ne']
  let q (n : ℕ) := |(m n : ℝ) / n - y|
  let θ (n : ℕ) := ((n : ℝ) * q n + r.val) / e
  have hq : Tendsto q U (𝓝 0) := by
    have hDiff := hlim.sub_const y
    rw [sub_self] at hDiff
    exact (tendsto_zero_iff_abs_tendsto_zero _).mp hDiff
  have hθ : Tendsto (fun n : ℕ => θ n / n) U (𝓝 0) := by
    have h := (hq.add (hConst r.val)).div_const (e : ℝ)
    rw [zero_add, zero_div] at h
    apply h.congr'
    filter_upwards [hPos] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    change (q n + (r.val : ℝ) / n) / e = ((n : ℝ) * q n + r.val) / e / n
    field_simp
  have hsites : ∀ᶠ n : ℕ in U, (F n).Nonempty ∧
      ∀ z ∈ F n, lo * n - θ n ≤ (z : ℝ) ∧ (z : ℝ) ≤ hi * n + θ n := by
    filter_upwards [hm, hPos] with n hn hn₀
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    refine ⟨⟨m n / e, Finset.mem_image_of_mem _ hn.1⟩, ?_⟩
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hEq : (w : ℝ) = ((w / e : ℕ) : ℝ) * e + r.val := by exact_mod_cast (hcoord hw).trans (by ring)
    have hmin : (m n : ℝ) ≤ w := Nat.cast_le.mpr (hn.2 w hw)
    have hfloor : (w : ℝ) ≤ s * n := (Nat.cast_le.mpr (mem_labelMembers.mp hw).2.1).trans
      (Nat.floor_le (mul_nonneg hs hnR.le))
    have hlow := mul_le_mul_of_nonneg_right (neg_abs_le ((m n : ℝ) / n - y)) hnR.le
    rw [sub_mul, div_mul_cancel₀ _ hnR.ne'] at hlow
    constructor
    · dsimp only [lo, θ]
      rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ heR]
      change y * n - ((n : ℝ) * q n + r.val) ≤ ((w / e : ℕ) : ℝ) * e
      change -q n * n ≤ (m n : ℝ) - y * n at hlow
      nlinarith only [hmin, hEq, hlow]
    · dsimp only [hi, θ]
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ heR]
      have hnon : 0 ≤ (n : ℝ) * q n := mul_nonneg hnR.le (abs_nonneg _)
      linarith only [hEq, hfloor, hnon, Nat.cast_nonneg (α := ℝ) r.val]
  have homit : ∀ᶠ n : ℕ in U, τ n ∉ sumFinset (fun _ : Fin h => F n) := by
    filter_upwards [hτeq, hP.omits] with n hne hn
    intro hit
    obtain ⟨f, hf, hsum⟩ := (mem_sumFinset_iff _ _).mp hit
    choose w hw hwe using fun i => Finset.mem_image.mp (hf i)
    have hword : (∑ i, w i) ∈ S n := (S n).sum_mem fun i _ => (mem_labelMembers.mp (hw i)).2.2.1
    have hEq : (∑ i, w i) = n := by
      calc
        _ = ∑ i, (e * f i + r.val) := Finset.sum_congr rfl (fun i _ => by rw [hcoord (hw i), hwe i])
        _ = n := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact hne.symm
    exact hn (hEq ▸ hword)
  have hdiam : hi - lo ≤ R := by
    have hwide := mul_le_mul_of_nonneg_right hhR (sub_nonneg.mpr hlohi)
    dsimp only [R]
    linarith only [hwide, le_max_left ((h : ℝ) * hi - 1 / e) (1 / e - (h : ℝ) * lo),
      le_max_right ((h : ℝ) * hi - 1 / e) (1 / e - (h : ℝ) * lo)]
  have hmass : Tendsto (fun n : ℕ => (h : ℝ) * (F n).card / n) U (𝓝 ((h : ℝ) * μ r / e)) := by
    apply (((hL.mass r).const_mul (h : ℝ)).div_const (e : ℝ)).congr'
    exact Eventually.of_forall fun n => by
      change (h : ℝ) * ((e : ℝ) * (L n).card / n) / e = (h : ℝ) * (F n).card / n
      rw [hcard]
      field_simp
  have hR : (h : ℝ) * μ r / e ≤ R := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have h := Shared.primeProjection U h (fun _ n => F n) (fun _ => lo) (fun _ => hi) θ τ (1 / e)
      hP.le_atTop (by omega) (fun _ => hlohi) hθ (fun _ => hsites) hτlim homit
      (fun _ => by simpa [R, Finset.sum_const, nsmul_eq_mul] using hdiam) ε hε
    apply le_of_tendsto_of_tendsto hmass tendsto_const_nhds
    exact h.mono fun _ hn => by simpa [R, Finset.sum_const, nsmul_eq_mul] using hn
  have heh : 0 ≤ (h : ℝ) / e := div_nonneg hh₀.le heR.le
  have heh₀ : 0 < (h : ℝ) / e := div_pos hh₀ heR
  apply le_of_mul_le_mul_left _ heh₀
  rw [mul_max_of_nonneg _ _ heh]
  have hFirst : ((h : ℝ) / e) * (s - 1 / (h : ℝ)) = (h : ℝ) * hi - 1 / e := by
    dsimp [hi]
    field_simp
  have hSecond : ((h : ℝ) / e) * (1 / (h : ℝ) - y) = 1 / e - (h : ℝ) * lo := by
    dsimp [lo]
    field_simp
  rw [hFirst, hSecond, div_mul_eq_mul_div]
  exact hR

end Erdos361.Row16
