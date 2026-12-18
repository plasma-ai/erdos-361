module

public import Erdos361.UpperBound.Rows.T5b.Sevenfold
public import Erdos361.Certificates.T5bSevenfold.Removed
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Removed-fiber tails of a sevenfold violation

In a fixed quotient of a sevenfold violation with input support `Q` and deficit
`δ = |Q| - β e ≤ 1`, a fiber `θ ∈ Q` eventually has the most holes (`exists_thin`). Every pair
with one label from `Q' = Q - {θ}` then has at most the total holes of `Q`, so its occupancy
is at least `P' = 2 - δ`. The words `(h - p) Q + p Q'`, `1 ≤ p ≤ h/2`, have tails from
`h · cap`, shortened by `p P' a` when `2p (1 - δ) ≥ 1` (`removed_profile_tail`, and
`sevenfold_removed_tails` with the spec's heights).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.T5b

open Shared T6 A15 Certificates Certificates.A15Powers Certificates.T5bSevenfold

/-- A fiber of the input support has the most holes at all large indices. -/
theorem exists_thin {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {x T : ℕ → ℕ} {e : ℕ}
    [NeZero e] {Q : Finset (ZMod e)} (hQ : Q.Nonempty) :
    ∃ θ ∈ Q, ∀ᶠ n : ℕ in U, ∀ α ∈ Q,
      windowHoles (S n) (x n) e (T n) α ≤ windowHoles (S n) (x n) e (T n) θ := by
  classical
  choose θ hθ hmax using fun n => Q.exists_max_image (windowHoles (S n) (x n) e (T n)) hQ
  obtain ⟨θ₀, hθ₀⟩ := exists_eventually_eq_of_finite U θ
  obtain ⟨n, hn⟩ := hθ₀.exists
  refine ⟨θ₀, hn ▸ hθ n, ?_⟩
  filter_upwards [hθ₀] with n hn α hα
  rw [← hn]
  exact hmax n α hα

/-- **Removed-fiber pair tails.** In a fixed quotient whose fiber `θ` eventually has the most
holes, the pairs with one label from `Q - {θ}` have at most the total holes of `Q`. The excess
`rate a < z` with `|Q| - 1 ≤ rate e` gives the tails of `k (Q + (Q - {θ}))` from `2kt`, shortened
by `k (2 - (|Q| - rate e)) a` when `2k (1 - (|Q| - rate e)) ≥ 1`. -/
theorem removed_core_profile_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z rate : ℝ} {e : ℕ} (he : 0 < e)
    (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    {Q : Finset (ZMod e)} (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q)
    {θ : ZMod e} (hθQ : θ ∈ Q) (hθ : ∀ᶠ n : ℕ in U, ∀ α ∈ Q,
      windowHoles (S n) (x n) e (T n) α ≤ windowHoles (S n) (x n) e (T n) θ)
    (hrank : (Q.card : ℝ) - 1 ≤ rate * e) (hviol : rate * a < z)
    {k : ℕ} (hk : 0 < k) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => Q + Q.erase θ)) :
    ProfileTail U S (1 : ZMod e) r (k * (t + t)) ∧
    (1 ≤ 2 * (k : ℝ) * (1 - ((Q.card : ℝ) - rate * e)) →
      ProfileTail U S (1 : ZMod e) r (k * (t + t - (2 - ((Q.card : ℝ) - rate * e)) * a))) := by
  classical
  let φ (n : ℕ) := x n / e
  let D (n : ℕ) := ∑ α ∈ Q, windowHoles (S n) (x n) e (T n) α
  let d : ℝ := (Q.card : ℝ) * (a / e) - z
  let q : ℝ := (Q.card : ℝ) - rate * e
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 0 < a / (e : ℝ) := div_pos hx.pos he'
  have hφ : Tendsto (fun n => (φ n : ℝ) / n) U (𝓝 (a / e)) := by
    refine (hx.tendsto.div_const (e : ℝ)).congr' ?_
    filter_upwards [hQ] with n hn
    dsimp [φ]
    rw [Nat.cast_div hn.2.1 (by exact_mod_cast he.ne')]
    ring
  have hD : Tendsto (fun n => (D n : ℝ) / n) U (𝓝 d) := by
    refine ((hφ.const_mul (Q.card : ℝ)).sub hz).congr' ?_
    filter_upwards [hQ, hx.mem] with n hn hxn
    dsimp [D, φ]
    push_cast
    rw [← hn.2.2, sum_windowHoles hxn hn.1 he hn.2.1]
    ring
  have hda : d < q * (a / e) := by
    have hmul : (e : ℝ) * (a / e) = a := mul_div_cancel₀ _ he'.ne'
    dsimp [d, q]
    nlinarith only [hviol, congrArg (fun y : ℝ => rate * y) hmul]
  have hq : q ≤ 1 := by dsimp [q]; linarith
  have hφD : ∀ᶠ n : ℕ in U, D n < φ n := by
    have hd : d < a / (e : ℝ) := hda.trans_le (by linarith [mul_le_mul_of_nonneg_right hq hp.le])
    filter_upwards [(hφ.sub hD).eventually (lt_mem_nhds (sub_pos.mpr hd)),
      hl (eventually_gt_atTop 0)] with n hn hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h := (div_lt_div_iff_of_pos_right hn').mp (sub_pos.mp hn)
    exact_mod_cast h
  have hholes : ∀ᶠ n : ℕ in U, ∀ α ∈ Q, ∀ β ∈ Q.erase θ,
      windowHoles (S n) (x n) e (T n) α + windowHoles (S n) (x n) e (T n) β ≤ D n := by
    filter_upwards [hθ] with n hn α hα β hβ
    obtain ⟨hβθ, hβQ⟩ := Finset.mem_erase.mp hβ
    by_cases hαβ : α = β
    · subst hαβ
      calc _ ≤ windowHoles (S n) (x n) e (T n) α + windowHoles (S n) (x n) e (T n) θ :=
            Nat.add_le_add_left (hn α hα) _
        _ = ∑ γ ∈ {α, θ}, windowHoles (S n) (x n) e (T n) γ := (Finset.sum_pair hβθ).symm
        _ ≤ D n := Finset.sum_le_sum_of_subset (Finset.insert_subset hα
            (Finset.singleton_subset_iff.mpr hθQ))
    · calc _ = ∑ γ ∈ {α, β}, windowHoles (S n) (x n) e (T n) γ := (Finset.sum_pair hαβ).symm
        _ ≤ D n := Finset.sum_le_sum_of_subset (Finset.insert_subset hα
            (Finset.singleton_subset_iff.mpr hβQ))
  have hen : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have h1n : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  constructor
  · intro ε hε
    have hlim := (((hT.add hT).add hen).const_mul (k : ℝ))
    simp only [add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)), hQ, hx.mem, hφD,
      hholes, hl (eventually_gt_atTop 0)] with n hlimₙ hn hxn hdₙ hhn hn₀ z hz hz'
    simp only [one_mul] at hz
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hcut : (k : ℝ) * ((T n : ℝ) + T n + e) / n < k * (t + t) + ε := by
      simpa only [mul_div_assoc, add_div] using hlimₙ
    have hcut' := (div_lt_iff₀ hn').mp hcut
    exact repeated_core_tail hxn he hn.2.1 hk (fun α hα β hβ => (hhn α hα β hβ).trans_lt hdₙ)
      hr z hz (by exact_mod_cast hcut'.le.trans hz')
  · intro hwidth ε hε
    have hfit : 0 < (2 * (k : ℝ)) * (a / e - d) - a / e := by
      have hcompare := mul_lt_mul_of_pos_left (sub_lt_sub_left hda (a / (e : ℝ)))
        (by positivity : 0 < 2 * (k : ℝ))
      have hlower := mul_le_mul_of_nonneg_right hwidth hp.le
      nlinarith only [hcompare, hlower]
    have hfitlim := (((hφ.sub hD).sub h1n).const_mul (2 * (k : ℝ))).sub hφ
    simp only [sub_zero] at hfitlim
    have hcover : ∀ᶠ n : ℕ in U, φ n ≤ k * (2 * (φ n - D n - 1)) + 1 := by
      filter_upwards [hfitlim.eventually (lt_mem_nhds hfit), hφD, hl (eventually_gt_atTop 0)]
        with n hn hDn hn₀
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
      have hsub : (1 : ℕ) ≤ φ n - D n := by omega
      have hcast : ((φ n - D n - 1 : ℕ) : ℝ) = (φ n : ℝ) - D n - 1 := by
        rw [Nat.cast_sub hsub, Nat.cast_sub hDn.le, Nat.cast_one]
      have hpos : (φ n : ℝ) / n < (2 * (k : ℝ)) * (((φ n - D n - 1 : ℕ) : ℝ) / n) := by
        rw [hcast, sub_div, sub_div]
        exact sub_pos.mp hn
      apply Nat.le_trans _ (Nat.le_succ _)
      exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp (by
        simpa only [← mul_div_assoc, mul_comm (2 : ℝ) (k : ℝ), mul_assoc] using hpos :
          (φ n : ℝ) / n < ((k : ℝ) * (2 * ((φ n - D n - 1 : ℕ) : ℝ))) / n)).le
    have hend₀ := ((hT.add hT).sub (hx.tendsto.const_mul 2)).add
      ((hD.const_mul (e : ℝ)).add (hen.const_mul 2))
    have hend := hend₀.const_mul (k : ℝ)
    simp only [mul_zero, add_zero] at hend
    have hbound : (k : ℝ) * (t + t - 2 * a + (e : ℝ) * d) <
        (k : ℝ) * (t + t - (2 - q) * a) + ε := by
      have heq : (e : ℝ) * (a / e) = a := mul_div_cancel₀ _ he'.ne'
      have hmul := mul_lt_mul_of_pos_left hda he'
      rw [mul_left_comm (e : ℝ) q, heq] at hmul
      linarith only [mul_lt_mul_of_pos_left (show t + t - 2 * a + (e : ℝ) * d <
        t + t - (2 - q) * a by linarith only [hmul]) hk', hε]
    filter_upwards [hend.eventually (gt_mem_nhds hbound), hQ, hx.mem, hφD, hcover, hholes,
      hl (eventually_gt_atTop 0)] with n hlimₙ hn hxn hdₙ hcov hhn hn₀ z hz hz'
    simp only [one_mul] at hz
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hnorm : (k : ℝ) * ((T n : ℝ) + T n - 2 * x n + e * ((D n : ℝ) + 2)) / n <
        (k : ℝ) * (t + t - (2 - q) * a) + ε := by
      convert hlimₙ using 1
      ring
    have hcut := (div_lt_iff₀ hn').mp hnorm
    exact repeated_core_shortened_tail hxn he hn.2.1 hdₙ hcov hhn hr z hz
      (by exact_mod_cast hcut.le.trans hz')

private theorem sumFinset_constant {d : ℕ} (Q : Finset (ZMod d)) (k : ℕ) :
    sumFinset (fun _ : Fin k => Q) = k • Q := by
  induction k with
  | zero => rfl
  | succ k hk =>
    change sumFinset (fun _ : Fin k => Q) + Q = (k + 1) • Q
    rw [hk, add_nsmul, one_nsmul]

private theorem profileTail_add_input {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {d : ℕ} {Q : Finset (ZMod d)} {r q : ZMod d} {H t c : ℝ}
    (hQ : ∀ᶠ n : ℕ in U, d ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod d) = Q)
    (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (ht : t ≤ c) (hH : 0 ≤ H)
    (hq : q ∈ Q) (hr : ProfileTail U S (1 : ZMod d) r H) :
    ProfileTail U S (1 : ZMod d) (r + q) (H + c) := by
  classical
  intro ε hε
  have he : 0 < ε / 2 := by linarith
  have hc : t < c + ε / 2 := by linarith
  filter_upwards [hr (ε / 2) he, hQ, hT.eventually (gt_mem_nhds hc),
    hl (eventually_gt_atTop 0)] with n htail hQn hTn hn z hz hz'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqm : q ∈ (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod d) :=
    hQn.2 ▸ hq
  obtain ⟨q', hq', hqeq⟩ := Finset.mem_image.mp hqm
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq'
  obtain ⟨hwT, hwS⟩ := Finset.mem_filter.mp hw
  have hwT' : (w : ℝ) ≤ T n := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hwT))
  have hwq : (w : ZMod d) = q := by rwa [ZMod.cast_natCast hQn.1 w] at hqeq
  have hwlim := hwT'.trans_lt ((div_lt_iff₀ hn').mp hTn)
  have hnonneg : 0 ≤ (H + ε / 2) * (n : ℝ) :=
    mul_nonneg (by linarith only [hH, hε]) hn'.le
  have hwle' : (w : ℝ) ≤ z := by nlinarith only [hwlim, hz', hnonneg]
  have hwle : w ≤ z := by exact_mod_cast hwle'
  have hrest : z - w ∈ S n := by
    apply htail
    · rw [one_mul, Nat.cast_sub hwle, hwq]
      simpa only [one_mul, add_sub_cancel_right] using congrArg (· - q) hz
    · rw [Nat.cast_sub hwle]
      nlinarith only [hwlim, hz', hnonneg]
  simpa [Nat.sub_add_cancel hwle] using (S n).add_mem hrest hwS

/-- Adding `m` inputs to a word with a tail raises its height by `m c`. -/
private theorem profileTail_add_inputs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {d : ℕ} {Q A : Finset (ZMod d)} {t c : ℝ}
    (hQ : ∀ᶠ n : ℕ in U, d ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod d) = Q)
    (hl : (U : Filter ℕ) ≤ atTop) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (ht : t ≤ c)
    (hc : 0 ≤ c) {H : ℝ} (hH : 0 ≤ H) (hA : ∀ r ∈ A, ProfileTail U S (1 : ZMod d) r H) :
    ∀ (m : ℕ) (r : ZMod d), r ∈ A + m • Q → ProfileTail U S (1 : ZMod d) r (H + m * c)
  | 0, r, hr => by
    rw [zero_nsmul, add_zero] at hr
    simpa using hA r hr
  | m + 1, r, hr => by
    rw [succ_nsmul, ← add_assoc] at hr
    obtain ⟨r', hr', q, hq, rfl⟩ := Finset.mem_add.mp hr
    have h := profileTail_add_input hQ hl hT ht
      (add_nonneg hH (mul_nonneg (Nat.cast_nonneg m) hc)) hq
      (profileTail_add_inputs hQ hl hT ht hc hH hA m r' hr')
    push_cast
    simpa only [add_mul, one_mul, add_assoc] using h

/-- **Tails of the reduced words.** With `θ` eventually holding the most holes, every label of
`(h - p) Q + p (Q - {θ})`, `1 ≤ p ≤ h/2`, has a tail from `h · cap`, shortened by
`p (2 - (|Q| - rate e)) a` when `2p (1 - (|Q| - rate e)) ≥ 1`. -/
theorem removed_profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z rate cap saving : ℝ} {e h p : ℕ} {Q : Finset (ZMod e)} {θ : ZMod e}
    (he : 0 < e) (hp : 0 < p) (hph : 2 * p ≤ h) (hx : IsActualPeriod U S x a)
    (hl : (U : Filter ℕ) ≤ atTop) (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q)
    (hθQ : θ ∈ Q) (hθ : ∀ᶠ n : ℕ in U, ∀ α ∈ Q,
      windowHoles (S n) (x n) e (T n) α ≤ windowHoles (S n) (x n) e (T n) θ)
    (hrank : (Q.card : ℝ) - 1 ≤ rate * e) (hviol : rate * a < z) (ht : t ≤ cap)
    (hcap : 0 ≤ cap) (hbase : 0 ≤ 2 * cap - saving * a)
    (hsave : saving = 0 ∨ (saving = 2 - ((Q.card : ℝ) - rate * e) ∧
      1 ≤ 2 * (p : ℝ) * (1 - ((Q.card : ℝ) - rate * e))))
    {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin (h - p) => Q) +
      sumFinset (fun _ : Fin p => Q.erase θ)) :
    ProfileTail U S (1 : ZMod e) r ((h : ℝ) * cap - (p : ℝ) * saving * a) := by
  have hpair {y : ZMod e} (hy : y ∈ sumFinset (fun _ : Fin p => Q + Q.erase θ)) :
      ProfileTail U S (1 : ZMod e) y ((p : ℝ) * (2 * cap - saving * a)) := by
    have htails := removed_core_profile_tails he hx hl hT hz hQ hθQ hθ hrank hviol hp hy
    have ht' : t + t ≤ 2 * cap := by linarith only [ht]
    rcases hsave with hsave | ⟨hsave, hfits⟩
    · rw [hsave, zero_mul, sub_zero]
      exact ProfileTail.transport htails.1 (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg p))
        fun _ hw => hw
    · refine ProfileTail.transport (htails.2 hfits) ?_ fun _ hw => hw
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
      rw [hsave]
      linarith only [ht]
  have hsplit : sumFinset (fun _ : Fin (h - p) => Q) + sumFinset (fun _ : Fin p => Q.erase θ) =
      sumFinset (fun _ : Fin p => Q + Q.erase θ) + (h - 2 * p) • Q := by
    rw [sumFinset_constant, sumFinset_constant, sumFinset_constant,
      show h - p = p + (h - 2 * p) by omega, add_nsmul, nsmul_add]
    abel
  rw [hsplit] at hr
  have h := profileTail_add_inputs (hQ.mono fun _ hn => hn.2) hl hT ht hcap
    (mul_nonneg (Nat.cast_nonneg p) hbase) (fun y hy => hpair hy) (h - 2 * p) r hr
  refine ProfileTail.transport h ?_ fun _ hw => hw
  rw [Nat.cast_sub hph]
  push_cast
  linarith only

/-- The occupancy `2 - (j - β e)` when the deficit is at most one. -/
theorem Spec.removedPair_val {G : Spec} (hden : 0 < G.rateDen) {e j : ℕ}
    (hnear : G.near e j = true) :
    ((G.removedPair e j).val : ℝ) = 2 - ((j : ℝ) - (G.rateNum / G.rateDen : ℝ) * e) := by
  have hle : G.rateDen * j ≤ 2 * G.rateDen + G.rateNum * e := by
    have := Nat.le_of_ble_eq_true hnear
    omega
  have hden' : (G.rateDen : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  rw [Spec.removedPair, NQ.val_ofFrac _ hden]
  push_cast [Nat.cast_sub hle]
  field_simp
  ring

/-- The removed heights: shortened by `p P' low` when `p (2P' - 2) ≥ 1`. -/
theorem Spec.removedHeight_val (G : Spec) (e j h p : ℕ) :
    ((G.removedHeight e j h p).val : ℝ) =
      if NQ.le (NQ.ofNat 1) (NQ.nsmul p
          (NQ.tsub (NQ.nsmul 2 (G.removedPair e j)) (NQ.ofNat 2))) = true
      then max (h * (G.cap.val : ℝ) - p * ((G.removedPair e j).val * G.low.val)) 0
      else h * (G.cap.val : ℝ) := by
  unfold Spec.removedHeight
  split_ifs <;> simp [NQ.val_tsub, NQ.val_nsmul, NQ.val_mul, Rat.cast_max]

/-- The tails of the reduced words `(h - p) Q + p (Q - {θ})` from the spec's removed heights. -/
def RemovedTails (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (G : Spec) (e : ℕ)
    (Q : Finset (ZMod e)) (θ : ZMod e) : Prop :=
  ∀ h p, 0 < p → 2 * p ≤ h → ∀ r ∈ sumFinset (fun _ : Fin (h - p) => Q) +
      sumFinset (fun _ : Fin p => Q.erase θ),
    ProfileTail U S (1 : ZMod e) r (G.removedHeight e Q.card h p).val

/-- **Reduced tails of a sevenfold violation.** With deficit at most one, `low ≤ a ≤ cap` and
`θ` eventually holding the most holes, the reduced words have tails from the removed heights. -/
theorem sevenfold_removed_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z : ℝ} {G : Spec} {e : ℕ} {Q : Finset (ZMod e)} {θ : ZMod e}
    (he : 0 < e) (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q)
    (hθQ : θ ∈ Q) (hθ : ∀ᶠ n : ℕ in U, ∀ α ∈ Q,
      windowHoles (S n) (x n) e (T n) α ≤ windowHoles (S n) (x n) e (T n) θ)
    (hden : 0 < G.rateDen) (hnear : G.near e Q.card = true)
    (hrank : G.rateNum * e < G.rateDen * Q.card) (hviol : (G.rateNum / G.rateDen : ℝ) * a < z)
    (ht : t ≤ G.cap.val) (ha₀ : G.low.val ≤ a) (ha₁ : a ≤ G.cap.val) :
    RemovedTails U S G e Q θ := by
  intro h p hp hph r hr
  let β : ℝ := G.rateNum / G.rateDen
  let q : ℝ := (G.removedPair e Q.card).val
  let cap : ℝ := G.cap.val
  have hden' : (0 : ℝ) < G.rateDen := by exact_mod_cast hden
  have hqval : q = 2 - ((Q.card : ℝ) - β * e) := Spec.removedPair_val hden hnear
  have hnear' : (Q.card : ℝ) - 1 ≤ β * e := by
    have h := Nat.le_of_ble_eq_true hnear
    have hR : ((G.rateDen * Q.card : ℕ) : ℝ) ≤ ((G.rateDen + G.rateNum * e : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    have hβ : β * e * G.rateDen = G.rateNum * e := by
      dsimp [β]
      field_simp
    nlinarith
  have hrank' : β * e < Q.card := by
    have hR : ((G.rateNum * e : ℕ) : ℝ) < ((G.rateDen * Q.card : ℕ) : ℝ) := by exact_mod_cast hrank
    push_cast at hR
    have hβ : β * e * G.rateDen = G.rateNum * e := by
      dsimp [β]
      field_simp
    nlinarith
  have hq₁ : 1 ≤ q := by linarith only [hqval, hnear']
  have hq₂ : q ≤ 2 := by linarith only [hqval, hrank']
  have hcap : (0 : ℝ) ≤ cap := by dsimp only [cap]; exact_mod_cast NQ.val_nonneg G.cap
  have hbase : 0 ≤ 2 * cap - q * a := by
    have hm := mul_le_mul_of_nonneg_right hq₂ hx.pos.le
    dsimp [cap]
    linarith only [hm, ha₁]
  have hH := Spec.removedHeight_val G e Q.card h p
  by_cases htest : NQ.le (NQ.ofNat 1) (NQ.nsmul p
      (NQ.tsub (NQ.nsmul 2 (G.removedPair e Q.card)) (NQ.ofNat 2))) = true
  · have htest' := (NQ.le_iff _ _).mp htest
    have hnum : 1 ≤ (p : ℝ) * max (2 * q - 2) 0 := by
      simpa [q, NQ.val_ofNat, NQ.val_nsmul, NQ.val_tsub, Rat.cast_max] using
        (show ((NQ.ofNat 1).val : ℝ) ≤
          (NQ.nsmul p (NQ.tsub (NQ.nsmul 2 (G.removedPair e Q.card)) (NQ.ofNat 2))).val from by
            exact_mod_cast htest')
    rw [max_eq_left (by linarith only [hq₁])] at hnum
    have hfit : 1 ≤ 2 * (p : ℝ) * (1 - ((Q.card : ℝ) - β * e)) := by
      nlinarith only [hnum, hqval]
    have htail := removed_profile_tail he hp hph hx hl hT hz hQ hθQ hθ hnear' hviol ht hcap hbase
      (Or.inr ⟨hqval, hfit⟩) hr
    refine ProfileTail.transport htail ?_ fun _ hw => hw
    rw [hH, ite_eq_left htest]
    apply le_max_of_le_left
    have hnonneg : 0 ≤ (p : ℝ) * q := mul_nonneg (Nat.cast_nonneg p) (by linarith only [hq₁])
    change (h : ℝ) * cap - (p : ℝ) * q * a ≤ h * cap - (p : ℝ) * (q * G.low.val)
    nlinarith only [mul_le_mul_of_nonneg_left ha₀ hnonneg]
  · have hbase' : 0 ≤ 2 * cap - (0 : ℝ) * a := by linarith only [hcap]
    have htail := removed_profile_tail he hp hph hx hl hT hz hQ hθQ hθ hnear' hviol ht hcap hbase'
      (Or.inl rfl) hr
    refine ProfileTail.transport htail ?_ fun _ hw => hw
    rw [hH, ite_eq_right htest]
    change (h : ℝ) * cap - (p : ℝ) * 0 * a ≤ h * cap
    linarith only

end Erdos361.T5b
