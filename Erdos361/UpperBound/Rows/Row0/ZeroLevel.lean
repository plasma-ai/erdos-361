module

public import Erdos361.UpperBound.Rows.Row0.SmallConductors
import Erdos361.UpperBound.Rows.Row0.HallLevInterval
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The zero line of a planar model

The zero line of a planar model at the row-zero cutoff contains `0` and the minimum. Either its
doubling is large, or Freiman's `3k - 4` theorem and the threefold Lev interval make every
multiple of its difference step from twice its normalized holes a sum of its elements. That
ray cannot reach the target, so the step does not divide `60060`, and its ceiling bounds the
holes from below.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

/-- **The zero line of small doubling.** Let `Z` contain `0` and a positive `x`, with
`|Z + Z| + 4 ≤ 3 |Z|`. Put `d = gcd Z`, `d L = max Z` and `G = L + 1 - |Z|` holes. Then
`G + 2 |Z| ≤ |Z + Z| + 1`, and every multiple of `d` from `2 d G` on is a sum of elements of
`Z`. If no element of `Z` lies strictly between `0` and `x`, then `x ≤ d (G + 1)`. -/
theorem zeroLine_ray {Z : Finset ℕ} {x : ℕ} (hzero : 0 ∈ Z) (hx : x ∈ Z) (hxpos : 0 < x)
    (hsmall : (Z + Z).card + 4 ≤ 3 * Z.card) :
    0 < Z.gcd id ∧ Z.gcd id ∣ x ∧ Z.gcd id * (Z.sup id / Z.gcd id) ∈ Z ∧
      Z.card ≤ Z.sup id / Z.gcd id + 1 ∧
      (Z.sup id / Z.gcd id + 1 - Z.card) + 2 * Z.card ≤ (Z + Z).card + 1 ∧
      (∀ S : AddSubmonoid ℕ, (∀ z ∈ Z, z ∈ S) → ∀ t : ℕ, Z.gcd id ∣ t →
        2 * Z.gcd id * (Z.sup id / Z.gcd id + 1 - Z.card) ≤ t → t ∈ S) ∧
      ((∀ z ∈ Z, z = 0 ∨ x ≤ z) → x ≤ Z.gcd id * (Z.sup id / Z.gcd id + 1 - Z.card + 1)) := by
  classical
  set d := Z.gcd id with hd_def
  set M := Z.sup id with hM_def
  set L := M / d with hL_def
  have hne : Z.Nonempty := ⟨0, hzero⟩
  obtain ⟨m, hm, hmM⟩ := Finset.exists_mem_eq_sup Z hne id
  have hMmem : M ∈ Z := by rw [hM_def, hmM]; exact hm
  have hle (z : ℕ) (hz : z ∈ Z) : z ≤ M := Finset.le_sup (f := id) hz
  have hd : 0 < d := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨x, hx, hxpos.ne'⟩)
  have hdvd (z : ℕ) (hz : z ∈ Z) : d ∣ z := Finset.gcd_dvd (f := id) hz
  have hexact (z : ℕ) (hz : z ∈ Z) : d * (z / d) = z := Nat.mul_div_cancel' (hdvd z hz)
  have hdL : d * L = M := hexact M hMmem
  let Z' := Z.image (· / d)
  have hZ'card : Z'.card = Z.card := by
    apply Finset.card_image_of_injOn
    intro y hy w hw hyw
    calc
      y = d * (y / d) := (hexact y hy).symm
      _ = d * (w / d) := congrArg (d * ·) hyw
      _ = w := hexact w hw
  have hZ'zero : 0 ∈ Z' := Finset.mem_image.mpr ⟨0, hzero, Nat.zero_div d⟩
  have hZ'top : L ∈ Z' := Finset.mem_image.mpr ⟨M, hMmem, rfl⟩
  have hZ'bound : Z' ⊆ Finset.Icc 0 L := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (hle w hw)⟩
  have hZ'gcd : Z'.gcd id = 1 :=
    (Finset.gcd_image (f := id) Z).trans (Finset.gcd_div_id_eq_one hx hxpos.ne')
  have hZ'mem (y : ℕ) (hy : y ∈ Z') : d * y ∈ Z := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    rw [hexact w hw]
    exact hw
  have hsum : (Z' + Z').card ≤ (Z + Z).card := by
    refine Finset.card_le_card_of_injOn (d * ·) ?_ ?_
    · intro w hw
      obtain ⟨y, hy, v, hv, rfl⟩ := Finset.mem_add.mp hw
      exact Finset.mem_add.mpr ⟨d * y, hZ'mem y hy, d * v, hZ'mem v hv, by ring⟩
    · intro y _ w _ hyw
      exact Nat.eq_of_mul_eq_mul_left hd hyw
  have hthree : 3 ≤ (Z + Z).card := by
    have hsub : ({0, x, x + x} : Finset ℕ) ⊆ Z + Z := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Finset.add_mem_add hzero hzero
      · simpa using Finset.add_mem_add hzero hx
      · exact Finset.add_mem_add hx hx
    have h3 : ({0, x, x + x} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    exact h3 ▸ Finset.card_le_card hsub
  have hk : 3 ≤ Z'.card := by omega
  have hsmall' : (Z' + Z').card + 4 ≤ 3 * Z'.card := by omega
  have hfreiman := Shared.freiman3k4 Z' L hZ'zero hZ'top hZ'bound hZ'gcd hk
  have hlength := length_le_of_small_doubling hZ'zero hZ'top hZ'bound hZ'gcd hk hsmall'
  have hpack : Z'.card ≤ L + 1 := by simpa using Finset.card_le_card hZ'bound
  rw [hZ'card] at hfreiman hlength hpack hk
  have hkL : Z.card + L ≤ (Z + Z).card := by
    rw [min_def] at hfreiman
    split at hfreiman <;> omega
  have hxM : x ≤ M := hle x hx
  obtain ⟨x', hx'⟩ := hdvd x hx
  have hx'pos : 0 < x' := by
    rcases Nat.eq_zero_or_pos x' with h | h
    · rw [h, Nat.mul_zero] at hx'
      omega
    · exact h
  have hx'L : x' ≤ L := by
    have : d * x' ≤ d * L := by rw [← hx', hdL]; exact hxM
    exact Nat.le_of_mul_le_mul_left this hd
  refine ⟨hd, hdvd x hx, hdL ▸ hMmem, hpack, by omega, ?_, ?_⟩
  · intro S hS t ht htG
    obtain ⟨t'', rfl⟩ := ht
    have ht'' : 2 * (L + 1 - Z.card) ≤ t'' := by
      have : d * (2 * (L + 1 - Z.card)) ≤ d * t'' := by
        calc
          d * (2 * (L + 1 - Z.card)) = 2 * d * (L + 1 - Z.card) := by ring
          _ ≤ d * t'' := htG
      exact Nat.le_of_mul_le_mul_left this hd
    obtain ⟨G, hG⟩ : ∃ G, G = L + 1 - Z.card := ⟨_, rfl⟩
    rw [← hG] at ht''
    obtain ⟨r, hr⟩ : ∃ r, r = (t'' - 2 * G) % x' := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = (t'' - 2 * G) / x' := ⟨_, rfl⟩
    have hdiv := Nat.mod_add_div (t'' - 2 * G) x'
    rw [← hr, ← hj] at hdiv
    have hmod : r < x' := hr ▸ Nat.mod_lt _ hx'pos
    have hsplit : t'' = (2 * G + r) + j * x' := by
      rw [Nat.mul_comm j x']
      omega
    have hrep : Reciprocal.HasRepeatedSum Z' 3 (2 * G + r) :=
      threefold_interval_of_small_doubling hZ'zero hZ'top hZ'bound hZ'gcd (by rw [hZ'card]; omega)
        (by rw [hZ'card]; omega) (by rw [hZ'card]; omega) (by rw [hZ'card]; omega)
    obtain ⟨xs, -, hxs, hxsum⟩ := hrep
    have ht₀ : d * (2 * G + r) ∈ S := by
      have hmap : d * xs.sum = (xs.map (d * ·)).sum := by
        simpa using (List.sum_map_mul_left (l := xs) (f := id) (r := d)).symm
      rw [← hxsum, hmap]
      refine AddSubmonoid.list_sum_mem _ fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact hS _ (hZ'mem w (hxs w hw))
    have hjx : j * x ∈ S := by
      simpa using AddSubmonoid.nsmul_mem S (hS x hx) j
    have heq : d * t'' = d * (2 * G + r) + j * x := by rw [hsplit, hx']; ring
    rw [heq]
    exact S.add_mem ht₀ hjx
  · intro hgap
    have hsub : Z' ⊆ insert 0 (Finset.Icc x' L) := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      rcases hgap w hw with h | h
      · simp [h]
      · refine Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right (hle w hw)⟩)
        have : x' = x / d := by rw [hx', Nat.mul_div_cancel_left _ hd]
        rw [this]
        exact Nat.div_le_div_right h
    have hcard := Finset.card_le_card hsub
    rw [hZ'card] at hcard
    have hins := Finset.card_insert_le 0 (Finset.Icc x' L)
    simp only [Nat.card_Icc] at hins
    rw [hx']
    exact Nat.mul_le_mul_left d (by omega)

/-- **The zero-line defect.** Along `U`, let `A n` be the zero line of a planar model: members
of `S n` up to the cutoff `⌊7 n / 30⌋`, containing `0` and the least positive member `x n`, with
`|A n| / n → u`, `|A n + A n| / n → D` and `7/30 ≤ (K + 1) a`. Under strict excess either the
zero line has large doubling eventually, and then `u ≤ D - 2 u`, or it has normalized holes
`g ≤ D - 2 u`, and its difference step `d` gives the host, scale and ceiling rows at a step
`d < 32` that need not divide the target, or the host and growth rows from step `32` on. -/
theorem zeroLevel_defect {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) {A : ℕ → Finset ℕ} {x : ℕ → ℕ} {u D K : ℝ}
    (hA : ∀ᶠ n in U, 0 ∈ A n ∧ x n ∈ A n ∧ 0 < x n ∧
      ∀ z ∈ A n, z ∈ S n ∧ z ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧ (z = 0 ∨ x n ≤ z))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hu : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 u))
    (hD : Tendsto (fun n => ((A n + A n).card : ℝ) / n) U (𝓝 D))
    (hK : 7 / 30 ≤ (K + 1) * a) :
    ((∀ᶠ n in U, 3 * (A n).card ≤ (A n + A n).card + 3) ∧ u ≤ D - 2 * u) ∨
      ∃ g : ℝ, 0 ≤ g ∧ g ≤ D - 2 * u ∧
        ((∃ d ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ),
            u + g ≤ 7 / (30 * d) ∧ 7 / (30 * ((K + 1) * d)) ≤ g ∧
            ((Certificates.Row0Planes.rayCeiling d).val : ℝ) / (2 * d) ≤ g) ∨
          (u + g ≤ 7 / (30 * 32) ∧ u ≤ K * g)) := by
  classical
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
  have hEle (n : ℕ) : (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) ≤ 7 / 30 * n := Nat.floor_le (by positivity)
  have hE2 (n : ℕ) : 2 * ⌊(7 / 30 : ℝ) * n⌋₊ ≤ n := by
    have : ((2 * ⌊(7 / 30 : ℝ) * n⌋₊ : ℕ) : ℝ) ≤ n := by push_cast; linarith [hEle n]
    exact_mod_cast this
  have ha : 0 ≤ a := ge_of_tendsto hx (Eventually.of_forall fun n => by positivity)
  have hu₀ : 0 ≤ u := ge_of_tendsto hu (Eventually.of_forall fun n => by positivity)
  have hK₁ : 0 < K + 1 := by
    by_contra h
    push Not at h
    nlinarith
  by_cases hlarge : ∀ᶠ n in U, 3 * (A n).card ≤ (A n + A n).card + 3
  · refine Or.inl ⟨hlarge, ?_⟩
    have hle : 3 * u ≤ D + 3 * 0 := by
      have h₁ : Tendsto (fun n => ((3 * (A n).card : ℕ) : ℝ) / n) U (𝓝 (3 * u)) :=
        (hu.const_mul 3).congr fun n => by push_cast; ring
      have h₂ : Tendsto (fun n => (((A n + A n).card + 3 : ℕ) : ℝ) / n) U (𝓝 (D + 3 * 0)) :=
        (hD.add (hinv.const_mul 3)).congr fun n => by push_cast; ring
      refine le_of_tendsto_of_tendsto h₁ h₂ ?_
      filter_upwards [hlarge] with n hn
      have hcast : ((3 * (A n).card : ℕ) : ℝ) ≤ ((A n + A n).card + 3 : ℕ) := by exact_mod_cast hn
      exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
    linarith
  right
  have hsmall : ∀ᶠ n in U, (A n + A n).card + 4 ≤ 3 * (A n).card :=
    (Ultrafilter.eventually_not.mpr hlarge).mono fun n h => by omega
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ → ℕ, dd = fun n => (A n).gcd id := ⟨_, rfl⟩
  obtain ⟨LL, hLL⟩ : ∃ LL : ℕ → ℕ, LL = fun n => (A n).sup id / dd n := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, G = fun n => LL n + 1 - (A n).card := ⟨_, rfl⟩
  have hfacts : ∀ᶠ n in U, 0 < dd n ∧ dd n * LL n ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧
      G n + (A n).card = LL n + 1 ∧ G n ≤ LL n ∧ G n + 2 * (A n).card ≤ (A n + A n).card + 1 ∧
      (∀ t, dd n ∣ t → 2 * dd n * G n ≤ t → t ∈ S n) ∧ x n ≤ dd n * (G n + 1) := by
    filter_upwards [hA, hsmall] with n ⟨h0, hxA, hxpos, hmem⟩ hn
    obtain ⟨hd, -, htop, hcard, hvac, hray, hgap⟩ := zeroLine_ray h0 hxA hxpos hn
    have hone : 1 ≤ (A n).card := Finset.card_pos.mpr ⟨0, h0⟩
    subst hG hLL hdd
    dsimp only
    exact ⟨hd, (hmem _ htop).2.1, by omega, by omega, by omega,
      hray (S n) fun z hz => (hmem z hz).1, hgap fun z hz => (hmem z hz).2.2⟩
  obtain ⟨g, hg₀, -, hg⟩ := Shared.boundedTendsto U (fun n => (G n : ℝ) / n) 0 2 (by
    filter_upwards [hfacts, hpos] with n ⟨hd, htop, _, hGL, _⟩ hn
    have hLd : LL n ≤ dd n * LL n := Nat.le_mul_of_pos_left _ hd
    have hGn : ((G n : ℕ) : ℝ) ≤ 2 * n := by
      have : G n ≤ 2 * n := by have := hE2 n; omega
      exact_mod_cast this
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by positivity, (div_le_iff₀ hn').mpr hGn⟩)
  have hvac : g + 2 * u ≤ D + 0 := by
    have h₁ : Tendsto (fun n => ((G n + 2 * (A n).card : ℕ) : ℝ) / n) U (𝓝 (g + 2 * u)) :=
      (hg.add (hu.const_mul 2)).congr fun n => by push_cast; ring
    have h₂ : Tendsto (fun n => (((A n + A n).card + 1 : ℕ) : ℝ) / n) U (𝓝 (D + 0)) :=
      (hD.add hinv).congr fun n => by push_cast; ring
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [hfacts] with n ⟨_, _, _, _, hv, _⟩
    have hcast : ((G n + 2 * (A n).card : ℕ) : ℝ) ≤ ((A n + A n).card + 1 : ℕ) := by
      exact_mod_cast hv
    exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
  refine ⟨g, hg₀, by linarith, ?_⟩
  by_cases hbd : ∃ N, ∀ᶠ n in U, dd n ≤ N
  · obtain ⟨N, hN⟩ := hbd
    obtain ⟨d, -, hdc⟩ := Shared.boundedEventuallyConst U dd N hN
    have hfd : ∀ᶠ n in U, 0 < d ∧ d * LL n ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧
        G n + (A n).card = LL n + 1 ∧ G n ≤ LL n ∧
        (∀ t, d ∣ t → 2 * d * G n ≤ t → t ∈ S n) ∧ x n ≤ d * (G n + 1) := by
      filter_upwards [hfacts, hdc] with n ⟨h1, h2, h3, h4, _, h6, h7⟩ hn
      rw [hn] at h1 h2 h6 h7
      exact ⟨h1, h2, h3, h4, h6, h7⟩
    obtain ⟨n₀, hd₀, -⟩ := hfd.exists
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
    have hhost : (d : ℝ) * (u + g) ≤ 7 / 30 + d * 0 := by
      have h₁ : Tendsto (fun n => (d : ℝ) * (((A n).card : ℝ) / n + (G n : ℝ) / n)) U
          (𝓝 (d * (u + g))) := (hu.add hg).const_mul (d : ℝ)
      refine le_of_tendsto_of_tendsto h₁ (tendsto_const_nhds.add (hinv.const_mul (d : ℝ))) ?_
      filter_upwards [hfd] with n ⟨_, htop, hGeq, _⟩
      have hcast : ((d * ((A n).card + G n) : ℕ) : ℝ) ≤ ((⌊(7 / 30 : ℝ) * n⌋₊ + d : ℕ) : ℝ) := by
        have : d * ((A n).card + G n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊ + d := by
          rw [Nat.add_comm, hGeq, Nat.mul_add, Nat.mul_one]
          omega
        exact_mod_cast this
      push_cast at hcast
      have hEn : (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) / n ≤ 7 / 30 :=
        div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (by linarith [hEle n])
      calc
        (d : ℝ) * (((A n).card : ℝ) / n + (G n : ℝ) / n) = (d * ((A n).card + G n)) / n := by ring
        _ ≤ (⌊(7 / 30 : ℝ) * n⌋₊ + d) / n := div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
        _ = (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) / n + d * (1 / n) := by ring
        _ ≤ 7 / 30 + d * (1 / n) := by linarith
    have hgap : a ≤ d * g + d * 0 := by
      refine le_of_tendsto_of_tendsto hx
        (((hg.const_mul (d : ℝ)).add (hinv.const_mul (d : ℝ)))) ?_
      filter_upwards [hfd] with n ⟨_, _, _, _, _, hxd⟩
      have hcast : ((x n : ℕ) : ℝ) ≤ ((d * (G n + 1) : ℕ) : ℝ) := by exact_mod_cast hxd
      push_cast at hcast
      calc
        (x n : ℝ) / n ≤ (d * (G n + 1)) / n := div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
        _ = d * ((G n : ℝ) / n) + d * (1 / n) := by ring
    have hhost' : u + g ≤ 7 / (30 * d) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hnd : ¬ d ∣ 60060 := by
      intro hdv
      obtain ⟨n, ⟨-, htop, -, hGL, hray, -⟩, h60, hom⟩ := (hfd.and (hdiv.and hP.omits)).exists
      apply hom
      refine hray n (hdv.trans h60) ?_
      have h1 : d * G n ≤ d * LL n := Nat.mul_le_mul_left d hGL
      have h2 := hE2 n
      calc
        2 * d * G n = 2 * (d * G n) := by ring
        _ ≤ n := by omega
    rcases lt_or_ge d 32 with hd32 | hd32
    · have hmem : d ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ) := by
        have key : ∀ d < 32, 0 < d → ¬ d ∣ 60060 →
            d ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ) := by
          decide
        exact key d hd32 hd₀ hnd
      refine Or.inl ⟨d, hmem, hhost', ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hgap hK₁.le]
      · by_contra hlt
        push Not at hlt
        have hδ : 2 * d * g ≤ ((Certificates.Row0Planes.rayCeiling d).val : ℝ) := by
          rw [lt_div_iff₀ (by positivity)] at hlt
          linarith
        refine absurd (rayCeiling_le hP hdiv hmem hδ
          (θ := fun n => 2 * d * (G n : ℝ) - 2 * d * g * n) ?_ ?_) (not_le.mpr hexcess)
        · have hlim : Tendsto (fun n : ℕ => 2 * d * ((G n : ℝ) / n) - 2 * d * g) U
              (𝓝 (2 * d * g - 2 * d * g)) := (hg.const_mul _).sub tendsto_const_nhds
          rw [sub_self] at hlim
          refine hlim.congr' ?_
          filter_upwards [hpos] with n hn
          have hn' : (n : ℝ) ≠ 0 := by positivity
          field_simp
        · filter_upwards [hfd] with n ⟨_, _, _, _, hray, _⟩ z hz hle
          refine hray z hz ?_
          have : ((2 * d * G n : ℕ) : ℝ) ≤ z := by push_cast; linarith
          exact_mod_cast this
    · refine Or.inr ⟨hhost'.trans ?_, ?_⟩
      · have : (32 : ℝ) ≤ d := by exact_mod_cast hd32
        gcongr
      · have h1 : (d : ℝ) * (u + g) ≤ d * ((K + 1) * g) := by
          nlinarith [mul_le_mul_of_nonneg_left hgap hK₁.le]
        have h2 := le_of_mul_le_mul_left h1 hdR
        linarith
  · push Not at hbd
    have hgrow (N : ℕ) : ∀ᶠ n in U, N < dd n := hbd N
    have hzero : u + g ≤ 0 := by
      by_contra hug
      push Not at hug
      obtain ⟨N, hN⟩ := exists_nat_gt (7 / 30 / (u + g))
      have hlim : (N : ℝ) * (u + g) ≤ 7 / 30 + N * 0 := by
        have h₁ : Tendsto (fun n => (N : ℝ) * (((A n).card : ℝ) / n + (G n : ℝ) / n)) U
            (𝓝 (N * (u + g))) := (hu.add hg).const_mul (N : ℝ)
        refine le_of_tendsto_of_tendsto h₁ (tendsto_const_nhds.add (hinv.const_mul (N : ℝ))) ?_
        filter_upwards [hfacts, hgrow N] with n ⟨_, htop, hGeq, _⟩ hNd
        have hcast : ((N * ((A n).card + G n) : ℕ) : ℝ) ≤ ((⌊(7 / 30 : ℝ) * n⌋₊ + N : ℕ) : ℝ) := by
          have h1 : N * LL n ≤ dd n * LL n := Nat.mul_le_mul_right _ hNd.le
          have : N * ((A n).card + G n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊ + N := by
            rw [Nat.add_comm, hGeq, Nat.mul_add, Nat.mul_one]
            omega
          exact_mod_cast this
        push_cast at hcast
        have hEn : (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) / n ≤ 7 / 30 :=
          div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) (by linarith [hEle n])
        calc
          (N : ℝ) * (((A n).card : ℝ) / n + (G n : ℝ) / n) = (N * ((A n).card + G n)) / n := by
            ring
          _ ≤ (⌊(7 / 30 : ℝ) * n⌋₊ + N) / n := div_le_div_of_nonneg_right hcast (Nat.cast_nonneg n)
          _ = (⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) / n + N * (1 / n) := by ring
          _ ≤ 7 / 30 + N * (1 / n) := by linarith
      rw [div_lt_iff₀ hug] at hN
      linarith
    have hu0 : u = 0 := by linarith
    have hg0 : g = 0 := by linarith
    subst hu0 hg0
    exact Or.inr ⟨by norm_num, by simp⟩

end Erdos361.Row0
