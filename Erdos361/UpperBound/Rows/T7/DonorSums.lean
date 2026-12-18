module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Rows.T3.Reflect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Twofold and threefold sums of a unit donor

Let a donor
`X ⊆ [x, m]` of members of `S`, containing both endpoints, have difference step `1`, where
`x ∈ S` and `n ∉ S`. Lev's growth inequality bounds `|2X|` and `|3X|` from below.

- The union `2X ∪ 3X` lies in `[2x, 3m]` and has no pair summing to `n`, so it fills at most
  half of the smallest interval symmetric about `n/2` that contains it.
- The overlap `2X ∩ 3X` lies in `[3x, 2m]` and has no pair summing to `n - x`. When
  `n ≤ 4x + 2m` it lies in `[n - x - 2m, 2m]`, symmetric about `(n - x)/2`, and fills at most
  half of it.
- Non-members `M` above both `n - 4x` and `(n - x)/2`, up to `2m`, meet neither the reflection of
  the overlap nor their own, so each removes a whole pair from the overlap's capacity.

In the limit, with mass `p`, least scale `a`, top scale `b` and non-members of mass `μ`,
`2 (2p + 2 min(b - a, 2p) + min(b - a, 3p)) + 2μ ≤ 4b - 1 + a + max(3b, 1 - 2a) - min(2a, 1 - 3b)`
(`donorSums_le`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T7

/-- **A reflection-free set.** A set `C ⊆ [lo, hi]` with `lo + hi = N` that meets its reflection
`N - C` nowhere has `2 |C| ≤ hi + 1 - lo`. -/
theorem two_mul_card_le_of_reflect {C : Finset ℕ} {N lo hi : ℕ} (hC : C ⊆ Finset.Icc lo hi)
    (hN : lo + hi = N) (hdisj : ∀ z ∈ C, N - z ∉ C) : 2 * C.card ≤ hi + 1 - lo := by
  classical
  let R := C.image (N - ·)
  have hinj : Set.InjOn (N - ·) (C : Set ℕ) := fun z hz z' hz' h => by
    have h' : N - z = N - z' := h
    have := Finset.mem_Icc.mp (hC hz)
    have := Finset.mem_Icc.mp (hC hz')
    omega
  have hR : R.card = C.card := Finset.card_image_of_injOn hinj
  have hdisj' : Disjoint C R := by
    rw [Finset.disjoint_left]
    intro z hz hzR
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hzR
    have := Finset.mem_Icc.mp (hC hz')
    exact hdisj z' hz' hz
  have hsub : C ∪ R ⊆ Finset.Icc lo hi := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hC hz
    · obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
      have := Finset.mem_Icc.mp (hC hz')
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj', hR, Nat.card_Icc] at this
  omega

/-- The bound `2 (2N + 2 min(L, 2N) + min(L, 3N)) + 2μ - (4m - n + x) - (max(3m, n - 2x) -
min(2x, n - 3m))` for a donor of size `N` and span `L` between `x` and `m`, with `μ` charged
non-members, below the target `n`. -/
def donorSumsBound (N L x m n μ : ℝ) : ℝ :=
  2 * (2 * N + 2 * min L (2 * N) + min L (3 * N)) + 2 * μ - (4 * m - n + x) -
    (max (3 * m) (n - 2 * x) - min (2 * x) (n - 3 * m))

theorem donorSumsBound_div (N L x m n μ : ℝ) {c : ℝ} (hc : 0 < c) :
    donorSumsBound (N / c) (L / c) (x / c) (m / c) (n / c) (μ / c) =
      donorSumsBound N L x m n μ / c := by
  unfold donorSumsBound
  rw [show 2 * (N / c) = 2 * N / c by ring, show 3 * (N / c) = 3 * N / c by ring,
    show n / c - 2 * (x / c) = (n - 2 * x) / c by ring,
    show n / c - 3 * (m / c) = (n - 3 * m) / c by ring, show 3 * (m / c) = 3 * m / c by ring,
    show 2 * (x / c) = 2 * x / c by ring, min_div_div_right hc.le, min_div_div_right hc.le,
    max_div_div_right hc.le, min_div_div_right hc.le]
  ring

/-- **The donor sums, finite form.** Let a donor `X ⊆ [x, m]` of members of `S`, containing both
endpoints, have difference step `1` and at least three members, with `n ∉ S`, `3m ≤ n`,
`n ≤ 4x + 2m` and `n ≤ x + 4m`. Let `M` be non-members in `(k, 2m]` with
`n ≤ 4x + k` and `n ≤ x + 2k`. Then the donor sums bound is at most `24`. -/
theorem donorSumsBound_le {S : AddSubmonoid ℕ} {n x m k : ℕ} {X M : Finset ℕ} (hn : n ∉ S)
    (hXS : ∀ z ∈ X, z ∈ S) (hx : x ∈ X) (hm : m ∈ X) (hX : X ⊆ Finset.Icc x m)
    (hstep : differenceStep X x = 1) (hcard : 3 ≤ X.card) (h3m : 3 * m ≤ n)
    (h4 : n ≤ 4 * x + 2 * m) (hsym : n ≤ x + 4 * m)
    (hM : ∀ z ∈ M, z ∉ S ∧ k < z ∧ z ≤ 2 * m) (hk : n ≤ 4 * x + k) (hk' : n ≤ x + 2 * k) :
    donorSumsBound X.card (m - x : ℕ) x m n M.card ≤ 24 := by
  classical
  have hxm := (Finset.mem_Icc.mp (hX hx)).2
  have hN2 : 2 ≤ X.card := by omega
  -- Lev's growth inequality for the twofold and threefold sums.
  have h1 := Anchors.card_nsmul_add_min_le hx hm hX hstep hcard 1
  have h2 := Anchors.card_nsmul_add_min_le hx hm hX hstep hcard 2
  rw [one_nsmul] at h1
  have hS2 (z : ℕ) (hz : z ∈ 2 • X) : z ∈ S := mem_of_mem_nsmul hXS hz
  have hS3 (z : ℕ) (hz : z ∈ 3 • X) : z ∈ S := mem_of_mem_nsmul hXS hz
  have hI2 (z : ℕ) (hz : z ∈ 2 • X) := Finset.mem_Icc.mp (Anchors.nsmul_subset_Icc hX 2 hz)
  have hI3 (z : ℕ) (hz : z ∈ 3 • X) := Finset.mem_Icc.mp (Anchors.nsmul_subset_Icc hX 3 hz)
  set I := 2 • X ∩ 3 • X
  set V := 2 • X ∪ 3 • X
  have hVI : V.card + I.card = (2 • X).card + (3 • X).card := Finset.card_union_add_card_inter _ _
  -- The union has no pair summing to `n`.
  have hV := card_le_of_reflect (e := 1) (u := 2 * x) (v := 3 * m) (c := 0) one_pos hn
    (by omega) h3m (Subsingleton.elim _ _) V fun z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · have := hI2 z hz
        exact ⟨hS2 z hz, by omega, by omega, Subsingleton.elim _ _⟩
      · have := hI3 z hz
        exact ⟨hS3 z hz, by omega, by omega, Subsingleton.elim _ _⟩
  -- The overlap and the charged non-members have no pair summing to `n - x`.
  have hdisjIM : Disjoint I M := by
    rw [Finset.disjoint_left]
    intro z hzI hzM
    exact (hM z hzM).1 (hS2 z (Finset.mem_inter.mp hzI).1)
  have hC := two_mul_card_le_of_reflect (C := I ∪ M) (N := n - x) (lo := n - x - 2 * m)
    (hi := 2 * m) (by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · have := hI2 z (Finset.mem_inter.mp hz).1
        have := hI3 z (Finset.mem_inter.mp hz).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := hM z hz
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (by
      intro z hz hz'
      rcases Finset.mem_union.mp hz with hz | hz <;> rcases Finset.mem_union.mp hz' with hz' | hz'
      · -- Two members of the overlap and `x` would sum to `n`.
        have h₂ := hI2 z (Finset.mem_inter.mp hz).1
        apply hn
        have := S.add_mem (S.add_mem (hS2 z (Finset.mem_inter.mp hz).1)
          (hS2 _ (Finset.mem_inter.mp hz').1)) (hXS x hx)
        rwa [show z + (n - x - z) + x = n by omega] at this
      · have := hI3 z (Finset.mem_inter.mp hz).2
        have := hI2 z (Finset.mem_inter.mp hz).1
        have := hM _ hz'
        omega
      · have := hM z hz
        have := hI3 _ (Finset.mem_inter.mp hz').2
        omega
      · have := hM z hz
        have := hM _ hz'
        omega)
  rw [Finset.card_union_of_disjoint hdisjIM] at hC
  -- Pass to real numbers.
  set L := m - x with hL
  set N := X.card with hN
  have r1 : (N : ℝ) + min (L : ℝ) (2 * N) - 3 ≤ (2 • X).card := by
    simp only [Nat.reduceAdd] at h1
    rw [show 2 * (N - 2) + 1 = 2 * N - 3 by omega] at h1
    have h : ((N + min L (2 * N - 3) : ℕ) : ℝ) ≤ ((2 • X).card : ℕ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_min, Nat.cast_sub (by omega : 3 ≤ 2 * N)] at h
    push_cast at h
    have : min (L : ℝ) (2 * N) - 3 ≤ min (L : ℝ) (2 * N - 3) :=
      le_min (by linarith [min_le_left (L : ℝ) (2 * N)])
        (by linarith [min_le_right (L : ℝ) (2 * N)])
    linarith
  have r2 : ((2 • X).card : ℝ) + min (L : ℝ) (3 * N) - 5 ≤ (3 • X).card := by
    simp only [Nat.reduceAdd] at h2
    rw [show 3 * (N - 2) + 1 = 3 * N - 5 by omega] at h2
    have h : (((2 • X).card + min L (3 * N - 5) : ℕ) : ℝ) ≤ ((3 • X).card : ℕ) := by
      exact_mod_cast h2
    rw [Nat.cast_add, Nat.cast_min, Nat.cast_sub (by omega : 5 ≤ 3 * N)] at h
    push_cast at h
    have : min (L : ℝ) (3 * N) - 5 ≤ min (L : ℝ) (3 * N - 5) :=
      le_min (by linarith [min_le_left (L : ℝ) (3 * N)])
        (by linarith [min_le_right (L : ℝ) (3 * N)])
    linarith
  have r3 : (V.card : ℝ) + I.card = (2 • X).card + (3 • X).card := by exact_mod_cast hVI
  have r4 : 2 * (V.card : ℝ) + min (2 * (x : ℝ)) (n - 3 * m) ≤ max (3 * (m : ℝ)) (n - 2 * x) + 1 := by
    have h : ((1 * (2 * V.card) + min (2 * x) (n - 3 * m) : ℕ) : ℝ) ≤
        ((max (3 * m) (n - 2 * x) + 1 : ℕ) : ℝ) := by exact_mod_cast hV
    rw [Nat.cast_add, Nat.cast_min, Nat.cast_add, Nat.cast_max, Nat.cast_sub h3m,
      Nat.cast_sub (by omega : 2 * x ≤ n)] at h
    push_cast at h
    linarith
  have r5 : 2 * ((I.card : ℝ) + M.card) ≤ 4 * m + 1 - (n - x) := by
    have h : ((2 * (I.card + M.card) : ℕ) : ℝ) ≤ ((2 * m + 1 - (n - x - 2 * m) : ℕ) : ℝ) := by
      exact_mod_cast hC
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    push_cast at h
    linarith
  have hLx : (L : ℝ) = m - x := by rw [hL, Nat.cast_sub hxm]
  unfold donorSumsBound
  linarith

/-- **The donor sums in the limit.** Let donors `X n ⊆ [x n, m n]` satisfy the finite hypotheses
of `donorSumsBound_le` eventually, with charged non-members `M n` of at least `μn n` points.
If `|X n| / n → p`, `x n / n → a`, `m n / n → b` and `μn n / n → μ`, then
`2 (2p + 2 min(b - a, 2p) + min(b - a, 3p)) + 2μ ≤
4b - 1 + a + max(3b, 1 - 2a) - min(2a, 1 - 3b)`. -/
theorem donorSums_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {X M : ℕ → Finset ℕ}
    {x m k : ℕ → ℕ} {μn : ℕ → ℝ} {p a b μ : ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hev : ∀ᶠ n in U, n ∉ S n ∧ (∀ z ∈ X n, z ∈ S n) ∧ x n ∈ X n ∧ m n ∈ X n ∧
      X n ⊆ Finset.Icc (x n) (m n) ∧ differenceStep (X n) (x n) = 1 ∧ 3 ≤ (X n).card ∧
      3 * m n ≤ n ∧ n ≤ 4 * x n + 2 * m n ∧ n ≤ x n + 4 * m n ∧
      (∀ z ∈ M n, z ∉ S n ∧ k n < z ∧ z ≤ 2 * m n) ∧ n ≤ 4 * x n + k n ∧ n ≤ x n + 2 * k n ∧
      μn n ≤ (M n).card)
    (hX : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 p))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hm : Tendsto (fun n => (m n : ℝ) / n) U (𝓝 b))
    (hμ : Tendsto (fun n => μn n / n) U (𝓝 μ)) :
    2 * (2 * p + 2 * min (b - a) (2 * p) + min (b - a) (3 * p)) + 2 * μ ≤
      4 * b - 1 + a + (max (3 * b) (1 - 2 * a) - min (2 * a) (1 - 3 * b)) := by
  have hn1 : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hU (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    simp [hn']
  have hL : Tendsto (fun n => ((m n - x n : ℕ) : ℝ) / n) U (𝓝 (b - a)) := by
    refine (hm.sub hx).congr' ?_
    filter_upwards [hev] with n hn
    obtain ⟨-, -, hxX, -, hXsub, -⟩ := hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hXsub hxX)).2, sub_div]
  have hlim : Tendsto (fun n => donorSumsBound (((X n).card : ℝ) / n)
      (((m n - x n : ℕ) : ℝ) / n) ((x n : ℝ) / n) ((m n : ℝ) / n) ((n : ℝ) / n) (μn n / n)) U
      (𝓝 (donorSumsBound p (b - a) a b 1 μ)) := by
    unfold donorSumsBound
    exact (((((hX.const_mul 2).add ((hL.min (hX.const_mul 2)).const_mul 2)).add
      (hL.min (hX.const_mul 3))).const_mul 2).add (hμ.const_mul 2)).sub
      (((hm.const_mul 4).sub hn1).add hx) |>.sub
      (((hm.const_mul 3).max (hn1.sub (hx.const_mul 2))).sub
        ((hx.const_mul 2).min (hn1.sub (hm.const_mul 3))))
  have hbound : Tendsto (fun n : ℕ => (24 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (24 : ℝ)).mono_left hU
  have hle := le_of_tendsto_of_tendsto hlim hbound (by
    filter_upwards [hev, hU (eventually_gt_atTop 0)] with n
      ⟨hnS, hXS, hxX, hmX, hXsub, hstep, hcard, h3m, h4, hsym, hM, hk, hk', hμn⟩ hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [donorSumsBound_div _ _ _ _ _ _ hn']
    refine div_le_div_of_nonneg_right ?_ hn'.le
    have := donorSumsBound_le hnS hXS hxX hmX hXsub hstep hcard h3m h4 hsym hM hk hk'
    unfold donorSumsBound at this ⊢
    linarith)
  unfold donorSumsBound at hle
  linarith

end Erdos361.T7
