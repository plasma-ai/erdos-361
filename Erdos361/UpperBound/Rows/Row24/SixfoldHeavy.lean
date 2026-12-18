module

public import Erdos361.UpperBound.Rows.Row24.SixfoldGates
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.Anchors.A6.Large
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.W33
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: the heavy donor tail in the sixfold region

Fewer than one third of the sites in the tail are vacant. The triple
of the tail contains every integer in its hull after removing three
times the number of vacancies from each end. Reflection gives an open
interval with constant prefix mass, starting below the anchor at 10/23.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

private theorem three_eq_of_holes {A : Finset ℕ} {N m : ℕ} (hA : A ⊆ Finset.range N)
    (hD : 3 * (N - A.card) < N) (hm₀ : 3 * (N - A.card) ≤ m)
    (hm₁ : m + 3 * (N - A.card) + 3 ≤ 3 * N) :
    ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, i + j + k = m := by
  let D := N - A.card
  let K := 2 * N - 1 - 4 * D
  have hD' : 3 * D < N := hD
  have hK : K = 2 * N - 1 - 4 * D := rfl
  have hm₀' : 3 * D ≤ m := hm₀
  have hm₁' : m + 3 * D + 3 ≤ 3 * N := hm₁
  obtain ⟨z, hz, k, hk, hzk⟩ := exists_add_eq_of_holes (A := Finset.range K) (g := m - 2 * D)
    le_rfl hA (by rw [Finset.card_range]; change K - K + D < K; omega)
    (by rw [Finset.card_range]; change K - K + D < N; omega)
    (by rw [Finset.card_range]; change K - K + D ≤ m - 2 * D; omega)
    (by rw [Finset.card_range]; change m - 2 * D + (K - K + D) + 2 ≤ K + N; omega)
  have hz' : z < K := Finset.mem_range.mp hz
  obtain ⟨i, hi, j, hj, hij⟩ := exists_add_eq_of_holes (g := 2 * D + z) hA hA
    (by change D + D < N; omega) (by change D + D < N; omega)
    (by change D + D ≤ 2 * D + z; omega) (by change 2 * D + z + (D + D) + 2 ≤ N + N; omega)
  exact ⟨i, hi, j, hj, k, hk, by omega⟩

private theorem tail_triple_fill {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {q t : ℝ} (hP : IsProfile U S P) (hq : 0 ≤ q) (hqt : q ≤ t)
    (hdense : 3 * (t - q - (P t - P q)) < t - q) :
    ∃ L H : ℕ → ℕ,
      Tendsto (fun n => (L n : ℝ) / n) U (𝓝 (3 * q + 3 * (t - q - (P t - P q)))) ∧
      Tendsto (fun n => (H n : ℝ) / n) U (𝓝 (3 * t - 3 * (t - q - (P t - P q)))) ∧
      (∀ᶠ n in U, ∀ z : ℕ, L n ≤ z → z ≤ H n → z ∈ S n) := by
  classical
  let lo (n : ℕ) : ℕ := ⌊q * n⌋₊
  let hi (n : ℕ) : ℕ := ⌊t * n⌋₊
  let N (n : ℕ) := hi n - lo n
  let A (n : ℕ) := (Finset.Ioc (lo n) (hi n)).filter (· ∈ S n)
  let G (n : ℕ) := (A n).image (fun z => z - (lo n + 1))
  let D (n : ℕ) := N n - (G n).card
  have hlohi (n : ℕ) : lo n ≤ hi n :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hqt (Nat.cast_nonneg n))
  have hlo := tendsto_floor_mul_div hP.le_atTop hq
  have hhi := tendsto_floor_mul_div hP.le_atTop (hq.trans hqt)
  have hG (n : ℕ) : G n ⊆ Finset.range (N n) := by
    intro i hi'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨hz₀, hz₁⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1
    exact Finset.mem_range.mpr (show z - (lo n + 1) < N n by dsimp [N]; omega)
  have hGcard (n : ℕ) : (G n).card = (A n).card := by
    refine Finset.card_image_of_injOn fun i hi' j hj hij => ?_
    have hi₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi')).1).1
    have hj₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1).1
    omega
  have hGle (n : ℕ) : (G n).card ≤ N n := by simpa using Finset.card_le_card (hG n)
  have hNlim : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (t - q)) := by
    refine (hhi.sub hlo).congr fun n => ?_
    change _ = ((hi n - lo n : ℕ) : ℝ) / n
    rw [Nat.cast_sub (hlohi n), sub_div]
  have hGlim : Tendsto (fun n => ((G n).card : ℝ) / n) U (𝓝 (P t - P q)) := by
    refine ((hP.tendsto t).sub (hP.tendsto q)).congr fun n => ?_
    have hcount : (semigroupPrefixCard (S n) (hi n) : ℝ) =
        semigroupPrefixCard (S n) (lo n) + (G n).card := by
      rw [hGcard]
      exact_mod_cast semigroupPrefixCard_eq_add (S n) (hlohi n)
    change (semigroupPrefixCard (S n) (hi n) : ℝ) / n -
      (semigroupPrefixCard (S n) (lo n) : ℝ) / n = _
    rw [hcount, add_div, add_sub_cancel_left]
  let η := t - q - (P t - P q)
  have hDlim : Tendsto (fun n => (D n : ℝ) / n) U (𝓝 η) := by
    refine (hNlim.sub hGlim).congr fun n => ?_
    change _ = ((N n - (G n).card : ℕ) : ℝ) / n
    rw [Nat.cast_sub (hGle n), sub_div]
  have h3D : Tendsto (fun n => ((3 * D n : ℕ) : ℝ) / n) U (𝓝 (3 * η)) := by
    refine (hDlim.const_mul 3).congr fun n => ?_
    push_cast
    ring
  have hDN := Row6.eventually_lt_of_scaled hP.le_atTop h3D hNlim hdense
  let L (n : ℕ) := 3 * (lo n + 1) + 3 * D n
  let H (n : ℕ) := 3 * hi n - 3 * D n
  refine ⟨L, H, ?_, ?_, ?_⟩
  · have hone := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hP.le_atTop
    have h := (((hlo.add hone).const_mul 3).add h3D)
    rw [add_zero] at h
    refine h.congr fun n => ?_
    simp only [L, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  · refine ((hhi.const_mul 3).sub h3D).congr fun n => ?_
    have hDhi : D n ≤ hi n := by dsimp [D, N]; omega
    change _ = ((3 * hi n - 3 * D n : ℕ) : ℝ) / n
    rw [Nat.cast_sub (Nat.mul_le_mul_left 3 hDhi)]
    push_cast
    ring
  · filter_upwards [hDN] with n hdn z hzL hzH
    have hdn' : 3 * D n < N n := by exact_mod_cast hdn
    have hz₀ : 3 * D n ≤ z - 3 * (lo n + 1) := by dsimp [L] at hzL; omega
    have hz₁ : z - 3 * (lo n + 1) + 3 * D n + 3 ≤ 3 * N n := by
      dsimp [L, H] at hzL hzH
      dsimp [N] at hdn' ⊢
      omega
    obtain ⟨i, hi', j, hj, k, hk, hij⟩ := three_eq_of_holes (hG n) hdn' hz₀ hz₁
    have hs (m : ℕ) (hm : m ∈ G n) : lo n + 1 + m ∈ S n := by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hbI, hbS⟩ := Finset.mem_filter.mp hb
      have := (Finset.mem_Ioc.mp hbI).1
      rwa [Nat.add_sub_of_le (by omega)]
    have hsum := (S n).add_mem ((S n).add_mem (hs i hi') (hs j hj)) (hs k hk)
    rw [show lo n + 1 + i + (lo n + 1 + j) + (lo n + 1 + k) = z by dsimp [L] at hzL; omega] at hsum
    exact hsum

/-- A filled residue in an interval forbids the reflected residue. -/
theorem profile_mul_sub_le_of_reflected_class
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) {d : ℕ} (hd : 0 < d) {c r₀ : ZMod d}
    {L : ℕ → ℕ} {H : ℕ → ℝ} {ℓ r u w : ℝ}
    (hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 ℓ))
    (hH : Tendsto (fun n => H n / n) U (𝓝 r))
    (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) - c = r₀)
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = r₀ → L n ≤ z → (z : ℝ) ≤ H n → z ∈ S n)
    (hu : 0 ≤ u) (huw : u ≤ w) (hlo : 1 - r < u) (hhi : w < 1 - ℓ) :
    d * (P w - P u) ≤ (d - 1 : ℝ) * (w - u) := by
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hA : Tendsto (fun n : ℕ => ((n : ℝ) - H n) / n) U (𝓝 (1 - r)) :=
    (hone.sub hH).congr fun n => (sub_div _ _ _).symm
  have hZ : Tendsto (fun n : ℕ => ((n : ℝ) - L n) / n) U (𝓝 (1 - ℓ)) :=
    (hone.sub hL).congr fun n => (sub_div _ _ _).symm
  have hav : ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod d) = c →
      (n : ℝ) - H n ≤ z → (z : ℝ) ≤ n - L n → False := by
    filter_upwards [hfill, hres, hP.omits] with n hn hresn hnot z hz hzc hz₀ hz₁
    have h₁ : z + L n ≤ n := by
      exact_mod_cast (show (z : ℝ) + L n ≤ n by linarith only [hz₁])
    have hzn : z ≤ n := by omega
    have hmem := hn (n - z) (by rwa [Nat.cast_sub hzn, hzc])
      (by omega) (by rw [Nat.cast_sub hzn]; linarith only [hz₀])
    exact hnot (by simpa only [Nat.add_sub_of_le hzn] using (S n).add_mem hz hmem)
  exact Row6.mul_sub_le_of_avoid hP.toIsProfile hd hu huw hA hZ hlo hhi hav

/-- A filled interval forbids members in the interior of its reflection about the target. -/
theorem profile_le_of_reflected_interval
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) {L : ℕ → ℕ} {H : ℕ → ℝ} {ℓ r u w : ℝ}
    (hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 ℓ))
    (hH : Tendsto (fun n => H n / n) U (𝓝 r))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, L n ≤ z → (z : ℝ) ≤ H n → z ∈ S n)
    (hu : 0 ≤ u) (huw : u ≤ w) (hlo : 1 - r < u) (hhi : w < 1 - ℓ) : P w ≤ P u := by
  have h := profile_mul_sub_le_of_reflected_class hP (d := 1) one_pos (c := 0) (r₀ := 0) hL hH
    (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    (hfill.mono fun _ hn z _ => hn z) hu huw hlo hhi
  simp only [Nat.cast_one, one_mul, sub_self, zero_mul] at h
  linarith only [h]

/-- The heavy tail fills a reflected gap past the anchor, giving the row bound. -/
theorem sixfold_heavy_tail_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s q ε v : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (ha : 5 / 46 ≤ a) (ht : s - 2 * a ≤ 1 / 3)
    (G : SixfoldDonorGates a s q ε v)
    (hheavy : sixfoldTailCap a s q v < P (s - 2 * a) - P q) :
    P s ≤ (5 * s - 1) / 11 := by
  let t := s - 2 * a
  let η := t - q - (P t - P q)
  have hqt : q ≤ t := G.cutoff_le
  have hsite := profile_sub_le hP.toIsProfile hqt
  have hηv : η < v := by
    unfold sixfoldTailCap at hheavy
    dsimp only [η, t]
    linarith only [hheavy]
  have hv : 0 < v := by
    have hη : 0 ≤ η := by dsimp only [η]; linarith only [hsite]
    exact hη.trans_lt hηv
  obtain ⟨hleft, hright⟩ := G.heavy.resolve_left hv.ne'
  have hgap : 3 * v ≤ t - q := G.vacancy_le
  obtain ⟨L, H, hL, hH, hfill⟩ :=
    tail_triple_fill hP.toIsProfile (by linarith only [ha, G.cutoff_gt]) hqt
      (by linarith only [hηv, hgap])
  let α := 1 - 3 * t + 3 * v
  let ζ := 1 - 3 * q - 3 * v
  have hα₀ : 0 ≤ α := by dsimp only [α, t]; linarith only [ht, hv]
  have hαζ : α < ζ := by dsimp only [α, ζ]; linarith only [hgap, hv]
  have hle (u w : ℝ) (hu : α < u) (hw : w < ζ) (huw : u ≤ w) : P w ≤ P u := by
    exact profile_le_of_reflected_interval hP hL hH
      (hfill.mono fun _ hn z hz₀ hz₁ => hn z hz₀ (by exact_mod_cast hz₁))
      (hα₀.trans hu.le) huw
      (by dsimp only [α] at hu; linarith only [hu, hηv])
      (by dsimp only [ζ] at hw; linarith only [hw, hηv])
  have hflat (u w : ℝ) (hu₀ : α < u) (hu₁ : u < ζ) (hw₀ : α < w) (hw₁ : w < ζ) :
      P u = P w := by
    rcases le_total u w with huw | hwu
    · exact le_antisymm (profile_monotone hP.toIsProfile huw) (hle u w hu₀ hw₁ huw)
    · exact le_antisymm (hle w u hw₀ hu₁ hwu) (profile_monotone hP.toIsProfile hwu)
  have hanchor := A6.profile_le_large hP h420 ha
  have hPα := (profile_monotone hP.toIsProfile (show α ≤ 10 / 23 from hleft)).trans hanchor
  have hcut : max 0 (s - ζ) ≤ (5 * s - 1) / 11 - 3 / 28 := by
    exact max_le (by linarith only [hs₀]) (by dsimp only [ζ]; linarith only [hright])
  rcases le_total α s with h | h
  · have := A5.profile_le_of_flat hP.toIsProfile hαζ hflat h
    linarith only [this, hPα, hcut]
  · have := profile_monotone hP.toIsProfile h
    linarith only [this, hPα, hs₀]

/-- Excess in the sixfold region forces the light-tail bound for the selected donor. -/
theorem sixfold_tail_le_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s q ε v : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (_hs₁ : s ≤ 2468 / 5575)
    (ha₀ : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (G : SixfoldDonorGates a s q ε v)
    (hex : (5 * s - 1) / 11 < P s) : P (s - 2 * a) - P q ≤ sixfoldTailCap a s q v := by
  by_contra! hheavy
  exact hex.not_ge (sixfold_heavy_tail_le hP h420 hs₀ (by linarith) (by linarith) G hheavy)

end Erdos361.Row24
