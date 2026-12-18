module

public import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paired windows at a general cutoff

The analytic bounds take the cap at the local window period as a hypothesis. They apply to every
target class on which that input has been established. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361

open Shared

/-- The untrimmed pair cap, restricted to a single period scale. -/
def WindowPairCap (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + a →
    windowMass P a u + windowMass P a v ≤ a / 2

/-- The pair cap when both window cutoffs must lie at or below `s`. -/
def WindowPairCapUpTo (P : ℝ → ℝ) (Y s : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ s → 0 ≤ v → v ≤ s → 2 * (u + v) ≤ 1 + Y →
    windowMass P Y u + windowMass P Y v ≤ Y / 2

/-- Specialize the pair cap to `11/26` on multiples of `420`. -/
theorem windowPairCap_of_pairCap (hcap : PairCap) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : 37 / 364 < P (11 / 26)) (ha : 1 / 24 ≤ a) (hy : IsActualPeriod U S y Y) :
    WindowPairCap P Y :=
  (hcap U S P a y Y hP h420 hB ha hy).1

variable {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- One paired row, allowing either cutoff to be negative within a capped prefix. -/
theorem windowPairCapUpTo_signed (hP : IsProfile l S P) (ha : 0 ≤ a) {s : ℝ}
    (hs : 0 ≤ s) (hcap : WindowPairCapUpTo P a s) {u v : ℝ} (hus : u ≤ s) (hvs : v ≤ s)
    (hu : 2 * u ≤ 1 + a) (hv : 2 * v ≤ 1 + a)
    (huv : 2 * (u + v) ≤ 1 + a) : windowMass P a u + windowMass P a v ≤ a / 2 := by
  have hzero (t : ℝ) (ht : t ≤ 0) : windowMass P a t = 0 := by
    unfold windowMass
    rw [profile_of_nonpos hP ht, profile_of_nonpos hP (sub_nonpos.mpr (ht.trans ha)), sub_self]
  by_cases hu₀ : 0 ≤ u
  · by_cases hv₀ : 0 ≤ v
    · exact hcap u v hu₀ hus hv₀ hvs huv
    · simpa only [hzero v (le_of_not_ge hv₀), hzero 0 le_rfl] using
        hcap u 0 hu₀ hus le_rfl hs (by simpa only [add_zero] using hu)
  · by_cases hv₀ : 0 ≤ v
    · simpa only [hzero u (le_of_not_ge hu₀), hzero 0 le_rfl] using
        hcap 0 v le_rfl hs hv₀ hvs (by simpa only [zero_add] using hv)
    · simp only [hzero u (le_of_not_ge hu₀), hzero v (le_of_not_ge hv₀), add_zero]
      positivity

/-- One paired row, allowing either cutoff to be negative. -/
theorem windowPairCap_signed (hP : IsProfile l S P) (ha : 0 ≤ a) (hcap : WindowPairCap P a)
    {u v : ℝ} (hu : 2 * u ≤ 1 + a) (hv : 2 * v ≤ 1 + a)
    (huv : 2 * (u + v) ≤ 1 + a) : windowMass P a u + windowMass P a v ≤ a / 2 :=
  windowPairCapUpTo_signed hP ha (s := max 0 (max u v)) (le_max_left _ _)
    (fun u' v' hu' _ hv' _ h => hcap u' v' hu' hv' h)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    hu hv huv

/-- Sum the paired rows over a permutation of the slots. -/
private theorem pairedSlotSum {M : ℕ} (Z : Fin M → ℝ) (π : Equiv.Perm (Fin M)) (a : ℝ)
    (hpair : ∀ i, Z i + Z (π i) ≤ a / 2) : ∑ i, Z i ≤ (M : ℝ) * a / 4 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpair i
  rw [Finset.sum_add_distrib, Equiv.sum_comp π Z] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- The sum of paired windows under a permutation of their slots. -/
theorem pairedWindows (hP : IsProfile l S P) (ha : 0 ≤ a) (hcap : WindowPairCap P a)
    {M : ℕ} (u : Fin M → ℝ) (π : Equiv.Perm (Fin M)) (hu : ∀ i, 2 * u i ≤ 1 + a)
    (hpair : ∀ i, 2 * (u i + u (π i)) ≤ 1 + a) :
    ∑ i, windowMass P a (u i) ≤ (M : ℝ) * a / 4 :=
  pairedSlotSum (fun i => windowMass P a (u i)) π a fun i =>
    windowPairCap_signed hP ha hcap (hu i) (hu (π i)) (hpair i)

/-- The telescoping identity before the bottom prefix vanishes. -/
theorem sum_windowMass_range (P : ℝ → ℝ) (a t : ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, windowMass P a (t - (i : ℝ) * a) = P t - P (t - (K : ℝ) * a) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, windowMass, Nat.cast_succ,
      show t - (↑K + 1) * a = t - (K : ℝ) * a - a by ring]
    ring

/-- Telescoping when the bottom prefix is at or below the least scale. -/
theorem windowTelescoping (hP : StandingProfile l S P a) (t : ℝ) (K : ℕ)
    (hbottom : t - (K : ℝ) * a ≤ a) :
    P t = ∑ i ∈ Finset.range K, windowMass P a (t - (i : ℝ) * a) := by
  rw [sum_windowMass_range,
    profileZeroBelowScale l S P a hP.toIsProfile hP.scale _ hbottom, sub_zero]

/-- Reversed pairs at a common top cutoff using only a pair cap on a bounded prefix. -/
theorem reverseWindowsUpTo (hP : IsProfile l S P) (ha : 0 ≤ a) {s : ℝ}
    (hs : 0 ≤ s) (hcap : WindowPairCapUpTo P a s) (t : ℝ) (K : ℕ) (hts : t ≤ s)
    (ht : 2 * t ≤ 1 + a) (hbudget : 4 * t - 1 ≤ (2 * (K : ℝ) - 1) * a) :
    ∑ i ∈ Finset.range K, windowMass P a (t - (i : ℝ) * a) ≤ (K : ℝ) * a / 4 := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine pairedSlotSum (fun i : Fin K => windowMass P a (t - (i : ℝ) * a))
    Fin.revPerm a fun i => ?_
  change windowMass P a (t - (i : ℝ) * a) +
    windowMass P a (t - ((Fin.rev i).val : ℝ) * a) ≤ a / 2
  have hi : 0 ≤ (i : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha
  have hj : 0 ≤ ((Fin.rev i).val : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha
  refine windowPairCapUpTo_signed hP ha hs hcap
    (by linarith) (by linarith) (by linarith) (by linarith) ?_
  have hi' : i.val + (Fin.rev i).val + 1 = K := by
    have hlt := i.isLt
    change i.val + (K - (i.val + 1)) + 1 = K
    omega
  have hir : (i : ℝ) + ((Fin.rev i).val : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hi'
  nlinarith [congrArg (fun x : ℝ => x * a) hir]

/-- A row of reversed pairs at any common top cutoff, with the bottom prefix retained. -/
theorem reverseWindows (hP : IsProfile l S P) (ha : 0 ≤ a) (hcap : WindowPairCap P a)
    (t : ℝ) (K : ℕ) (ht : 2 * t ≤ 1 + a) (hbudget : 4 * t - 1 ≤ (2 * (K : ℝ) - 1) * a) :
    ∑ i ∈ Finset.range K, windowMass P a (t - (i : ℝ) * a) ≤ (K : ℝ) * a / 4 :=
  reverseWindowsUpTo hP ha (le_max_left 0 t) (fun u v hu _ hv _ h => hcap u v hu hv h)
    t K (le_max_right 0 t) ht hbudget

/-- The bound on the bottom window before normalization. -/
theorem bottomWindow (hP : StandingProfile l S P a) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ a) : windowMass P a (a + r) ≤ r := by
  have hz := profileZeroBelowScale l S P a hP.toIsProfile hP.scale
  unfold windowMass
  rw [show a + r - a = r by ring, hz r hr₁, ← hz a le_rfl]
  simpa only [add_sub_cancel_left] using
    profile_sub_le hP.toIsProfile (le_add_of_nonneg_right hr₀ : a ≤ a + r)

/-- The normalized objective, bottom row and pair rows. -/
theorem windowLPRows (hP : StandingProfile l S P a) (ha : 0 < a)
    (hcap : WindowPairCap P a) (s : ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hmin : (K : ℝ) * a ≤ s) (hmax : s ≤ ((K : ℝ) + 1) * a) :
    let ρ := fun i : ℕ => windowMass P a (s - (i : ℝ) * a) / a
    P s = a * (∑ i ∈ Finset.range K, ρ i) ∧ ρ (K - 1) ≤ (s - (K : ℝ) * a) / a ∧
      ∀ i j : ℕ, i < K → j < K → 4 * s - 1 ≤ (2 * ((i : ℝ) + j) + 1) * a →
        ρ i + ρ j ≤ 1 / 2 := by
  dsimp only
  refine ⟨?_, ?_, fun i j hi hj hgate => ?_⟩
  · rw [← Finset.sum_div, mul_div_cancel₀ _ ha.ne']
    exact windowTelescoping hP s K (by linarith)
  · rw [Nat.cast_sub hK, Nat.cast_one,
      show s - ((K : ℝ) - 1) * a = a + (s - (K : ℝ) * a) by ring]
    exact div_le_div_of_nonneg_right (bottomWindow hP (by linarith) (by linarith)) ha.le
  · have hnonneg (k : ℕ) (hk : k < K) : 0 ≤ s - (k : ℝ) * a := by
      have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk.le
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hk' ha.le).trans hmin)
    have h := hcap _ _ (hnonneg i hi) (hnonneg j hj) (by linarith :
      2 * ((s - (i : ℝ) * a) + (s - (j : ℝ) * a)) ≤ 1 + a)
    rw [← add_div, div_le_iff₀ ha]
    simpa only [div_mul_eq_mul_div₀, one_mul] using h

/-- The window bound at the cutoff. -/
theorem windowBound (hP : StandingProfile l S P a) (ha : 0 ≤ a) (hcap : WindowPairCap P a)
    (s : ℝ) (K : ℕ) (hs : 2 * s ≤ 1 + a) (hbottom : s ≤ ((K : ℝ) + 1) * a)
    (hbudget : 4 * s - 1 ≤ (2 * (K : ℝ) - 1) * a) : P s ≤ (K : ℝ) * a / 4 := by
  rw [windowTelescoping hP s K (by linarith)]
  exact reverseWindows hP.toIsProfile ha hcap s K hs hbudget

/-- Pairing all windows except the bottom one. -/
theorem windowBound_bottom (hP : StandingProfile l S P a) (ha : 0 ≤ a)
    (hcap : WindowPairCap P a) (s : ℝ) (K : ℕ) (hK : 1 ≤ K) (hs : 2 * s ≤ 1 + a)
    (hmin : (K : ℝ) * a ≤ s) (hmax : s ≤ ((K : ℝ) + 1) * a)
    (hbudget : 4 * s - 1 ≤ (2 * (K : ℝ) - 3) * a) :
    P s ≤ ((K : ℝ) - 1) * a / 4 + (s - (K : ℝ) * a) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hbot : s - (M : ℝ) * a = a + (s - ((M + 1 : ℕ) : ℝ) * a) := by push_cast; ring
  rw [windowTelescoping hP s (M + 1) (by linarith), Finset.sum_range_succ, hbot]
  have hup := reverseWindows hP.toIsProfile ha hcap s M hs (by push_cast at hbudget; linarith)
  have hlo := bottomWindow hP (r := s - ((M + 1 : ℕ) : ℝ) * a) (by linarith) (by linarith)
  push_cast at hlo ⊢
  linarith

/-- Integer membership in a submonoid of the naturals, with every negative integer omitted. -/
def MemInt (S : AddSubmonoid ℕ) (z : ℤ) : Prop :=
  ∃ m ∈ S, (m : ℤ) = z

/-- If `n` is omitted, any signed difference between `n` and a member is omitted. -/
theorem not_memInt_sub {S₀ : AddSubmonoid ℕ} {n z : ℕ} (hn : n ∉ S₀) (hz : z ∈ S₀) :
    ¬ MemInt S₀ ((n : ℤ) - (z : ℤ)) := by
  rintro ⟨m, hm, heq⟩
  exact hn (by simpa only [show n = m + z by omega] using S₀.add_mem hm hz)

open Classical in
/-- Count the occupied sites of a finite set and their reflected preimages. -/
theorem pairCount_int {S₀ : AddSubmonoid ℕ} {μ : ℤ} (hμ : ¬ MemInt S₀ μ)
    (I : Finset ℤ) :
    (I.filter (MemInt S₀)).card + (I.filter (fun z => MemInt S₀ (μ - z))).card ≤ I.card := by
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro z hz hw
    obtain ⟨m, hm, heq⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨k, hk, heq'⟩ := (Finset.mem_filter.mp hw).2
    exact hμ ⟨m + k, S₀.add_mem hm hk, by omega⟩

/-- The finite reflected-prefix inequality, clipping the signed cutoffs at zero. -/
private theorem pairCount_signedPrefix {S₀ : AddSubmonoid ℕ} {μ : ℤ} {A B : ℕ}
    (hμ : ¬ MemInt S₀ μ) (hAB : A ≤ B) :
    semigroupPrefixCard S₀ B + semigroupPrefixCard S₀ (μ - (A : ℤ) - 1).toNat + A ≤
      B + semigroupPrefixCard S₀ A + semigroupPrefixCard S₀ (μ - (B : ℤ) - 1).toNat := by
  classical
  let C := (μ - (B : ℤ) - 1).toNat
  let D := (μ - (A : ℤ) - 1).toNat
  have hCD : C ≤ D := by dsimp [C, D]; omega
  let I := Finset.Ioc (A : ℤ) B
  have hpair := pairCount_int hμ I
  have hA : ((Finset.Ioc A B).filter (· ∈ S₀)).card ≤ (I.filter (MemInt S₀)).card := by
    apply Finset.card_le_card_of_injOn (fun m : ℕ => (m : ℤ))
    · intro m hm
      obtain ⟨hm, hmem⟩ := Finset.mem_filter.mp hm
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
      change (m : ℤ) ∈ I.filter (MemInt S₀)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, m, hmem, rfl⟩
    · intro m _ k _ h
      change (m : ℤ) = (k : ℤ) at h
      exact_mod_cast h
  have hC : ((Finset.Ioc C D).filter (· ∈ S₀)).card ≤
      (I.filter (fun z => MemInt S₀ (μ - z))).card := by
    apply Finset.card_le_card_of_injOn (fun m : ℕ => μ - (m : ℤ))
    · intro m hm
      obtain ⟨hm, hmem⟩ := Finset.mem_filter.mp hm
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
      dsimp [C, D] at hlo hhi
      change μ - (m : ℤ) ∈ I.filter (fun z => MemInt S₀ (μ - z))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, m, hmem, by omega⟩
    · intro m _ k _ h
      change μ - (m : ℤ) = μ - (k : ℤ) at h
      omega
  change semigroupPrefixCard S₀ B + semigroupPrefixCard S₀ D + A ≤
    B + semigroupPrefixCard S₀ A + semigroupPrefixCard S₀ C
  rw [semigroupPrefixCard_eq_add S₀ hAB, semigroupPrefixCard_eq_add S₀ hCD]
  have hIcard : I.card = B - A := by dsimp [I]; rw [Int.card_Ioc]; omega
  rw [hIcard] at hpair
  omega

/-- The signed difference `μ n - ⌊z*n⌋ - 1` clips at zero before taking the prefix count. -/
private theorem tendsto_reflectedPrefix (hP : IsProfile l S P) (μ : ℕ → ℤ) (c z : ℝ)
    (hμ : Tendsto (fun n => (μ n : ℝ) / n) l (𝓝 c)) (hz : 0 ≤ z) :
    Tendsto
      (fun n => (semigroupPrefixCard (S n) (μ n - (⌊z * n⌋₊ : ℕ) - 1).toNat : ℝ) / n)
      l (𝓝 (P (c - z))) := by
  have hfloor : Tendsto (fun n : ℕ => (⌊z * n⌋₊ : ℝ) / n) l (𝓝 z) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hz))
  have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hcut := ((hμ.sub hfloor).sub hone).max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [sub_zero] at hcut
  have heq (n : ℕ) : ((μ n - (⌊z * n⌋₊ : ℕ) - 1).toNat : ℝ) / n =
      max ((μ n : ℝ) / n - (⌊z * n⌋₊ : ℝ) / n - 1 / n) 0 := by
    let k : ℤ := μ n - (⌊z * n⌋₊ : ℕ) - 1
    have hdiv : (k : ℝ) / n = (μ n : ℝ) / n - (⌊z * n⌋₊ : ℝ) / n - 1 / n := by
      push_cast [k]
      rw [sub_div, sub_div]
    rw [← hdiv]
    change (k.toNat : ℝ) / n = max ((k : ℝ) / n) 0
    by_cases hk : 0 ≤ k
    · have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
      rw [hcast, max_eq_left (by positivity)]
    · have hcast : k.toNat = 0 := by omega
      have hn : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      simp [hcast, max_eq_right (div_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg _))]
  have hlim : P (max (c - z) 0) = P (c - z) := by
    by_cases h : 0 ≤ c - z
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), profile_of_nonpos hP le_rfl,
        profile_of_nonpos hP (le_of_not_ge h)]
  rw [← hlim]
  apply profileAlongCutoffs l S P hP
  exact hcut.congr fun n => (heq n).symm

/-- The limit of the pair count about any omitted integer sequence. -/
theorem pairCountOmittedLimit (hP : IsProfile l S P) {μ : ℕ → ℤ} {c : ℝ}
    (homit : ∀ᶠ n in l, ¬ MemInt (S n) (μ n))
    (hμ : Tendsto (fun n => (μ n : ℝ) / n) l (𝓝 (2 * c)))
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    (P β - P α) + (P (2 * c - α) - P (2 * c - β)) ≤ β - α := by
  have hsum := ((hP.tendsto β).sub (hP.tendsto α)).add
    ((tendsto_reflectedPrefix hP μ (2 * c) α hμ hα).sub
      (tendsto_reflectedPrefix hP μ (2 * c) β hμ (hα.trans hαβ)))
  have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hright : Tendsto (fun n : ℕ => β - α + 1 / (n : ℝ)) l (𝓝 (β - α)) := by
    simpa using tendsto_const_nhds.add hone
  apply le_of_tendsto_of_tendsto hsum hright
  filter_upwards [homit, hP.le_atTop (eventually_gt_atTop 0)] with n hn hpos
  let A := ⌊α * n⌋₊
  let B := ⌊β * n⌋₊
  have hAB : A ≤ B := Nat.floor_mono (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _))
  have hfin := pairCount_signedPrefix hn hAB
  have hfinr : (semigroupPrefixCard (S n) B : ℝ) +
      semigroupPrefixCard (S n) (μ n - (A : ℤ) - 1).toNat + A ≤
      (B : ℝ) + semigroupPrefixCard (S n) A +
        semigroupPrefixCard (S n) (μ n - (B : ℤ) - 1).toNat := by
    exact_mod_cast hfin
  have hflB : (B : ℝ) ≤ β * n :=
    Nat.floor_le (mul_nonneg (hα.trans hαβ) (Nat.cast_nonneg _))
  have hflA : α * n < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  change (↑(semigroupPrefixCard (S n) B) / n - ↑(semigroupPrefixCard (S n) A) / n) +
    (↑(semigroupPrefixCard (S n) (μ n - (A : ℤ) - 1).toNat) / n -
      ↑(semigroupPrefixCard (S n) (μ n - (B : ℤ) - 1).toNat) / n) ≤ β - α + 1 / n
  rw [← sub_div, ← sub_div, ← add_div, div_le_iff₀ hn']
  rw [add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith

/-- The reflected shell bound stated just in terms of the profile pair inequality. -/
theorem reflectedShell (hP : IsProfile l S P) {c t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hpair : ∀ α β : ℝ, 0 ≤ α → α ≤ β →
      (P β - P α) + (P (2 * c - α) - P (2 * c - β)) ≤ β - α) :
    P s - P t ≤ max (c - t) (s - c) := by
  by_cases hct : c ≤ t
  · exact (profile_sub_le hP hts).trans (le_max_of_le_right (by linarith))
  by_cases hsc : s ≤ c
  · exact (profile_sub_le hP hts).trans (le_max_of_le_left (by linarith))
  have htc : t ≤ c := le_of_lt (lt_of_not_ge hct)
  have hcs : c ≤ s := le_of_lt (lt_of_not_ge hsc)
  by_cases hside : c - t ≤ s - c
  · apply le_max_of_le_right
    have hp := hpair t c ht htc
    rw [show 2 * c - c = c by ring] at hp
    have hsite := profile_sub_le hP (show 2 * c - t ≤ s by linarith)
    linarith
  · apply le_max_of_le_left
    have hp := hpair c s (ht.trans htc) hcs
    rw [show 2 * c - c = c by ring] at hp
    have hsite := profile_sub_le hP (show t ≤ 2 * c - s by linarith)
    linarith

omit [l.NeBot] in
/-- The least-positive sequence is an actual period at every positive limiting scale. -/
theorem leastPositive_actualPeriod (hP : StandingProfile l S P a) (ha : 0 < a) :
    IsActualPeriod l S (fun n => leastPositive (S n)) a := by
  refine ⟨Eventually.of_forall fun n => ?_, hP.scale, ha⟩
  by_cases h : ({x | 0 < x ∧ x ∈ S n} : Set ℕ).Nonempty
  · exact (Nat.sInf_mem h).2
  · simp [leastPositive, Set.not_nonempty_iff_eq_empty.mp h]

omit [l.NeBot] in
/-- Signed targets obtained by subtracting any fixed number of copies of an actual period. -/
theorem omittedPeriodMultiple (hP : StandingProfile l S P a) {y : ℕ → ℕ} {Y : ℝ}
    (hy : IsActualPeriod l S y Y) (j : ℕ) :
    (∀ᶠ n in l, ¬ MemInt (S n) ((n : ℤ) - (j : ℤ) * y n)) ∧
      Tendsto (fun n : ℕ => (((n : ℤ) - (j : ℤ) * (y n : ℤ)) : ℝ) / n) l
        (𝓝 (1 - (j : ℝ) * Y)) := by
  constructor
  · filter_upwards [hP.omits, hy.mem] with n hnot hyₙ
    simpa using not_memInt_sub hnot ((S n).nsmul_mem hyₙ j)
  · have hlim : Tendsto (fun n : ℕ => 1 - (j : ℝ) * ((y n : ℝ) / n)) l
        (𝓝 (1 - (j : ℝ) * Y)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul hy.tendsto)
    apply hlim.congr'
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    push_cast
    rw [sub_div, div_self hn', mul_div_assoc]

/-- The shell bound for reflection through `n - j*x_n`. -/
theorem reflectedShell_minimum (hP : StandingProfile l S P a) (ha : 0 < a)
    (j : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    P s - P t ≤ max ((1 - (j : ℝ) * a) / 2 - t) (s - (1 - (j : ℝ) * a) / 2) := by
  obtain ⟨homit, hlim⟩ := omittedPeriodMultiple hP (leastPositive_actualPeriod hP ha) j
  refine reflectedShell hP.toIsProfile ht hts fun α β hα hαβ => ?_
  apply pairCountOmittedLimit hP.toIsProfile homit _ hα hαβ
  rw [show 2 * ((1 - (j : ℝ) * a) / 2) = 1 - (j : ℝ) * a by ring]
  simpa only [Int.cast_sub, Int.cast_mul] using hlim

/-- Two reversed strings of length `K` whose respective top cutoffs are `s` and `t`. -/
theorem staggeredWindowSum (hP : StandingProfile l S P a) (ha : 0 ≤ a)
    (hcap : WindowPairCap P a) (s t : ℝ) (K : ℕ) (hst : t ≤ s) (hs : 2 * s ≤ 1 + a)
    (hbottom : s ≤ ((K : ℝ) + 1) * a)
    (hbudget : 2 * (s + t - ((K : ℝ) - 1) * a) ≤ 1 + a) : P s + P t ≤ (K : ℝ) * a / 2 := by
  rw [windowTelescoping hP s K (by linarith), windowTelescoping hP t K (by linarith),
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin K) _ =>
    (show windowMass P a (s - (i : ℝ) * a) +
      windowMass P a (t - ((Fin.rev i).val : ℝ) * a) ≤ a / 2 from by
      apply windowPairCap_signed hP.toIsProfile ha hcap
      · have hi : 0 ≤ (i : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha
        linarith
      · have hi : 0 ≤ ((Fin.rev i).val : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha
        linarith
      · have hi : i.val + (Fin.rev i).val + 1 = K := by
          have hlt := i.isLt
          change i.val + (K - (i.val + 1)) + 1 = K
          omega
        have hir : (i : ℝ) + ((Fin.rev i).val : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hi
        nlinarith [congrArg (fun x : ℝ => x * a) hir])
  have hrev : (∑ i : Fin K, windowMass P a (t - ((Fin.rev i).val : ℝ) * a)) =
      ∑ i : Fin K, windowMass P a (t - (i : ℝ) * a) :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin K => windowMass P a (t - (i : ℝ) * a))
  rw [Finset.sum_add_distrib, hrev] at hsum
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
    using hsum

/-- The staggered-pair bound at a general cutoff. -/
theorem staggeredWindows (hP : StandingProfile l S P a) (ha : 0 < a)
    (hcap : WindowPairCap P a) (s : ℝ) (K j : ℕ) (hK : 1 ≤ K) (hs : s ≤ 1 / 2)
    (hbottom : s ≤ ((K : ℝ) + 1) * a) :
    P s ≤ max ((K : ℝ) * a / 4)
      (max (s / 2 - 1 / 4 + ((K : ℝ) + j) * a / 4)
        (s / 2 - ((K : ℝ) + j - 1) * a / 4)) := by
  let v := 2 * s - 1 / 2 - ((K : ℝ) - 1 / 2) * a
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  by_cases hv : v ≤ 0
  · apply le_max_of_le_left
    have hsum := staggeredWindowSum hP ha.le hcap s s K le_rfl (by linarith) hbottom (by
      dsimp [v] at hv
      linarith)
    linarith
  · apply le_max_of_le_right
    have hshift : v ≤ s := by
      dsimp [v]
      have hprod := mul_nonneg (show 0 ≤ (K : ℝ) - 1 / 2 by linarith) ha.le
      linarith
    have hsum := staggeredWindowSum hP ha.le hcap s (s - v) K (by linarith [lt_of_not_ge hv])
      (by linarith) hbottom (by dsimp [v]; ring_nf; linarith)
    have href := reflectedShell_minimum hP ha j (s := s) (t := s - v) (by linarith)
      (by linarith [lt_of_not_ge hv])
    rcases le_total ((1 - (j : ℝ) * a) / 2 - (s - v)) (s - (1 - (j : ℝ) * a) / 2) with h | h
    · rw [max_eq_right h] at href
      exact le_max_of_le_left (by linarith)
    · rw [max_eq_left h] at href
      dsimp [v] at hsum href
      exact le_max_of_le_right (by linarith)

/-- The overlapping-window bound at its clipped top cutoff. -/
theorem overlappingWindows (hP : StandingProfile l S P a) (ha : 0 < a)
    (hcap : WindowPairCap P a) (s : ℝ) (K : ℕ) (hK : 1 ≤ K) (hs₀ : 0 ≤ s)
    (hs : s ≤ 1 / 2)
    (hbottom : min s ((1 + (2 * (K : ℝ) - 1) * a) / 4) ≤ ((K : ℝ) + 1) * a) :
    let τ := min s ((1 + (2 * (K : ℝ) - 1) * a) / 4)
    P τ ≤ (K : ℝ) * a / 4 ∧ P s ≤ (K : ℝ) * a / 4 + (s - τ) ∧
      ∀ j : ℕ, let c := (1 - (j : ℝ) * a) / 2
        P s ≤ (K : ℝ) * a / 4 + max (c - τ) (s - c) := by
  let τ := min s ((1 + (2 * (K : ℝ) - 1) * a) / 4)
  change P τ ≤ _ ∧ P s ≤ _ ∧ _
  have hτs : τ ≤ s := min_le_left _ _
  have hτcap : τ ≤ (1 + (2 * (K : ℝ) - 1) * a) / 4 := min_le_right _ _
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hτ₀ : 0 ≤ τ :=
    le_min hs₀ (by positivity [(show 0 ≤ 2 * (K : ℝ) - 1 by linarith)])
  have hτ := windowBound hP ha.le hcap τ K (by linarith) hbottom (by linarith)
  refine ⟨hτ, ?_, fun j => ?_⟩
  · linarith [profile_sub_le hP.toIsProfile hτs]
  · dsimp only
    linarith [reflectedShell_minimum hP ha j hτ₀ hτs]

end Erdos361
