module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.ConsecutiveTriple
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.OrderNine
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The repeated-slot triples

In the four-window range the triples `(t₀, t₁, t₁)` and `(t₀, t₀, t₂)` carry `U₁ = z₀ + 2 z₁`
and `U₂ = 2 z₀ + z₂`. If one carries `a + δ` with `δ > 0`, `Shared.saturatedTriple` gives an
order `e ≥ 8` not dividing the class `D`, and a short support of rank `k` with `3 k ≤ e + 1`.

* At `e = 8` all three supports are one set `{0, α, β}` with `α, β` odd. Each odd label reaches
  the target in four copies, so prime projection caps its members, and packing caps label zero.
  The count gives `P(s) ≤ B`.
* At `e ≥ 9` the short donor below `t₃ = s - 3 a` lies in the short support, and packing with
  purity gives `e p ≤ W + (k - 1)(W - (H₄ - a) - e δ)₊`. This caps `δ` by an affine function
  of `p` that increases with `k`; at `e = 9` the rank `k = 3` is excluded. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared
open OpenMathAgents (sumFinset)

/-- The rank cap of the short support at order `e`: `2` at `e = 9`, else `⌊(e + 1)/3⌋`. -/
def repeatRank (e : ℕ) : ℕ := if e = 9 then 2 else (e + 1) / 3

/-- The deficit cap at order `e`, with `W = s - 4 a`, `H₄ - a = 1 - 3 s + 3 a` and
`k = repeatRank e`: `(k W - e p)/(e (k - 1)) - (H₄ - a)/e`. -/
noncomputable def repeatDeficit (s a p : ℝ) (e : ℕ) : ℝ :=
  ((repeatRank e : ℝ) * (s - 4 * a) - e * p) / (e * ((repeatRank e : ℝ) - 1)) -
    (1 - 3 * s + 3 * a) / e

/-- The deficit cap at orders `e ≥ 32`: `((33/32) W - 3 p)/30`. -/
noncomputable def repeatLargeDeficit (W p : ℝ) : ℝ := ((33 / 32) * W - 3 * p) / 30

/-- The repeated-slot and five-slot orders below 32 at the class `D`: `9 ≤ e ≤ 31`, `e ∤ D`. -/
def repeatOrders (D : ℕ) : Finset ℕ := (Finset.Icc 9 31).filter fun e => ¬ e ∣ D

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Packing with purity rearranged.** If `W < e p` and
`e p ≤ W + (k - 1)(W - c - e δ)₊` with `c ≥ 0`, then for every real `K ≥ k`,
`(K - 1) e δ ≤ K W - e p - (K - 1) c` with `K > 1`. -/
theorem deficit_le_of_packing {e K W c p δ : ℝ} {k : ℕ} (hW : W < e * p) (hkK : (k : ℝ) ≤ K)
    (hpack : e * p ≤ W + ((k : ℝ) - 1) * max 0 (W - c - e * δ)) :
    0 < K - 1 ∧ (K - 1) * (e * δ) ≤ K * W - e * p - (K - 1) * c := by
  have hX : 0 ≤ max 0 (W - c - e * δ) := le_max_left _ _
  have hk1 : 0 < (k : ℝ) - 1 := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hX]
  have hXpos : 0 < W - c - e * δ := by
    by_contra! h
    rw [max_eq_left h] at hpack
    linarith
  rw [max_eq_right hXpos.le] at hpack
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- **The short donor in a longer support.** Let rows through `T n` with `T n / n → τ` have
support `Γ ∋ 0` modulo `e`, and let members of nonzero label exceed `η n - θ n`. For a
cutoff `0 ≤ t < τ` with `t ≤ 1`, `e P(t) ≤ (t - a)₊ + (|Γ| - 1)(t - η)₊`. -/
theorem mul_profile_le_of_support (hP : StandingProfile U S P a) {y : ℕ → ℕ} {e : ℕ}
    (he : 0 < e) {Γ : Finset (ZMod e)} (hΓ : (0 : ZMod e) ∈ Γ) {T : ℕ → ℕ} {τ t η : ℝ}
    {θ : ℕ → ℝ} (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 τ)) (ht : 0 ≤ t) (htτ : t < τ)
    (ht1 : t ≤ 1) (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (hsupp : ∀ᶠ n in U, e ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = Γ)
    (hpure : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ n → (z : ZMod e) ≠ 0 → η * n - θ n < z) :
    e * P t ≤ max 0 (t - a) + ((Γ.card : ℝ) - 1) * max 0 (t - η) := by
  have hl := hP.le_atTop
  have hfloor : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hbelow : ∀ᶠ n : ℕ in U, ⌊t * (n : ℝ)⌋₊ ≤ T n ∧ ⌊t * (n : ℝ)⌋₊ ≤ n := by
    filter_upwards [hfloor.eventually (gt_mem_nhds (show t < (t + τ) / 2 by linarith)),
      hT.eventually (lt_mem_nhds (show (t + τ) / 2 < τ by linarith)),
      hl (eventually_gt_atTop 0)] with n h₁ h₂ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h₃ := (div_lt_div_iff_of_pos_right hn').mp (h₁.trans h₂)
    refine ⟨by exact_mod_cast h₃.le, Nat.floor_le_of_le ?_⟩
    nlinarith
  refine mul_profile_le_of_labels hP he hΓ hfloor hθ ?_ ?_
  · filter_upwards [hsupp, hbelow] with n hn hb z hz _ hzT
    have : ZMod.cast (z : ZMod (y n)) ∈ Γ := by
      rw [← hn.2]
      exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz (hzT.trans hb.1))
    rwa [ZMod.cast_natCast hn.1] at this
  · filter_upwards [hpure, hbelow] with n hn hb z hz _ hzT hz0
    exact hn z hz (hzT.trans hb.2) hz0

/-- **Labels modulo eight with fourfold target.** Take cutoffs `T n` with `T n / n → s ≥ a`. If
every positive member through `T n` eventually has its label modulo 8 in `Γ ∋ 0`, and eventually
`n ≡ 4 γ` modulo 8 for every nonzero `γ ∈ Γ`, then under `s - a ≤ max (4 s - 1) (1 - 4 a)`
packing at label zero and prime projection at the other labels give
`P(s) ≤ (s - a)/8 + (|Γ| - 1) max (s - 1/4) (1/4 - a) / 8`. -/
theorem profile_le_of_orderEight_labels (hP : StandingProfile U S P a) {s : ℝ} (has : a ≤ s)
    {T : ℕ → ℕ} (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s))
    {Γ : Finset (ZMod 8)} (h0 : (0 : ZMod 8) ∈ Γ)
    (hlabel : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T n → (z : ZMod 8) ∈ Γ)
    (hfour : ∀ γ ∈ Γ, γ ≠ 0 → ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 * γ)
    (hdiam : s - a ≤ max (4 * s - 1) (1 - 4 * a)) :
    P s ≤ (s - a) / 8 + ((Γ.card : ℝ) - 1) * (max (s - 1 / 4) (1 / 4 - a) / 8) := by
  classical
  have hl := hP.le_atTop
  set R := max (s - 1 / 4) (1 / 4 - a) / 8 with hRdef
  have hR0 : 0 ≤ R := by
    have : 0 ≤ max (s - 1 / 4) (1 / 4 - a) := by
      by_contra! h
      have h₁ := max_lt_iff.mp h
      linarith [h₁.1, h₁.2]
    positivity
  set x : ℕ → ℕ := fun n => leastPositive (S n)
  set X : ZMod 8 → ℕ → Finset ℕ := fun γ n =>
    (prefixMembers (S n) (T n)).filter fun z => (z : ZMod 8) = γ
  have hXmem {γ : ZMod 8} {n z : ℕ} (hz : z ∈ X γ n) :
      x n ≤ z ∧ z ≤ T n ∧ z ∈ S n ∧ (z : ZMod 8) = γ := by
    obtain ⟨hzP, hzγ⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨hz1, hzT⟩, hzS⟩ := mem_prefixMembers.mp hzP
    exact ⟨Nat.sInf_le ⟨hz1, hzS⟩, hzT, hzS, hzγ⟩
  -- Each nonzero label carries at most `R n + o(n)` members.
  have hnonzero : ∀ γ ∈ Γ, γ ≠ 0 → ∀ ε > 0, ∀ᶠ n in U, ((X γ n).card : ℝ) / n ≤ R + ε := by
    intro γ hγ hγ0 ε hε
    rcases Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun n => (X γ n).eq_empty_or_nonempty) with hemp | hne
    · filter_upwards [hemp] with n hn
      rw [hn, Finset.card_empty, Nat.cast_zero, zero_div]
      linarith
    set Y : Fin 4 → ℕ → Finset ℕ := fun _ n => (X γ n).image (· / 8)
    set θ : ℕ → ℝ := fun n => (|(x n : ℝ) - a * n| + |(T n : ℝ) - s * n|) / 8 + 1
    set τ : ℕ → ℕ := fun n => (n - 4 * γ.val) / 8
    have hθ : Tendsto (fun n => θ n / n) U (𝓝 0) := by
      have h₁ : Tendsto (fun n : ℕ => (|(x n : ℝ) / n - a| + |(T n : ℝ) / n - s|) / 8 +
          1 / (n : ℝ)) U (𝓝 ((|a - a| + |s - s|) / 8 + 0)) :=
        ((((hP.scale.sub tendsto_const_nhds).abs).add ((hT.sub tendsto_const_nhds).abs)).div_const
          8).add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl)
      simp only [sub_self, abs_zero, add_zero, zero_div] at h₁
      refine h₁.congr' ?_
      filter_upwards [hl (eventually_gt_atTop 0)] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [show (x n : ℝ) / n - a = ((x n : ℝ) - a * n) / n by field_simp,
        show (T n : ℝ) / n - s = ((T n : ℝ) - s * n) / n by field_simp, abs_div, abs_div,
        abs_of_pos hn']
      simp only [θ]
      field_simp
    have hτ : Tendsto (fun n => (τ n : ℝ) / n) U (𝓝 (1 / 8)) := by
      refine tendsto_div_of_abs_sub_le (K := 5) hl (Eventually.of_forall fun n => ?_)
      have hv := ZMod.val_lt γ
      have h₁ : 8 * τ n ≤ n ∧ n ≤ 8 * τ n + 36 := by
        simp only [τ]
        omega
      have h₂ : (8 * τ n : ℝ) ≤ n := by exact_mod_cast h₁.1
      have h₃ : (n : ℝ) ≤ 8 * τ n + 36 := by exact_mod_cast h₁.2
      rw [abs_sub_le_iff]
      constructor <;> linarith
    have hX : ∀ i, ∀ᶠ n in U, (Y i n).Nonempty ∧
        ∀ w ∈ Y i n, a / 8 * n - θ n ≤ w ∧ (w : ℝ) ≤ s / 8 * n + θ n := by
      intro _
      filter_upwards [hne] with n hn
      refine ⟨hn.image _, fun w hw => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hxz, hzT, -, -⟩ := hXmem hz
      have h₁ : z ≤ 8 * (z / 8) + 7 ∧ 8 * (z / 8) ≤ z := by omega
      have h₂ : (z : ℝ) ≤ 8 * (z / 8 : ℕ) + 7 := by exact_mod_cast h₁.1
      have h₃ : (8 * (z / 8 : ℕ) : ℝ) ≤ z := by exact_mod_cast h₁.2
      have h₄ : (x n : ℝ) ≤ z := by exact_mod_cast hxz
      have h₅ : (z : ℝ) ≤ T n := by exact_mod_cast hzT
      have h₆ := neg_abs_le ((x n : ℝ) - a * n)
      have h₇ := le_abs_self ((T n : ℝ) - s * n)
      have h₈ := abs_nonneg ((x n : ℝ) - a * n)
      have h₉ := abs_nonneg ((T n : ℝ) - s * n)
      constructor <;> simp only [θ] <;> linarith
    have hmiss : ∀ᶠ n in U, τ n ∉ sumFinset (fun i => Y i n) := by
      filter_upwards [hfour γ hγ hγ0, hP.omits, hl (eventually_ge_atTop 28)] with n hn hnS hn28
        hmem
      rw [OpenMathAgents.mem_sumFinset_iff] at hmem
      obtain ⟨f, hf, hfsum⟩ := hmem
      choose g hg hgf using fun i => Finset.mem_image.mp (hf i)
      have hmod (i : Fin 4) : g i % 8 = γ.val := by
        rw [← (hXmem (hg i)).2.2.2, ZMod.val_natCast]
      have hn8 : n % 8 = (4 * γ.val) % 8 := by
        have : ((n : ℕ) : ZMod 8) = ((4 * γ.val : ℕ) : ZMod 8) := by
          rw [hn]
          push_cast
          rw [ZMod.natCast_zmod_val]
        exact (ZMod.natCast_eq_natCast_iff' n (4 * γ.val) 8).mp this
      have hv := ZMod.val_lt γ
      rw [Fin.sum_univ_four, ← hgf 0, ← hgf 1, ← hgf 2, ← hgf 3] at hfsum
      have h₀ := hmod 0
      have h₁ := hmod 1
      have h₂ := hmod 2
      have h₃ := hmod 3
      have hsum : g 0 + g 1 + g 2 + g 3 = n := by
        simp only [τ] at hfsum
        omega
      have hgS : g 0 + g 1 + g 2 + g 3 ∈ S n :=
        (S n).add_mem ((S n).add_mem ((S n).add_mem (hXmem (hg 0)).2.2.1 (hXmem (hg 1)).2.2.1)
          (hXmem (hg 2)).2.2.1) (hXmem (hg 3)).2.2.1
      rw [hsum] at hgS
      exact hnS hgS
    have hdiam' : ∀ i : Fin 4, (fun _ => s / 8 : Fin 4 → ℝ) i - (fun _ => a / 8 : Fin 4 → ℝ) i ≤
        max (∑ j, (fun _ => s / 8 : Fin 4 → ℝ) j - 1 / 8)
          (1 / 8 - ∑ j, (fun _ => a / 8 : Fin 4 → ℝ) j) := by
      intro _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases le_max_iff.mp hdiam with h | h
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    have hpp := primeProjection U 4 Y (fun _ => a / 8) (fun _ => s / 8) θ τ (1 / 8) hl
      (by norm_num) (fun _ => by linarith) hθ hX hτ hmiss hdiam' (4 * ε) (by linarith)
    filter_upwards [hpp, hl (eventually_gt_atTop 0)] with n hn hnpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hcard : (Y 0 n).card = (X γ n).card := by
      refine Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ h => ?_
      have h₁ := (hXmem hz₁).2.2.2
      have h₂ := (hXmem hz₂).2.2.2
      have h₁' : z₁ % 8 = γ.val := by rw [← h₁, ZMod.val_natCast]
      have h₂' : z₂ % 8 = γ.val := by rw [← h₂, ZMod.val_natCast]
      omega
    have hsumY : ∑ i : Fin 4, ((Y i n).card : ℝ) = 4 * (X γ n).card := by
      have h : ∀ i : Fin 4, (Y i n).card = (X γ n).card := fun _ => hcard
      simp only [Fin.sum_univ_four, h]
      ring
    rw [hsumY] at hn
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hn
    have hmax : max (4 * (s / 8) - 1 / 8) (1 / 8 - 4 * (a / 8)) ≤ 4 * R := by
      rw [hRdef]
      refine max_le ?_ ?_
      · have := le_max_left (s - 1 / 4) (1 / 4 - a)
        linarith
      · have := le_max_right (s - 1 / 4) (1 / 4 - a)
        linarith
    rw [div_le_iff₀ hn'] at hn ⊢
    nlinarith
  -- Count the prefix by labels.
  have hcount := profileAlongCutoffs U S P hP.toIsProfile T s hT
  have hΓ1 : 1 ≤ Γ.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hΓ1' : (1 : ℝ) ≤ Γ.card := by exact_mod_cast hΓ1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / Γ.card := by positivity
  have hall : ∀ᶠ n in U, ∀ γ ∈ Γ.erase 0, ((X γ n).card : ℝ) / n ≤ R + ε / Γ.card :=
    (Filter.eventually_all_finset _).mpr fun γ hγ =>
      hnonzero γ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ) _ hε'
  have hsmall : Tendsto (fun n : ℕ => (8 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ)).mono_left hl
  have hrhs : Tendsto (fun n => (max 0 ((T n : ℝ) / n - (x n : ℝ) / n) + 8 / n) / 8 +
      ((Γ.card : ℝ) - 1) * (R + ε / Γ.card)) U
      (𝓝 ((max 0 (s - a) + 0) / 8 + ((Γ.card : ℝ) - 1) * (R + ε / Γ.card))) :=
    (((tendsto_const_nhds.max (hT.sub hP.scale)).add hsmall).div_const 8).add tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto hcount hrhs (by
    filter_upwards [hlabel, hall, hl (eventually_gt_atTop 0)] with n hln hn hnpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ => (z : ZMod 8))
      (s := prefixMembers (S n) (T n)) (t := Γ) fun z hz => by
        obtain ⟨⟨hz1, hzT⟩, hzS⟩ := mem_prefixMembers.mp hz
        exact hln z hzS hz1 hzT
    rw [← Finset.add_sum_erase _ _ h0] at hfib
    rw [← card_prefixMembers, hfib]
    change ((((X 0 n).card + ∑ γ ∈ Γ.erase 0, (X γ n).card : ℕ) : ℝ) / n ≤ _)
    -- Label zero.
    have h₀ := card_mul_le_of_same_label (by norm_num : 0 < 8) (X 0 n) 0 (lo := x n)
      (hi := T n) fun z hz => by
        obtain ⟨hxz, hzT, -, hz0⟩ := hXmem hz
        exact ⟨hxz, hzT, hz0⟩
    have h₀' : ((8 * (X 0 n).card : ℕ) : ℝ) ≤ ((T n - x n : ℕ) : ℝ) + 8 := by exact_mod_cast h₀
    have hsub : ((T n - x n : ℕ) : ℝ) ≤ max 0 ((T n : ℝ) - x n) := by
      rcases le_total (x n) (T n) with h | h
      · rw [Nat.cast_sub h]
        exact le_max_right _ _
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        exact le_max_left _ _
    -- The other labels.
    have hrest : (∑ γ ∈ Γ.erase 0, ((X γ n).card : ℝ)) ≤
        ((Γ.card : ℝ) - 1) * ((R + ε / Γ.card) * n) := by
      have := Finset.sum_le_sum fun γ hγ => (div_le_iff₀ hn').mp (hn γ hγ)
      rw [Finset.sum_const, Finset.card_erase_of_mem h0, nsmul_eq_mul,
        Nat.cast_sub hΓ1, Nat.cast_one] at this
      exact this
    have hmax : max 0 ((T n : ℝ) - x n) / n = max 0 ((T n : ℝ) / n - (x n : ℝ) / n) := by
      rw [← sub_div, ← max_div_div_right hn'.le, zero_div]
    push_cast
    rw [div_le_iff₀ hn']
    have hm := hmax ▸ (div_mul_cancel₀ (max 0 ((T n : ℝ) - x n)) hn'.ne')
    have hX0 : ((X 0 n).card : ℝ) * 8 ≤ max 0 ((T n : ℝ) - x n) + 8 := by
      push_cast at h₀'
      linarith
    have hexp : ((max 0 ((T n : ℝ) / n - (x n : ℝ) / n) + 8 / n) / 8 +
        ((Γ.card : ℝ) - 1) * (R + ε / Γ.card)) * n =
        (max 0 ((T n : ℝ) - x n) + 8) / 8 + ((Γ.card : ℝ) - 1) * ((R + ε / Γ.card) * n) := by
      rw [← hmax]
      field_simp
    rw [hexp]
    linarith)
  rw [max_eq_right (by linarith), add_zero] at hle
  have hεR : ((Γ.card : ℝ) - 1) * (ε / Γ.card) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- A label modulo eight that is neither `0`, `4` nor a half of `4` reaches `4` in four
copies. -/
private theorem four_mul_eq_four (γ : ZMod 8) (h0 : γ ≠ 0) (h4 : γ ≠ 4) (h2 : γ + γ ≠ 4) :
    4 * γ = 4 := by
  revert h0 h4 h2
  decide +revert

/-- A multiple of four not divisible by eight is `4` modulo eight. -/
private theorem eq_four_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) (h8 : (n : ZMod 8) ≠ 0) :
    (n : ZMod 8) = 4 := by
  obtain ⟨m, rfl⟩ := h4
  push_cast at h8 ⊢
  generalize (m : ZMod 8) = x at h8 ⊢
  revert x
  decide

/-- A multiple of three not divisible by nine is `3` or `6` modulo nine. -/
theorem eq_three_or_six_of_three_dvd {n : ℕ} (h3 : 3 ∣ n) (h9 : (n : ZMod 9) ≠ 0) :
    (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
  obtain ⟨m, rfl⟩ := h3
  push_cast at h9 ⊢
  generalize (m : ZMod 9) = x at h9 ⊢
  revert x
  decide

/-- **Repeated-slot triples.** On eventual multiples of 420 and of `D`, let `t` be
`(s, s - a, s - a)` or `(s, s, s - 2 a)`, carrying `U₁ = z₀ + 2 z₁` or `U₂ = 2 z₀ + z₂`. Under
the stated scale and packing inequalities, with the short donor `p = P(s - 3 a)` and strict
excess `B < P(s)`, the triple carries at most `a`, `a + δ_∞` or `a + δ_e` for some order
`e ∈ repeatOrders D`. -/
theorem repeatedSlot_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {D : ℕ}
    (hD : ∀ᶠ n in U, D ∣ n) (ha : 0 < a) {s B : ℝ} {t : Fin 3 → ℝ}
    (hword : t = ![s, s - a, s - a] ∨ t = ![s, s, s - 2 * a]) (h4a : 4 * a ≤ s)
    (hF5 : 3 * s - 2 * a < 1 + a) (hF10 : s - 4 * a < 9 * P (s - 3 * a)) (hF11 : 0 ≤ 1 - 3 * s + 3 * a)
    (hF15 : s - a ≤ max (4 * s - 1) (1 - 4 * a))
    (hF14 : (s - a) / 8 + 2 * (max (s - 1 / 4) (1 / 4 - a) / 8) ≤ B) (hexcess : B < P s) :
    ∑ i, windowMass P a (t i) ≤ a ∨
      ∑ i, windowMass P a (t i) ≤ a + repeatLargeDeficit (s - 4 * a) (P (s - 3 * a)) ∨
      ∃ e ∈ repeatOrders D,
        ∑ i, windowMass P a (t i) ≤ a + repeatDeficit s a (P (s - 3 * a)) e := by
  classical
  by_contra! hgt
  obtain ⟨hgt, hlarge, hfin⟩ := hgt
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  set p := P (s - 3 * a) with hpdef
  have ht0 : t 0 = s := by rcases hword with rfl | rfl <;> rfl
  have ht21 : t 2 ≤ t 1 := by
    rcases hword with rfl | rfl
    · exact le_rfl
    · show s - 2 * a ≤ s
      linarith
  have ht10 : t 1 ≤ t 0 := by
    rcases hword with rfl | rfl
    · show s - a ≤ s
      linarith
    · exact le_rfl
  have ht2 : s - 2 * a ≤ t 2 := by
    rcases hword with rfl | rfl
    · show s - 2 * a ≤ s - a
      linarith
    · exact le_rfl
  have hsumt : ∑ i, t i = 3 * s - 2 * a := by
    rw [Fin.sum_univ_three]
    rcases hword with rfl | rfl <;> simp <;> ring
  obtain ⟨T, hTle, hTlim, hTbud, hTnest, hR⟩ := inwardTrim U S P y a (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp <;> linarith) (by rw [hsumt]; linarith)
  set δ := ∑ i, windowMass P a (t i) - a with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : ∑ i, windowMass P a (t i) = a + δ := by simp only [δ]; ring
  obtain ⟨e, b, A, θ, he, -, hθ, hev, ⟨hb0, he8⟩, ⟨h0, hcardA, hsumA, hnest⟩, ⟨hholes, -⟩, -,
    hpure⟩ := saturatedTriple U S P a y a δ t T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [hsumt] at hpure
  rw [sumFinset_three] at hsumA
  have hbn : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hev.mono fun n hn => hn.2.1
  have heD : ¬ e ∣ D := fun h => by
    obtain ⟨n, hn, hDn⟩ := (hbn.and hD).exists
    exact hb0 (hn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (h.trans hDn)))
  have h21 : A 2 ⊆ A 1 := hnest 2 1 ht21
  have h10 : A 1 ⊆ A 0 := hnest 1 0 ht10
  have hA : A 1 = A 2 ∨ A 1 = A 0 := by
    rcases hword with rfl | rfl
    · exact Or.inl (Finset.Subset.antisymm (hnest 1 2 (by simp)) h21)
    · exact Or.inr (Finset.Subset.antisymm h10 (hnest 0 1 (by simp)))
  have hc21 := Finset.card_le_card h21
  have hc10 := Finset.card_le_card h10
  rw [Fin.sum_univ_three] at hcardA
  have hb : b ∉ A 0 + A 1 + A 2 := fun h => (hsumA b).mp h rfl
  rcases Nat.lt_or_ge e 9 with he9 | he9
  · -- Order eight: all supports are one set of rank three, with odd nonzero labels.
    obtain rfl : e = 8 := by omega
    have hb4 : b = 4 := by
      obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
      rw [← hn]
      exact eq_four_of_four_dvd ((by norm_num : 4 ∣ 420).trans h420n) (hn ▸ hb0)
    -- All three supports are one set of rank three.
    have hall : A 0 = A 1 ∧ A 1 = A 2 ∧ (A 0).card = 3 := by
      rcases hA with hA | hA
      · -- `U₁`: the two-slot bound gives `|Γ₀| ≤ 4`.
        have hc := two_mul_card_lt_of_holes hP ha he (T := T 0) (s := s) (by linarith)
          (by linarith) hδ (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 0⟩)
          (by rw [← ht0]; exact hR 0) hholes (Eventually.of_forall fun n => by
            rw [Fin.sum_univ_three]
            have h₁ : (0 : ℝ) ≤ ∑ α ∈ A 1, (windowHoles (S n) (y n) 8 (T 1 n) α : ℝ) := by
              positivity
            have h₂ : (0 : ℝ) ≤ ∑ α ∈ A 2, (windowHoles (S n) (y n) 8 (T 2 n) α : ℝ) := by
              positivity
            linarith)
        rw [hA] at hcardA hc10
        have h3 : (A 0).card = 3 := by omega
        refine ⟨(Finset.eq_of_subset_of_card_le h10 (by rw [hA]; omega)).symm, hA, h3⟩
      · -- `U₂`: the half-word bound gives `|Γ₀| ≤ 3`.
        have hb00 : b ∉ A 0 + A 0 := fun h => hb (Finset.mem_add.mpr ⟨b, by rwa [hA], 0, h0 2,
          add_zero b⟩)
        obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
        have hhalf := (halfWordZMod 8 n (A 0) (hn ▸ hb00)).2 (by decide)
          ((even_iff_two_dvd).mpr ((by norm_num : 2 ∣ 420).trans h420n))
        rw [hA] at hcardA hc21
        have h3 : (A 0).card = 3 := by omega
        exact ⟨hA.symm, (Finset.eq_of_subset_of_card_le h21 (by rw [hA]; omega)).symm, h3⟩
    obtain ⟨h01, h12, h3⟩ := hall
    -- Every nonzero label reaches the target in four copies.
    have hfour : ∀ γ ∈ A 0, γ ≠ 0 → ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 * γ := by
      intro γ hγ hγ0
      have hmem (β : ZMod 8) (hβ : β ∈ A 0) : γ + β ≠ 4 := fun h => hb (by
        rw [hb4, ← h, ← h12, ← h01]
        exact Finset.mem_add.mpr ⟨γ + β, Finset.add_mem_add hγ hβ, 0, h01 ▸ h12 ▸ h0 2,
          add_zero _⟩)
      have h4 := four_mul_eq_four γ hγ0 (by simpa using hmem 0 (h0 0)) (hmem γ hγ)
      exact hbn.mono fun n hn => by rw [hn, hb4, h4]
    have hlabel : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T 0 n → (z : ZMod 8) ∈ A 0 := by
      filter_upwards [hev] with n hn z hz _ hzT
      have : ZMod.cast (z : ZMod (y n)) ∈ A 0 := by
        rw [← hn.2.2.1 0]
        exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
      rwa [ZMod.cast_natCast hn.1] at this
    have hle := profile_le_of_orderEight_labels hP (by linarith) (T := T 0)
      (by rw [← ht0]; exact hTlim 0) (h0 0) hlabel hfour hF15
    rw [h3] at hle
    norm_num at hle
    linarith
  -- Orders at least nine: the short donor packs into the short support.
  set k := (A 2).card
  have h3k : 3 * k ≤ e + 1 := by omega
  set c := 1 - 3 * s + 3 * a
  set W := s - 4 * a
  have hW0 : 0 ≤ W := by simp only [W]; linarith
  have hp0 : 0 < p := by linarith
  have hWe : W < e * p := by
    have : (9 : ℝ) ≤ e := by exact_mod_cast he9
    nlinarith
  have hpack := mul_profile_le_of_support hP he (h0 2) (T := T 2) (t := s - 3 * a)
    (hTlim 2) (by linarith) (by linarith) (by linarith) hθ
    (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 2⟩) hpure
  rw [show s - 3 * a - a = W by ring, max_eq_right hW0,
    show s - 3 * a - (1 - (3 * s - 2 * a) + 2 * a + e * δ) = W - c - e * δ by ring] at hpack
  rcases Nat.lt_or_ge e 32 with he32 | he32
  · -- A finite order: the rank is at most `repeatRank e`.
    have hkK : k ≤ repeatRank e := by
      rcases Nat.lt_or_ge e 10 with he10 | he10
      · obtain rfl : e = 9 := by omega
        rw [show repeatRank 9 = 2 from rfl]
        by_contra! hk
        have hk3 : k = 3 := by omega
        rcases hA with hA | hA
        · have hb39 : b = 3 ∨ b = 6 := by
            obtain ⟨n, hn, h420n⟩ := (hbn.and h420).exists
            rw [← hn]
            exact eq_three_or_six_of_three_dvd ((by norm_num : 3 ∣ 420).trans h420n) (hn ▸ hb0)
          refine hb ?_
          rw [hA]
          exact orderNineTripleMem_of_subset (h0 2) hk3 (h21.trans h10) hb39
        · rw [hA] at hcardA
          omega
      · simp only [repeatRank, show e ≠ 9 by omega, ↓reduceIte]
        omega
    have hkK' : (k : ℝ) ≤ (repeatRank e : ℝ) := by exact_mod_cast hkK
    obtain ⟨hK1, hmain⟩ := deficit_le_of_packing hWe hkK' hpack
    have hδle : δ ≤ repeatDeficit s a p e := by
      unfold repeatDeficit
      rw [div_sub_div _ _ (by positivity) he'.ne', le_div_iff₀ (by positivity)]
      nlinarith
    have := hfin e (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he9, by omega⟩, heD⟩)
    linarith
  · -- A large order: substitute `k ≤ (e + 1)/3` and drop the offset.
    have hkK : (k : ℝ) ≤ ((e : ℝ) + 1) / 3 := by
      have : ((3 * k : ℕ) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast h3k
      push_cast at this
      linarith
    obtain ⟨hK1, hmain⟩ := deficit_le_of_packing hWe hkK hpack
    have he32' : (32 : ℝ) ≤ e := by exact_mod_cast he32
    have heδ : 0 < (e : ℝ) * δ := mul_pos he' hδ
    have hc0 : 0 ≤ c := hF11
    have h₁ : 30 * ((e : ℝ) * δ) ≤ ((e : ℝ) + 1) * W - 3 * e * p := by nlinarith
    have h₂ : (e : ℝ) * (30 * δ) ≤ e * ((33 / 32) * W - 3 * p) := by nlinarith
    have h₃ : 30 * δ ≤ (33 / 32) * W - 3 * p := le_of_mul_le_mul_left h₂ he'
    have : δ ≤ repeatLargeDeficit W p := by
      unfold repeatLargeDeficit
      rw [le_div_iff₀ (by norm_num)]
      linarith
    linarith

end Erdos361
