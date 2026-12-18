module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.PairCapAssembly
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Labels for anchor A1

The ranges of anchor A1 project the window residues modulo the least positive member to a
stabilizer quotient `ZMod e` and work with labels there. Once every label of a set `F` is filled
from `(1 - g) n`, a prefix member `z ≤ m n` with `m ≤ g` cannot have its complement `n - z` in a
label of `F`, since then `n ∈ S`. The prefix through `m n` lies in the labels `r` with
`b - r ∉ F`, where `b` is the label of the targets, and each such label has at most
`(m - λ) n / e + O(1)` members above a floor of scale `λ`. -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset)
open scoped Pointwise

namespace Erdos361.A1

open Shared

/-- A word of four slots sums to the sum of its two halves. -/
theorem sumFinset_four {G : Type} [AddCommMonoid G] [DecidableEq G] (A : Fin 4 → Finset G) :
    sumFinset A = (A 0 + A 1) + (A 2 + A 3) := by
  ext x
  rw [OpenMathAgents.mem_sumFinset_iff, Finset.mem_add]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f 0 + f 1, Finset.add_mem_add (hf 0) (hf 1), f 2 + f 3,
      Finset.add_mem_add (hf 2) (hf 3), ?_⟩
    rw [Fin.sum_univ_four, add_assoc, add_assoc, add_assoc]
  · rintro ⟨c, hc, d, hd, rfl⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_add.mp hc
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp hd
    refine ⟨![c₁, c₂, d₁, d₂], fun i => by fin_cases i <;> assumption, ?_⟩
    rw [Fin.sum_univ_four]
    simp [add_assoc]

/-- A natural number of any label modulo `e` lies in `[H, H + e)` for every real `H ≥ 0`. -/
theorem exists_label_ge {e : ℕ} (he : 0 < e) (H : ℝ) (hH : 0 ≤ H) (α : ZMod e) :
    ∃ w : ℕ, (w : ZMod e) = α ∧ H ≤ w ∧ (w : ℝ) < H + e := by
  obtain ⟨w, hwα, hlo, hhi⟩ := exists_windowStart he ⌈H⌉₊ 1 α
  have hw0 : 0 ≤ w := by omega
  refine ⟨w.toNat, ?_, ?_, ?_⟩
  · rw [← hwα, ← Int.cast_natCast, Int.toNat_of_nonneg hw0]
  · have h₁ : ((⌈H⌉₊ : ℕ) : ℤ) ≤ w := by omega
    have h₂ : ((⌈H⌉₊ : ℕ) : ℝ) ≤ (w.toNat : ℝ) := by
      exact_mod_cast (show ⌈H⌉₊ ≤ w.toNat by omega)
    exact (Nat.le_ceil H).trans h₂
  · have h₁ : w.toNat + 1 ≤ ⌈H⌉₊ + e := by omega
    have h₂ : ((w.toNat : ℕ) : ℝ) + 1 ≤ (⌈H⌉₊ : ℝ) + e := by exact_mod_cast h₁
    have h₃ := Nat.ceil_lt_add_one hH
    linarith

/-- **Sums of tails.** If every label of `C` is filled from `h n`, then every label of `C + C`
is filled from `(2h + η) n` for each `η > 0`. -/
theorem tails_add {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {C : Finset (ZMod e)}
    {h η : ℝ} (hl : (U : Filter ℕ) ≤ atTop) (he0 : 0 < e) (hh : 0 ≤ h) (hη : 0 < η)
    (htail : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ C → h * n ≤ z → z ∈ S n) :
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ C + C → (2 * h + η) * n ≤ z → z ∈ S n := by
  filter_upwards [htail, hl (eventually_ge_atTop ⌈(e : ℝ) / η⌉₊)] with n hn hN z hz hzh
  have hgap : (e : ℝ) ≤ η * n := by
    have h₁ : (e : ℝ) / η ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hη] at h₁
    linarith
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hγ⟩ := Finset.mem_add.mp hz
  have hH : 0 ≤ h * n := mul_nonneg hh (Nat.cast_nonneg n)
  obtain ⟨w, hwγ, hwlo, hwhi⟩ := exists_label_ge he0 (h * n) hH γ₁
  have hwz : w ≤ z := by exact_mod_cast (show (w : ℝ) ≤ z by linarith)
  have h₁ := hn w (by rw [hwγ]; exact hγ₁) hwlo
  have h₂ := hn (z - w) (by rw [Nat.cast_sub hwz, hwγ, ← hγ, add_sub_cancel_left]; exact hγ₂)
    (by rw [Nat.cast_sub hwz]; linarith)
  have := (S n).add_mem h₁ h₂
  rwa [Nat.add_sub_cancel' hwz] at this

/-- A label whose members lie above `F` has at most `(E - F)/e + 1` members through `E`. -/
theorem mul_card_labelMembers_le {S : AddSubmonoid ℕ} {E e : ℕ} {r : ZMod e} (F : ℝ)
    (hF : ∀ z ∈ S, 1 ≤ z → (z : ZMod e) = r → F ≤ z) :
    (e : ℝ) * (labelMembers S E e r).card ≤ max 0 ((E : ℝ) - F + e) := by
  have := mul_card_le_of_modEq (F := labelMembers S E e r) (A := ⌈F⌉) (B := E)
    (fun z hz => by
      obtain ⟨⟨h1, hzE⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      exact ⟨Int.ceil_le.mpr (by exact_mod_cast hF z hzS h1 hzr), by exact_mod_cast hzE⟩)
    fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
      ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hz').2.2.symm)
  have h₁ : (((e : ℤ) * (labelMembers S E e r).card : ℤ) : ℝ) ≤
      ((max 0 (((E : ℕ) : ℤ) - ⌈F⌉ + e) : ℤ) : ℝ) := by
    exact_mod_cast this
  push_cast at h₁
  refine h₁.trans (max_le_max le_rfl ?_)
  linarith [Int.le_ceil F]

/-- **Counting a prefix by label counts.** Let the members of `S n` in `[1, E n]` have labels in
`Q` modulo `e`, with `E n / n → m`. If `e` times the number of members of label `r ∈ Q` is at most
`g r n`, with `g r n / n → κ r`, then `e P(m) ≤ ∑_{r ∈ Q} κ r`. -/
theorem prefix_le_of_counts {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a m : ℝ}
    {e : ℕ} [NeZero e] (hP : StandingProfile U S P a) (E : ℕ → ℕ)
    (hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 m)) (Q : Finset (ZMod e))
    (hQ : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, 1 ≤ z → z ≤ E n → (z : ZMod e) ∈ Q)
    (g : ZMod e → ℕ → ℝ) (κ : ZMod e → ℝ)
    (hg : ∀ r ∈ Q, Tendsto (fun n => g r n / n) U (𝓝 (κ r)))
    (hcount : ∀ r ∈ Q, ∀ᶠ n : ℕ in U, (e : ℝ) * (labelMembers (S n) (E n) e r).card ≤ g r n) :
    P m * e ≤ ∑ r ∈ Q, κ r := by
  classical
  have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ), (e : ℝ) * semigroupPrefixCard (S n) (E n) ≤
      ∑ r ∈ Q, g r n := by
    filter_upwards [hQ, (Filter.eventually_all_finset Q).mpr hcount] with n hQn hcountn
    -- A label outside `Q` has no members in the prefix.
    have hempty (r : ZMod e) (hr : r ∉ Q) :
        (e : ℝ) * (labelMembers (S n) (E n) e r).card = 0 := by
      rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun z hz => ?_),
        Nat.cast_zero, mul_zero]
      obtain ⟨⟨h1, hzE⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      exact hr (hzr ▸ hQn z hzS h1 hzE)
    rw [← sum_card_labelMembers (S n) (E n) e, Nat.cast_sum, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ Q) fun r _ hr => hempty r hr]
    exact Finset.sum_le_sum hcountn
  have hlim := le_of_eventually_le_div
    (tendsto_mul_div (e : ℝ) (profileAlongCutoffs U S P hP.toIsProfile E m hE))
    ((tendsto_finsetSum Q hg).congr fun n => (Finset.sum_div _ _ _).symm) hbound
  linarith

/-- **Counting a prefix by labels.** Let the members of `S n` in `[1, E n]` have labels in `Q`
modulo `e`, with `E n / n → m`. If the members of label `r` lie above `f r n`, with
`f r n / n → λ r`, then `e P(m) ≤ ∑_{r ∈ Q} (m - λ r)₊`. -/
theorem prefix_le_of_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a m : ℝ}
    {e : ℕ} [NeZero e] (hP : StandingProfile U S P a) (E : ℕ → ℕ)
    (hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 m)) (Q : Finset (ZMod e))
    (hQ : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, 1 ≤ z → z ≤ E n → (z : ZMod e) ∈ Q)
    (f : ZMod e → ℕ → ℝ) (lam : ZMod e → ℝ)
    (hf : ∀ r, Tendsto (fun n => f r n / n) U (𝓝 (lam r)))
    (hlow : ∀ r, ∀ᶠ n : ℕ in U, ∀ z ∈ S n, 1 ≤ z → (z : ZMod e) = r → f r n ≤ z) :
    P m * e ≤ ∑ r ∈ Q, max 0 (m - lam r) := by
  have hconst (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hP.le_atTop
  refine prefix_le_of_counts hP E hE Q hQ (fun r n => max 0 ((E n : ℝ) - f r n + e))
    (fun r => max 0 (m - lam r)) (fun r _ => by
      simpa only [add_zero] using tendsto_max_div (hconst 0)
        (tendsto_add_div (tendsto_sub_div hE (hf r)) (hconst e))) fun r _ => ?_
  -- A label has its members in `[f r n, E n]`.
  filter_upwards [hlow r] with n hlown
  exact mul_card_labelMembers_le (f r n) hlown

/-- **Counting the prefix by labels.** Let every label of `F` be filled from `(1 - g) n`, and
let the targets have label `b`. For `m ≤ g` the prefix through `m n` lies in the labels `r` with
`b - r ∉ F`. If the members of label `r` lie above `f r n`, with `f r n / n → λ r`, then
`e P(m) ≤ ∑ (m - λ r)₊` over those labels. -/
theorem prefix_le_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a m g : ℝ}
    {e : ℕ} [NeZero e] {b : ZMod e} {F : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ F → (1 - g) * n ≤ z → z ∈ S n)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hmg : m ≤ g) (f : ZMod e → ℕ → ℝ) (lam : ZMod e → ℝ)
    (hf : ∀ r, Tendsto (fun n => f r n / n) U (𝓝 (lam r)))
    (hlow : ∀ r, ∀ᶠ n : ℕ in U, ∀ z ∈ S n, 1 ≤ z → (z : ZMod e) = r → f r n ≤ z) :
    P m * e ≤ ∑ r ∈ Finset.univ.filter (fun r : ZMod e => b - r ∉ F), max 0 (m - lam r) := by
  classical
  refine prefix_le_of_labels hP (fun n => ⌊m * n⌋₊)
    (tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hm0))) _ ?_ f
    lam hf hlow
  filter_upwards [hP.omits, hb, htail] with n hnS hbn hn z hzS h1 hzE
  have hzE' : (z : ℝ) ≤ m * n := (Nat.cast_le.mpr hzE).trans (Nat.floor_le (by positivity))
  have hmn : m * n ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) hm1
  have hgm : m * n ≤ g * n := mul_le_mul_of_nonneg_right hmg (Nat.cast_nonneg n)
  have hzn : z ≤ n := by exact_mod_cast hzE'.trans hmn
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hzF => hnS ?_⟩
  have hc := hn (n - z) (by rw [Nat.cast_sub hzn, hbn]; exact hzF)
    (by rw [Nat.cast_sub hzn]; linarith)
  have := (S n).add_mem hc hzS
  rwa [Nat.sub_add_cancel hzn] at this

/-- **Counting the prefix.** With every label of `F` filled from `(1 - g) n` and `a ≤ m ≤ g`,
the prefix through `m n` lies in the labels `r` with `b - r ∉ F`, each with at most
`(m - a) n / e + O(1)` members. -/
theorem prefix_le_card {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a m g : ℝ}
    {e : ℕ} [NeZero e] {b : ZMod e} {F : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ F → (1 - g) * n ≤ z → z ∈ S n)
    (ha0 : 0 ≤ a) (ham : a ≤ m) (hm1 : m ≤ 1) (hmg : m ≤ g) :
    P m * e ≤ (Finset.univ.filter fun r : ZMod e => b - r ∉ F).card * (m - a) := by
  have := prefix_le_labels hP hb htail (ha0.trans ham) hm1 hmg
    (fun _ n => (leastPositive (S n) : ℝ)) (fun _ => a) (fun _ => hP.scale)
    fun _ => Eventually.of_forall fun n z hz h1 _ => by
      exact_mod_cast (Nat.sInf_le ⟨h1, hz⟩ : leastPositive (S n) ≤ z)
  rwa [Finset.sum_const, nsmul_eq_mul, max_eq_right (by linarith)] at this

/-- The labels `r` with `b - r ∉ F` number `e - |F|`. -/
theorem card_filter_sub_notMem {e : ℕ} [NeZero e] (b : ZMod e) (F : Finset (ZMod e)) :
    (Finset.univ.filter fun r : ZMod e => b - r ∉ F).card = e - F.card := by
  classical
  have h₁ : (Finset.univ.filter fun r : ZMod e => b - r ∈ F) = F.image (b - ·) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hr => ⟨b - r, hr, sub_sub_cancel b r⟩, fun ⟨f, hf, hfr⟩ => hfr ▸ by
      rwa [sub_sub_cancel]⟩
  have h₂ := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun r : ZMod e => b - r ∈ F)
  rw [h₁, Finset.card_image_of_injective _ sub_right_injective, Finset.card_univ,
    ZMod.card] at h₂
  omega

/-- **Counting a layer by labels.** Let every label of `F` be filled from `(1 - g) n`, and let
the targets have label `b`. For `0 ≤ l ≤ m ≤ min g 1` the members in `(l n, m n]` lie in the
labels `r` with `b - r ∉ F`, each with at most `(m - l) n / e + 1` members. -/
theorem layer_le_card {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a l m g : ℝ}
    {e : ℕ} [NeZero e] {b : ZMod e} {F : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod e) ∈ F → (1 - g) * n ≤ z → z ∈ S n)
    (hl0 : 0 ≤ l) (hlm : l ≤ m) (hm1 : m ≤ 1) (hmg : m ≤ g) :
    (P m - P l) * e ≤ (Finset.univ.filter fun r : ZMod e => b - r ∉ F).card * (m - l) := by
  classical
  set A := Finset.univ.filter fun r : ZMod e => b - r ∉ F
  have hm0 : 0 ≤ m := hl0.trans hlm
  have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ), (e : ℝ) * ((semigroupPrefixCard (S n) ⌊m * n⌋₊ : ℝ) -
      semigroupPrefixCard (S n) ⌊l * n⌋₊) ≤ A.card * (((⌊m * n⌋₊ : ℝ) - ⌊l * n⌋₊) + e) := by
    filter_upwards [hP.omits, hb, htail] with n hnS hbn hn
    have hle : ⌊l * n⌋₊ ≤ ⌊m * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlm (Nat.cast_nonneg n))
    rw [semigroupPrefixCard_eq_add (S n) hle, Nat.cast_add, add_sub_cancel_left]
    -- The members of the layer have labels in `A`.
    have hmaps : ∀ z ∈ (Finset.Ioc ⌊l * n⌋₊ ⌊m * n⌋₊).filter (· ∈ S n), (z : ZMod e) ∈ A := by
      intro z hz
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      have hzE' : (z : ℝ) ≤ m * n :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hzI).2).trans (Nat.floor_le (by positivity))
      have hmn : m * n ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) hm1
      have hgm : m * n ≤ g * n := mul_le_mul_of_nonneg_right hmg (Nat.cast_nonneg n)
      have hzn : z ≤ n := by exact_mod_cast hzE'.trans hmn
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hzF => hnS ?_⟩
      have hc := hn (n - z) (by rw [Nat.cast_sub hzn, hbn]; exact hzF)
        (by rw [Nat.cast_sub hzn]; linarith)
      have := (S n).add_mem hc hzS
      rwa [Nat.sub_add_cancel hzn] at this
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, Finset.mul_sum]
    -- Each label has at most `(E_m - E_l)/e + 1` members in the layer.
    have hlabel (r : ZMod e) : (e : ℝ) * (((Finset.Ioc ⌊l * n⌋₊ ⌊m * n⌋₊).filter (· ∈ S n)).filter
        fun z : ℕ => (z : ZMod e) = r).card ≤ ((⌊m * n⌋₊ : ℝ) - ⌊l * n⌋₊) + e := by
      have h := mul_card_le_of_modEq (A := (⌊l * n⌋₊ : ℤ) + 1) (B := ⌊m * n⌋₊)
        (F := ((Finset.Ioc ⌊l * n⌋₊ ⌊m * n⌋₊).filter (· ∈ S n)).filter
          fun z : ℕ => (z : ZMod e) = r) (e := e) (fun z hz => by
          obtain ⟨hz, -⟩ := Finset.mem_filter.mp hz
          have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1
          constructor <;> omega)
        fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
          ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm)
      have h' : (((e : ℤ) * (((Finset.Ioc ⌊l * n⌋₊ ⌊m * n⌋₊).filter (· ∈ S n)).filter
          fun z : ℕ => (z : ZMod e) = r).card : ℤ) : ℝ) ≤
          ((max 0 ((⌊m * n⌋₊ : ℤ) - (⌊l * n⌋₊ + 1) + e) : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      have hle' : ((⌊l * n⌋₊ : ℕ) : ℝ) ≤ ⌊m * n⌋₊ := by exact_mod_cast hle
      refine h'.trans (max_le (by linarith) (by linarith))
    calc ∑ r ∈ A, (e : ℝ) * (((Finset.Ioc ⌊l * n⌋₊ ⌊m * n⌋₊).filter (· ∈ S n)).filter
          fun z : ℕ => (z : ZMod e) = r).card
        ≤ ∑ _r ∈ A, (((⌊m * n⌋₊ : ℝ) - ⌊l * n⌋₊) + e) := Finset.sum_le_sum fun r _ => hlabel r
      _ = A.card * (((⌊m * n⌋₊ : ℝ) - ⌊l * n⌋₊) + e) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hfloor (y : ℝ) (hy : 0 ≤ y) : Tendsto (fun n : ℕ => (⌊y * n⌋₊ : ℝ) / n) U (𝓝 y) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hy))
  have hPm : Tendsto (fun n => (semigroupPrefixCard (S n) ⌊m * n⌋₊ : ℝ) / n) U (𝓝 (P m)) :=
    hP.tendsto m
  have hPl : Tendsto (fun n => (semigroupPrefixCard (S n) ⌊l * n⌋₊ : ℝ) / n) U (𝓝 (P l)) :=
    hP.tendsto l
  have hconst : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  have hlim := le_of_eventually_le_div (tendsto_mul_div (e : ℝ) (tendsto_sub_div hPm hPl))
    (tendsto_mul_div (A.card : ℝ)
      (tendsto_add_div (tendsto_sub_div (hfloor m hm0) (hfloor l hl0)) hconst)) hbound
  linarith

end Erdos361.A1
