module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Equal slots at order seven

A self-pair `u = v` of the moving half-pair bound at order seven has slot support
`A = {0, c}`, so the half-word is `C = {0, c, 2c}` and the target is `b = 5c` or `b = 6c`. The
rows of `pairExcess_rows` at the tail height `9/20` bound the label masses through `s` except
in one case: `b = 6c` with the labels `c` and `2c` present and `3c` absent. There the words
`cccc` and `2c 2c` have sum labels `4c`, whose complements `2c` lie in `C`, so every member of
label `c` exceeds `n/8` and every member of label `2c` exceeds `n/4`, up to `o(n)`. The sums
of the word `c c 2c 2c`, whose label is the target, therefore exceed `3n/4`, and their
complements of label zero lie below `s n`. The receiver inequality with the zero label then
needs no tail above `s` (`zeroRow_of_large`). In every case `7 P(s) ≤ 3s - 1/2`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T3

open Shared
open OpenMathAgents (sumFinset)

/-- **Receiver inequality for large sums, finite form.** Let labels `w i` sum to the label of
`τ ∉ S`, each present in `[1, E]`, and let every sum of their members up to `τ` have its
complement at most `K ≥ E`. The complements are holes of label zero in `[0, K]`, beside the
members of label zero in `[1, E]`, and the larger sums lie in one class of `(τ, k E]`. -/
theorem zeroReceiver_of_large (S : AddSubmonoid ℕ) (τ E e K k : ℕ) (w : Fin k → ZMod e)
    (hk : 1 ≤ k) (hτ : τ ∉ S) (hsum : ∑ i, w i = (τ : ZMod e))
    (hne : ∀ i, (labelMembers S E e (w i)).Nonempty) (hEK : E ≤ K)
    (hlarge : ∀ σ ∈ sumFinset (fun i => labelMembers S E e (w i)), σ ≤ τ → τ ≤ σ + K) :
    (e : ℤ) * ((labelMembers S E e 0).card + ∑ i, ((labelMembers S E e (w i)).card : ℤ)) ≤
      K + max 0 ((k : ℤ) * E - τ) + k * e := by
  classical
  set X : Fin k → Finset ℕ := fun i => labelMembers S E e (w i) with hXdef
  have hgrow := sumsetGrowth k X hk hne
  have hsig (σ : ℕ) (hσ : σ ∈ sumFinset X) : σ ∈ S ∧ σ ≤ k * E ∧ (σ : ZMod e) = τ := by
    obtain ⟨f, hf, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff X σ).mp hσ
    have hmem (i : Fin k) := mem_labelMembers.mp (hf i)
    refine ⟨S.sum_mem fun i _ => (hmem i).2.1, ?_, ?_⟩
    · calc ∑ i, f i ≤ ∑ _i : Fin k, E := Finset.sum_le_sum fun i _ => (hmem i).1.2
        _ = k * E := by simp
    · rw [← hsum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => (hmem i).2.2
  -- The sums up to `τ` have complements of label zero outside `S`, in `[0, K]`.
  set F₁ := (sumFinset X).filter (fun σ => σ ≤ τ) with hF₁
  set F₂ := (sumFinset X).filter (fun σ => ¬ σ ≤ τ) with hF₂
  have hsplit : F₁.card + F₂.card = (sumFinset X).card :=
    Finset.card_filter_add_card_filter_not _
  set Z := (Finset.Icc 0 K).filter (fun z : ℕ => (z : ZMod e) = 0) with hZ
  set G := (Finset.Icc 0 K).filter (fun z : ℕ => (z : ZMod e) = 0 ∧ z ∉ S) with hG
  have hF₁G : F₁.card ≤ G.card := by
    refine Finset.card_le_card_of_injOn (fun σ => τ - σ) (fun σ hσ => ?_)
      fun σ hσ σ' hσ' hσσ' => ?_
    · have hσX : σ ∈ sumFinset X := (Finset.mem_filter.mp hσ).1
      have hστ : σ ≤ τ := (Finset.mem_filter.mp hσ).2
      obtain ⟨hσS, -, hlab⟩ := hsig σ hσX
      have hlab' : ((τ - σ : ℕ) : ZMod e) = 0 := by
        rw [Nat.cast_sub hστ, hlab, sub_self]
      have hnot : τ - σ ∉ S := fun hmem => hτ (by
        have := S.add_mem hσS hmem
        rwa [Nat.add_sub_cancel' hστ] at this)
      have hK := hlarge σ hσX hστ
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, show τ - σ ≤ K by omega⟩,
        hlab', hnot⟩
    · have h₁ : σ ≤ τ := (Finset.mem_filter.mp hσ).2
      have h₂ : σ' ≤ τ := (Finset.mem_filter.mp hσ').2
      simp only at hσσ'
      omega
  -- The members of label zero lie in `[0, K]` too, and in `S`.
  have hGZ : G.card + (labelMembers S E e 0).card ≤ Z.card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨hzI, hzr, -⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzI, hzr⟩
      · obtain ⟨⟨-, hzE⟩, -, hzr⟩ := mem_labelMembers.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hzr⟩
    · rw [Finset.disjoint_left]
      intro z hzG hzL
      exact (Finset.mem_filter.mp hzG).2.2 (mem_labelMembers.mp hzL).2.1
  have hZcard := mul_card_le_of_modEq (F := Z) (A := 0) (B := K)
    (fun z hz => by
      obtain ⟨hzI, -⟩ := Finset.mem_filter.mp hz
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hzI
      exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩)
    fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
      ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm)
  -- The sums above `τ` lie in one class of `(τ, k E]`.
  have hF₂card := mul_card_le_of_modEq (F := F₂) (A := τ + e) (B := k * E)
    (fun σ hσ => by
      have hσX : σ ∈ sumFinset X := (Finset.mem_filter.mp hσ).1
      have hστ : ¬ σ ≤ τ := (Finset.mem_filter.mp hσ).2
      obtain ⟨-, hσE, hlab⟩ := hsig σ hσX
      refine ⟨?_, by exact_mod_cast hσE⟩
      have hdvd : (e : ℤ) ∣ (σ : ℤ) - (τ : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        push_cast
        rw [hlab]
      have := Int.le_of_dvd (by omega) hdvd
      linarith)
    fun σ hσ σ' hσ' => (ZMod.natCast_eq_natCast_iff σ σ' e).mp
      ((hsig σ (Finset.mem_filter.mp hσ).1).2.2.trans
        (hsig σ' (Finset.mem_filter.mp hσ').1).2.2.symm)
  -- Combine.
  rw [max_eq_right (by omega)] at hZcard
  have hsum' : (∑ i, ((labelMembers S E e (w i)).card : ℤ)) + 1 ≤ F₁.card + F₂.card + k := by
    have hXsum : ∑ i, (X i).card = ∑ i, (labelMembers S E e (w i)).card := rfl
    have : ∑ i, (labelMembers S E e (w i)).card + 1 ≤ F₁.card + F₂.card + k := by omega
    exact_mod_cast this
  have hGZ' : (G.card : ℤ) + (labelMembers S E e 0).card ≤ Z.card := by exact_mod_cast hGZ
  have hF₁G' : (F₁.card : ℤ) ≤ G.card := by exact_mod_cast hF₁G
  have he' : (0 : ℤ) ≤ e := by positivity
  have key := mul_le_mul_of_nonneg_left (show ((labelMembers S E e 0).card : ℤ) +
      ∑ i, ((labelMembers S E e (w i)).card : ℤ) + 1 ≤ Z.card + F₂.card + k by linarith) he'
  have hF₂' : (e : ℤ) * F₂.card ≤ max 0 ((k : ℤ) * E - τ) :=
    hF₂card.trans (le_of_eq (by congr 1; ring))
  linarith

/-- **Receiver inequality for large sums, limiting form.** If the positive labels `w i` sum to
the target label and every sum of their members through `s n` up to `n` has its complement below
`s n`, then `μ 0 + ∑ μ (w i) ≤ s + (k s - 1)₊`, with no tail term for the zero label. -/
theorem zeroRow_of_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {e : ℕ} {b : ZMod e} {μ : ZMod e → ℝ} (hP : StandingProfile U S P a) (hs : 0 < s)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hμ : ∀ r, Tendsto (fun n => (e * (labelMembers (S n) ⌊s * n⌋₊ e r).card : ℝ) / n) U
      (𝓝 (μ r)))
    (k : ℕ) (w : Fin k → ZMod e) (hk : 1 ≤ k) (hw : ∀ i, 0 < μ (w i)) (hwb : ∑ i, w i = b)
    (hlarge : ∀ᶠ n : ℕ in U, ∀ σ ∈ sumFinset (fun i => labelMembers (S n) ⌊s * n⌋₊ e (w i)),
      σ ≤ n → n ≤ σ + ⌊s * n⌋₊) :
    μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1) := by
  have hl := hP.le_atTop
  have hE : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop hs.le).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hconst (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hl
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  -- Labels of positive mass are eventually present.
  have hpresent : ∀ᶠ n : ℕ in (U : Filter ℕ),
      ∀ i, (labelMembers (S n) ⌊s * n⌋₊ e (w i)).Nonempty := by
    rw [eventually_all]
    intro i
    filter_upwards [(hμ (w i)).eventually (lt_mem_nhds (hw i))] with n hn
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ),
      (e : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ e 0).card + ∑ i, (e : ℝ) *
        (labelMembers (S n) ⌊s * n⌋₊ e (w i)).card ≤
      (⌊s * n⌋₊ : ℝ) + max 0 ((k : ℝ) * ⌊s * n⌋₊ - n) + k * e := by
    filter_upwards [hpresent, hP.omits, hb, hlarge] with n hpr hnS hbn hlg
    have key := zeroReceiver_of_large (S n) n ⌊s * n⌋₊ e ⌊s * n⌋₊ k w hk hnS
      (by rw [hwb, hbn]) hpr le_rfl hlg
    have keyR : (e : ℝ) * ((labelMembers (S n) ⌊s * n⌋₊ e 0).card +
        ∑ i, ((labelMembers (S n) ⌊s * n⌋₊ e (w i)).card : ℝ)) ≤
        ⌊s * n⌋₊ + max 0 ((k : ℝ) * ⌊s * n⌋₊ - n) + k * e := by
      exact_mod_cast key
    rw [← Finset.mul_sum]
    linarith
  have hsumlim : Tendsto (fun n => (∑ i, (e : ℝ) *
      (labelMembers (S n) ⌊s * n⌋₊ e (w i)).card) / n) U (𝓝 (∑ i, μ (w i))) :=
    (tendsto_finsetSum _ fun i _ => hμ (w i)).congr fun n => (Finset.sum_div _ _ _).symm
  have := le_of_eventually_le_div (tendsto_add_div (hμ 0) hsumlim)
    (tendsto_add_div (tendsto_add_div hE
      (tendsto_max_div (hconst 0) (tendsto_sub_div (tendsto_mul_div (k : ℝ) hE) hone)))
      (hconst _)) hbound
  simpa using this

/-- Seven is prime, so `ZMod 7` is a field. -/
private instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- A sum over `ZMod 7`, read along the multiples of a nonzero `c`. -/
private theorem sum_seven {μ : ZMod 7 → ℝ} {c : ZMod 7} (hc : c ≠ 0) :
    ∑ r, μ r = μ 0 + μ c + μ (2 * c) + μ (3 * c) + μ (4 * c) + μ (5 * c) + μ (6 * c) := by
  rw [← Fintype.sum_equiv (Equiv.mulRight₀ c hc) (fun j => μ (j * c)) μ (fun _ => rfl),
    show (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, zero_mul, one_mul]
  ring

/-- **Equal slots at order seven**. Let the half pair be a self-pair at
order seven, so its slot support `A ∋ 0` has two labels and `C = A + A`, and let the rows of
`pairExcess_rows` hold at the tail height `9/20`. Then `P(s) ≤ (3s - 1/2)/7` on
`[2/5, 11/24]`. -/
theorem equalSlotSeven_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {e : ℕ} [NeZero e] {b : ZMod e} {A C : Finset (ZMod e)} {θ : ℕ → ℝ} {μ : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (he : e = 7) (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24)
    (hb0 : b ≠ 0) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hA0 : (0 : ZMod e) ∈ A)
    (hCA : C = A + A) (hA : 4 * A.card = e + 1) (hmiss : b ∉ C + C)
    (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → 9 / 20 * n + θ n ≤ z → z ∈ S n)
    (hμ : ∀ r, Tendsto (fun n => (e * (labelMembers (S n) ⌊s * n⌋₊ e r).card : ℝ) / n) U
      (𝓝 (μ r)))
    (hμ0 : ∀ r, 0 ≤ μ r) (hPs : P s * e = ∑ r, μ r) (hempty : ∀ c ∈ C, μ (b - c) = 0)
    (hpack : ∀ r, μ r ≤ s - a)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + 9 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1) + max 0 (9 / 20 - s)) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  classical
  subst he
  have ha0 : 0 ≤ a := ge_of_tendsto hP.scale (Eventually.of_forall fun n => by positivity)
  have hμs (r : ZMod 7) : μ r ≤ s := by linarith [hpack r]
  have hpos (r : ZMod 7) : μ r = 0 ∨ 0 < μ r := (hμ0 r).eq_or_lt.imp Eq.symm id
  -- The slot support is `{0, c}`, so `C` contains `0, c, 2c` and the target is `5c` or `6c`.
  obtain ⟨c, hcA, hc⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) 0
  have hnz (m : ZMod 7) (hm : m ≠ 0 := by decide) : m * c ≠ 0 := mul_ne_zero hm hc
  have hmemC (x y : ZMod 7) (hx : x ∈ A) (hy : y ∈ A) : x + y ∈ C :=
    hCA ▸ Finset.add_mem_add hx hy
  have hC0 : (0 : ZMod 7) ∈ C := by simpa using hmemC 0 0 hA0 hA0
  have hC1 : c ∈ C := by simpa using hmemC 0 c hA0 hcA
  have hC2 : 2 * c ∈ C := by rw [two_mul]; exact hmemC c c hcA hcA
  have hCC (x y : ZMod 7) (hx : x ∈ C) (hy : y ∈ C) : b ≠ x + y :=
    fun h => hmiss (h ▸ Finset.add_mem_add hx hy)
  obtain ⟨j, rfl⟩ : ∃ j : ZMod 7, b = j * c :=
    ⟨b * c⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩
  have hj : j = 5 ∨ j = 6 := by
    have key : ∀ j : ZMod 7, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → j ≠ 4 → j = 5 ∨ j = 6 := by
      decide
    exact key j (fun h => hb0 (by rw [h, zero_mul])) (fun h => hCC c 0 hC1 hC0 (by rw [h]; ring))
      (fun h => hCC (2 * c) 0 hC2 hC0 (by rw [h]; ring))
      (fun h => hCC (2 * c) c hC2 hC1 (by rw [h]; ring))
      (fun h => hCC (2 * c) (2 * c) hC2 hC2 (by rw [h]; ring))
  have h7 : 7 * P s =
      μ 0 + μ c + μ (2 * c) + μ (3 * c) + μ (4 * c) + μ (5 * c) + μ (6 * c) := by
    rw [← sum_seven hc, ← hPs]
    push_cast
    ring
  -- The rows on short words.
  have hii2 (x y : ZMod 7) (hx : x ≠ 0 ∧ 0 < μ x) (hy : y ≠ 0 ∧ 0 < μ y)
      (hC : j * c - (x + y) ∈ C) : μ x + μ y ≤ 2 * s - 11 / 20 := by
    have h := hii 2 ![x, y] (by norm_num) (fun i => by fin_cases i <;> simp [hx, hy])
      (by simpa [Fin.sum_univ_succ] using hC)
    simp [Fin.sum_univ_succ] at h
    linarith
  have hii3 (x : ZMod 7) (hx : x ≠ 0 ∧ 0 < μ x) (hC : j * c - (x + x + x) ∈ C) :
      3 * μ x ≤ 3 * s - 11 / 20 := by
    have h := hii 3 ![x, x, x] (by norm_num) (fun i => by fin_cases i <;> simp [hx])
      (by simpa [Fin.sum_univ_succ, add_assoc] using hC)
    simp [Fin.sum_univ_succ] at h
    linarith
  have hii4 (x : ZMod 7) (hx : x ≠ 0 ∧ 0 < μ x) (hC : j * c - (x + x + x + x) ∈ C) :
      4 * μ x ≤ 4 * s - 11 / 20 := by
    have h := hii 4 ![x, x, x, x] (by norm_num) (fun i => by fin_cases i <;> simp [hx])
      (by simpa [Fin.sum_univ_succ, add_assoc] using hC)
    simp [Fin.sum_univ_succ] at h
    linarith
  have hiii2 (x y : ZMod 7) (hx : x ≠ 0 ∧ 0 < μ x) (hy : y ≠ 0 ∧ 0 < μ y)
      (hb : x + y = j * c) : μ 0 + μ x + μ y ≤ s + 1 / 20 := by
    have h := hiii 2 ![x, y] (by norm_num) (fun i => by fin_cases i <;> simp [hx, hy])
      (by simpa [Fin.sum_univ_succ] using hb)
    simp [Fin.sum_univ_succ] at h
    have h₁ : max 0 (2 * s - 1) = 0 := max_eq_left (by linarith)
    have h₂ : max 0 (9 / 20 - s) ≤ 1 / 20 := max_le (by norm_num) (by linarith)
    linarith
  have hiii3 (x y z : ZMod 7) (hx : x ≠ 0 ∧ 0 < μ x) (hy : y ≠ 0 ∧ 0 < μ y)
      (hz : z ≠ 0 ∧ 0 < μ z) (hb : x + y + z = j * c) :
      μ 0 + μ x + μ y + μ z ≤ 3 * s - 13 / 24 := by
    have h := hiii 3 ![x, y, z] (by norm_num) (fun i => by fin_cases i <;> simp [hx, hy, hz])
      (by simpa [Fin.sum_univ_succ, add_assoc] using hb)
    simp [Fin.sum_univ_succ] at h
    have h₁ : max 0 (3 * s - 1) = 3 * s - 1 := max_eq_right (by linarith)
    have h₂ : max 0 (9 / 20 - s) ≤ 11 / 24 - s := max_le (by linarith) (by linarith)
    linarith
  rcases hj with rfl | rfl
  · -- `b = 5c`: the labels `3c, 4c, 5c` are empty.
    have hz5 : μ (5 * c) = 0 := by simpa using hempty 0 hC0
    have hz4 : μ (4 * c) = 0 := by
      have := hempty c hC1
      rwa [show (5 : ZMod 7) * c - c = 4 * c by ring] at this
    have hz3 : μ (3 * c) = 0 := by
      have := hempty _ hC2
      rwa [show (5 : ZMod 7) * c - 2 * c = 3 * c by ring] at this
    -- The labels `c` and `2c` share `2s - 11/20`.
    have h12 : μ c + μ (2 * c) ≤ 2 * s - 11 / 20 := by
      rcases hpos c with h1 | h1 <;> rcases hpos (2 * c) with h2 | h2
      · linarith
      · have := hii2 (2 * c) (2 * c) ⟨hnz 2, h2⟩ ⟨hnz 2, h2⟩
          (by rw [show (5 : ZMod 7) * c - (2 * c + 2 * c) = c by ring]; exact hC1)
        linarith
      · have := hii3 c ⟨hc, h1⟩
          (by rw [show (5 : ZMod 7) * c - (c + c + c) = 2 * c by ring]; exact hC2)
        linarith
      · exact hii2 c (2 * c) ⟨hc, h1⟩ ⟨hnz 2, h2⟩
          (by rw [show (5 : ZMod 7) * c - (c + 2 * c) = 2 * c by ring]; exact hC2)
    -- The label `6c` pairs with itself onto the target.
    have h06 : μ 0 + μ (6 * c) ≤ s + 1 / 40 := by
      rcases hpos (6 * c) with h6 | h6
      · linarith [hμs 0]
      · have := hiii2 (6 * c) (6 * c) ⟨hnz 6, h6⟩ ⟨hnz 6, h6⟩
          (by rw [← add_mul, show (6 + 6 : ZMod 7) = 5 by decide])
        linarith [hμs 0]
    linarith
  · -- `b = 6c`: the labels `4c, 5c, 6c` are empty.
    have hz6 : μ (6 * c) = 0 := by simpa using hempty 0 hC0
    have hz5 : μ (5 * c) = 0 := by
      have := hempty c hC1
      rwa [show (6 : ZMod 7) * c - c = 5 * c by ring] at this
    have hz4 : μ (4 * c) = 0 := by
      have := hempty _ hC2
      rwa [show (6 : ZMod 7) * c - 2 * c = 4 * c by ring] at this
    rcases hpos (3 * c) with h3 | h3
    · rcases hpos c with h1 | h1 <;> rcases hpos (2 * c) with h2 | h2
      · linarith [hμs 0]
      · have := hii2 (2 * c) (2 * c) ⟨hnz 2, h2⟩ ⟨hnz 2, h2⟩
          (by rw [show (6 : ZMod 7) * c - (2 * c + 2 * c) = 2 * c by ring]; exact hC2)
        linarith [hμs 0]
      · have := hii4 c ⟨hc, h1⟩
          (by rw [show (6 : ZMod 7) * c - (c + c + c + c) = 2 * c by ring]; exact hC2)
        linarith [hμs 0]
      · -- The word `c c 2c 2c` has its complements of label zero below `s n`.
        have hlow : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ z ∈ S n, z ≤ n →
            (n : ZMod 7) - z ∈ C → (n : ℝ) - 9 / 20 * n - θ n < z := by
          filter_upwards [hP.omits, htail] with n hn ht z hz hzn hcz
          by_contra hlt
          push Not at hlt
          apply hn
          have hmem : n - z ∈ S n := ht (n - z) (by rw [Nat.cast_sub hzn]; exact hcz)
            (by rw [Nat.cast_sub hzn]; linarith)
          have := (S n).add_mem hz hmem
          rwa [Nat.add_sub_cancel' hzn] at this
        have hlarge : ∀ᶠ n : ℕ in U, ∀ σ ∈ sumFinset
            (fun i => labelMembers (S n) ⌊s * n⌋₊ 7 (![c, c, 2 * c, 2 * c] i)),
            σ ≤ n → n ≤ σ + ⌊s * n⌋₊ := by
          filter_upwards [hlow, hb, hθ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 20 by
            norm_num)), hP.le_atTop (eventually_ge_atTop 20)] with n hlown hbn hθn hn20
          intro σ hσ _
          obtain ⟨f, hf, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff _ σ).mp hσ
          have hn : (20 : ℝ) ≤ n := by exact_mod_cast hn20
          have hθ' : θ n < n / 20 := by
            have := (div_lt_iff₀ (by linarith : (0 : ℝ) < n)).mp hθn
            linarith
          -- A member `z` of label `4c` lies above `n/2`.
          have hquad (z : ℕ) (hz : z ∈ S n) (hzc : (z : ZMod 7) = 4 * c) : (n : ℝ) / 2 ≤ z := by
            rcases le_or_gt z n with hzn | hzn
            · have := hlown z hz hzn
                (by rw [hbn, hzc, show (6 : ZMod 7) * c - 4 * c = 2 * c by ring]; exact hC2)
              linarith
            · have : (n : ℝ) < z := by exact_mod_cast hzn
              linarith
          have hlab (i : Fin 4) := mem_labelMembers.mp (hf i)
          have h₀ := hquad (4 * f 0) (by simpa using (S n).nsmul_mem (hlab 0).2.1 4)
            (by push_cast; rw [(hlab 0).2.2]; simp)
          have h₁ := hquad (4 * f 1) (by simpa using (S n).nsmul_mem (hlab 1).2.1 4)
            (by push_cast; rw [(hlab 1).2.2]; simp)
          have h₂ := hquad (2 * f 2) (by simpa using (S n).nsmul_mem (hlab 2).2.1 2)
            (by push_cast; rw [(hlab 2).2.2]; simp; ring)
          have h₃ := hquad (2 * f 3) (by simpa using (S n).nsmul_mem (hlab 3).2.1 2)
            (by push_cast; rw [(hlab 3).2.2]; simp; ring)
          push_cast at h₀ h₁ h₂ h₃
          have hfl := Nat.sub_one_lt_floor (s * n)
          have hsn : 2 / 5 * (n : ℝ) ≤ s * n := mul_le_mul_of_nonneg_right hlo (by positivity)
          have : (n : ℝ) ≤ ∑ i, (f i : ℝ) + ⌊s * n⌋₊ := by
            rw [Fin.sum_univ_four]
            linarith
          exact_mod_cast this
        have hrow := zeroRow_of_large hP (by linarith) hb hμ 4 ![c, c, 2 * c, 2 * c]
          (by norm_num) (fun i => by fin_cases i <;> simp [h1, h2])
          (by simp [Fin.sum_univ_succ]; ring) hlarge
        simp [Fin.sum_univ_succ] at hrow
        have hmax : max 0 (4 * s - 1) = 4 * s - 1 := max_eq_right (by linarith)
        linarith [hμs 0]
    · rcases hpos c with h1 | h1 <;> rcases hpos (2 * c) with h2 | h2
      · have := hii2 (3 * c) (3 * c) ⟨hnz 3, h3⟩ ⟨hnz 3, h3⟩
          (by rw [show (6 : ZMod 7) * c - (3 * c + 3 * c) = 0 by ring]; exact hC0)
        linarith [hμs 0]
      · have := hii2 (2 * c) (3 * c) ⟨hnz 2, h2⟩ ⟨hnz 3, h3⟩
          (by rw [show (6 : ZMod 7) * c - (2 * c + 3 * c) = c by ring]; exact hC1)
        linarith [hμs 0]
      · have := hii2 c (3 * c) ⟨hc, h1⟩ ⟨hnz 3, h3⟩
          (by rw [show (6 : ZMod 7) * c - (c + 3 * c) = 2 * c by ring]; exact hC2)
        linarith [hμs 0]
      · have := hiii3 c (2 * c) (3 * c) ⟨hc, h1⟩ ⟨hnz 2, h2⟩ ⟨hnz 3, h3⟩ (by ring)
        linarith

end Erdos361.T3
