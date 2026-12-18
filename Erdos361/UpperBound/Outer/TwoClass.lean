module

public import Erdos361.UpperBound.Outer.LevLattice
public import Erdos361.UpperBound.SemigroupReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Submonoids in two classes modulo `d`

Suppose every positive member of `S` through `E` is a multiple of `d` or lies in the class of the
least such non-multiple `X`, and that `h X ≡ n (mod d)`. Then `S` has at most
`(E + (E - n / h)₊) / d + 3` positive members through `E`.

Packing in both classes gives the bound when `h X ≥ n`. When `n - E ≤ h X < n`, the omitted
multiple `n - h X` admits at most half of the multiples of `d` below it. When `h X < n - E`, the
first omitted multiple of `d` above `E` admits at most half of the multiples of `d` through `E`.
If the second class then held more than half of its lattice, Lev's interval would put a point
congruent to `n` modulo `x` into `S` below `n`, and padding by the member `x` would reach `n`. -/

@[expose] public section

namespace Erdos361

/-- The two-class bound. Every positive member of `S` through `E` is a multiple of `d ≥ 3` or is
congruent to the least non-multiple `X`, the member `x ≤ E` is a multiple of `d`, and
`h X ≡ n (mod d)`. If `2E < n` and `(d + 2) E ≤ 2n`, the count through `E` is at most
`(E + (E - n / h)₊) / d + 3`. -/
theorem semigroupPrefixCard_le_twoClass {S : AddSubmonoid ℕ} {n E d x X h : ℕ}
    (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hxE : x ≤ E) (hdx : d ∣ x) (hd : 3 ≤ d)
    (hXS : X ∈ S) (hX0 : 0 < X) (hXE : X ≤ E) (hdX : ¬ d ∣ X)
    (hclass : ∀ m ∈ S, 0 < m → m ≤ E → ¬ d ∣ m → X ≤ m ∧ m ≡ X [MOD d])
    (hh : 1 ≤ h) (hhX : h * X ≡ n [MOD d]) (hE2 : 2 * E < n) (hdE : (d + 2) * E ≤ 2 * n) :
    (semigroupPrefixCard S E : ℝ) ≤ (E + max 0 ((E : ℝ) - n / h)) / d + 3 := by
  classical
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  set M := max 0 ((E : ℝ) - n / h)
  have hM : (E : ℝ) - n / h ≤ M := le_max_right _ _
  have hM0 : (0 : ℝ) ≤ M := le_max_left _ _
  -- Split the members into the zero class `A0` and the second class `A1`.
  set A0 := (Finset.Icc 1 E).filter fun m => m ∈ S ∧ d ∣ m
  set A1 := (Finset.Icc 1 E).filter fun m => m ∈ S ∧ ¬ d ∣ m
  have hc : semigroupPrefixCard S E ≤ A0.card + A1.card := by
    unfold semigroupPrefixCard
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le A0 A1)
    intro m hm
    obtain ⟨hmI, hmS⟩ := Finset.mem_filter.mp hm
    by_cases hdm : d ∣ m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hmS, hdm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, hmS, hdm⟩)
  have hcR : (semigroupPrefixCard S E : ℝ) ≤ A0.card + A1.card := by exact_mod_cast hc
  have hA1mem (m : ℕ) (hm : m ∈ A1) : X ≤ m ∧ m ≤ E ∧ m ≡ X [MOD d] := by
    obtain ⟨hmI, hmS, hdm⟩ := Finset.mem_filter.mp hm
    have hmI := Finset.mem_Icc.mp hmI
    obtain ⟨h₁, h₂⟩ := hclass m hmS (by omega) hmI.2 hdm
    exact ⟨h₁, hmI.2, h₂⟩
  have hA1 : A1.card ≤ (E - X) / d + 1 := card_le_div_add_one hA1mem
  have hA1R : (A1.card : ℝ) ≤ ((E : ℝ) - X) / d + 1 := by
    have h₁ : (A1.card : ℝ) ≤ (((E - X) / d : ℕ) : ℝ) + 1 := by exact_mod_cast hA1
    have h₂ : (((E - X) / d : ℕ) : ℝ) ≤ ((E - X : ℕ) : ℝ) / d := Nat.cast_div_le
    rw [Nat.cast_sub hXE] at h₂
    linarith
  have hA0R : (A0.card : ℝ) ≤ (E : ℝ) / d := by
    have hA0 : A0.card ≤ (E - 0) / d := card_le_div hd0 fun m hm => by
      obtain ⟨hmI, -, hdm⟩ := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Icc.mp hmI
      exact ⟨by omega, hmI.2, Nat.modEq_zero_iff_dvd.mpr hdm⟩
    rw [Nat.sub_zero] at hA0
    have h₁ : (A0.card : ℝ) ≤ ((E / d : ℕ) : ℝ) := by exact_mod_cast hA0
    exact h₁.trans Nat.cast_div_le
  have hXA1 : X ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hX0, hXE⟩, hXS, hdX⟩
  have hhXS : h * X ∈ S := by
    have := S.nsmul_mem hXS h
    rwa [smul_eq_mul] at this
  rcases le_or_gt n (h * X) with hcase | hcase
  · -- Packing: the second class starts at `X ≥ n / h`.
    have hXn : (n : ℝ) / h ≤ X := by
      rw [div_le_iff₀ hhR]
      have : (n : ℝ) ≤ h * X := by exact_mod_cast hcase
      linarith
    have hsecond : ((E : ℝ) - X) / d ≤ M / d := div_le_div_of_nonneg_right (by linarith) hdR.le
    have hsplit : ((E : ℝ) + M) / d = E / d + M / d := add_div _ _ _
    linarith
  -- The multiple `N₀ = n - h X` of `d` is omitted, since `h X ∈ S`.
  set N₀ := n - h * X with hN₀def
  have hdN₀ : d ∣ N₀ := (Nat.modEq_iff_dvd' hcase.le).mp hhX
  have hN₀S : N₀ ∉ S := fun hmem => hn (by
    have := S.add_mem hmem hhXS
    rwa [show N₀ + h * X = n by omega] at this)
  rcases le_or_gt n (h * X + E) with hcase' | hcase'
  · -- The omitted multiple `N₀ ≤ E` halves the zero class below it.
    have hN₀E : N₀ ≤ E := by omega
    have hh2 : 2 ≤ h := by
      by_contra hlt
      obtain rfl : h = 1 := by omega
      omega
    set P₁ := (Finset.Ioo 0 N₀).filter fun m => m ∈ S ∧ d ∣ m
    set P₂ := (Finset.Ioc N₀ E).filter fun m => m ∈ S ∧ d ∣ m
    have hsplit : A0 ⊆ P₁ ∪ P₂ := by
      intro m hm
      obtain ⟨hmI, hmS, hdm⟩ := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Icc.mp hmI
      rcases lt_trichotomy m N₀ with hlt | heq | hgt
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hlt⟩, hmS, hdm⟩)
      · exact absurd (heq ▸ hmS) hN₀S
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hmI.2⟩, hmS, hdm⟩)
    have hP₁ := two_mul_card_le_of_notMem hd0 hdN₀ hN₀S
    have hP₂ : P₂.card ≤ (E - N₀) / d := card_le_div hd0 fun m hm => by
      obtain ⟨hmI, -, hdm⟩ := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Ioc.mp hmI
      exact ⟨hmI.1, hmI.2, ((Nat.modEq_iff_dvd' hmI.1.le).mpr (Nat.dvd_sub hdm hdN₀)).symm⟩
    have hA0b : A0.card ≤ P₁.card + P₂.card :=
      (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have hP₁R : (P₁.card : ℝ) ≤ (N₀ : ℝ) / (2 * d) := by
      have h₁ : ((2 * P₁.card : ℕ) : ℝ) ≤ ((N₀ / d : ℕ) : ℝ) := by
        exact_mod_cast hP₁.trans (Nat.sub_le _ _)
      have h₂ : ((N₀ / d : ℕ) : ℝ) ≤ (N₀ : ℝ) / d := Nat.cast_div_le
      rw [le_div_iff₀ (by positivity)]
      push_cast at h₁
      rw [le_div_iff₀ hdR] at h₂
      nlinarith
    have hP₂R : (P₂.card : ℝ) ≤ ((E : ℝ) - N₀) / d := by
      have h₁ : (P₂.card : ℝ) ≤ (((E - N₀) / d : ℕ) : ℝ) := by exact_mod_cast hP₂
      have h₂ : (((E - N₀) / d : ℕ) : ℝ) ≤ ((E - N₀ : ℕ) : ℝ) / d := Nat.cast_div_le
      rw [Nat.cast_sub hN₀E] at h₂
      linarith
    have hA0bR : (A0.card : ℝ) ≤ P₁.card + P₂.card := by exact_mod_cast hA0b
    -- With `X < n / h` and `h ≥ 2`: `N₀ / 2 + X ≥ n / h`.
    have hN₀R : (N₀ : ℝ) = n - h * X := by
      rw [hN₀def, Nat.cast_sub hcase.le, Nat.cast_mul]
    have hhR2 : (2 : ℝ) ≤ h := by exact_mod_cast hh2
    have hXy : (X : ℝ) ≤ n / h := by
      rw [le_div_iff₀ hhR]
      have : ((h * X : ℕ) : ℝ) < n := by exact_mod_cast hcase
      push_cast at this
      linarith
    have hy : (h : ℝ) * (n / h) = n := by field_simp
    have hkey : (n : ℝ) / h ≤ N₀ / 2 + X := by
      rw [hN₀R]
      nlinarith [mul_le_mul_of_nonneg_left hXy (by linarith : (0 : ℝ) ≤ h - 2)]
    have hsum : (N₀ : ℝ) / (2 * d) + ((E : ℝ) - N₀) / d + (((E : ℝ) - X) / d + 1) =
        (2 * E - N₀ / 2 - X) / d + 1 := by
      field_simp
      ring
    have hfinal : ((2 : ℝ) * E - N₀ / 2 - X) / d ≤ (E + M) / d :=
      div_le_div_of_nonneg_right (by linarith) hdR.le
    linarith
  -- The first omitted multiple `d j₁` above `E` halves the zero class through `E`.
  have hN₀E : E < N₀ := by omega
  have hex : ∃ j, E < d * j ∧ d * j ∉ S :=
    ⟨N₀ / d, by rw [Nat.mul_div_cancel' hdN₀]; exact ⟨hN₀E, hN₀S⟩⟩
  obtain ⟨j₁, hj₁E, hj₁S, hj₁min⟩ : ∃ j₁, E < d * j₁ ∧ d * j₁ ∉ S ∧
      ∀ j, E < d * j → j < j₁ → d * j ∈ S :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hjE hj => by
      by_contra hjS
      exact Nat.find_min hex hj ⟨hjE, hjS⟩⟩
  set P₁ := (Finset.Ioo 0 (d * j₁)).filter fun m => m ∈ S ∧ d ∣ m
  have hP₁ : 2 * P₁.card ≤ d * j₁ / d - 1 := by
    convert two_mul_card_le_of_notMem hd0 (dvd_mul_right d j₁) hj₁S
  rw [Nat.mul_div_cancel_left _ hd0] at hP₁
  set Q := (Finset.Ioo (E / d) j₁).image (d * ·)
  have hQ : Q.card = j₁ - E / d - 1 := by
    rw [Finset.card_image_of_injective _ fun a b hab => Nat.eq_of_mul_eq_mul_left hd0 hab,
      Nat.card_Ioo]
  have hdisj : Disjoint A0 Q := by
    rw [Finset.disjoint_left]
    intro m hm hmQ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmQ
    have hjE := (Nat.div_lt_iff_lt_mul hd0).mp (Finset.mem_Ioo.mp hj).1
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    rw [Nat.mul_comm] at hjE
    omega
  have hsub : A0 ∪ Q ⊆ P₁ := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨hmI, hmS, hdm⟩ := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Icc.mp hmI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hmS, hdm⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      have hj := Finset.mem_Ioo.mp hj
      have hjE := (Nat.div_lt_iff_lt_mul hd0).mp hj.1
      rw [Nat.mul_comm] at hjE
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,
        Nat.mul_lt_mul_of_pos_left hj.2 hd0⟩, hj₁min j hjE hj.2, dvd_mul_right d j⟩
  have hj₁ : E / d < j₁ := by
    rw [Nat.div_lt_iff_lt_mul hd0, Nat.mul_comm]
    exact hj₁E
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hQ] at hcount
  have hA0half : 2 * A0.card ≤ E / d := by
    generalize E / d = q at hcount hj₁ ⊢
    omega
  have hA0R' : (A0.card : ℝ) ≤ (E : ℝ) / (2 * d) := by
    have h₁ : ((2 * A0.card : ℕ) : ℝ) ≤ ((E / d : ℕ) : ℝ) := by exact_mod_cast hA0half
    have h₂ : ((E / d : ℕ) : ℝ) ≤ (E : ℝ) / d := Nat.cast_div_le
    rw [le_div_iff₀ (by positivity)]
    push_cast at h₁
    rw [le_div_iff₀ hdR] at h₂
    nlinarith
  by_cases hsparse : 2 * d * A1.card ≤ E + 6 * d
  · -- A sparse second class gives at most `E / d + 3`.
    have hA1R' : (A1.card : ℝ) ≤ (E : ℝ) / (2 * d) + 3 := by
      have h₁ : ((2 * d * A1.card : ℕ) : ℝ) ≤ ((E + 6 * d : ℕ) : ℝ) := by exact_mod_cast hsparse
      push_cast at h₁
      have h₂ : (E : ℝ) / (2 * d) * (2 * d) = E := by field_simp
      nlinarith
    have hsum : (E : ℝ) / (2 * d) + ((E : ℝ) / (2 * d) + 3) = E / d + 3 := by
      field_simp
      ring
    have hfinal : (E : ℝ) / d ≤ (E + M) / d := div_le_div_of_nonneg_right (by linarith) hdR.le
    linarith
  -- A dense second class reaches `n` through Lev's interval and padding by `x`.
  exfalso
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = A1.card := ⟨_, rfl⟩
  have hdense : E + 6 * d < 2 * (d * M₁) := by
    rw [hM₁, ← Nat.mul_assoc]
    exact not_le.mp hsparse
  have hA1ne : A1.Nonempty := ⟨X, hXA1⟩
  set Y := A1.max' hA1ne
  have hYA1 : Y ∈ A1 := A1.max'_mem hA1ne
  have hA1prop (m : ℕ) (hm : m ∈ A1) : X ≤ m ∧ m ≤ Y ∧ m ≡ X [MOD d] :=
    ⟨(hA1mem m hm).1, A1.le_max' m hm, (hA1mem m hm).2.2⟩
  have hYE : Y ≤ E := (hA1mem Y hYA1).2.1
  have hXY : X ≤ Y := (hA1prop Y hYA1).1
  obtain ⟨hcardA', h0A', hLA', hsubA', hbackA'⟩ := normalize_facts hXA1 hYA1 hA1prop
  set A' := A1.image fun m => (m - X) / d
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = (Y - X) / d := ⟨_, rfl⟩
  rw [← hL₁] at hLA' hsubA'
  rw [← hM₁] at hcardA'
  have hdL : d * L₁ = Y - X := by
    rw [hL₁]
    exact Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hXY).mp (hA1prop Y hYA1).2.2.symm)
  have hM₁L : M₁ ≤ L₁ + 1 := by
    have := Finset.card_le_card hsubA'
    rw [Nat.card_Icc, hcardA'] at this
    omega
  have h2M : L₁ + 6 < 2 * M₁ := by
    have : d * (L₁ + 6) < d * (2 * M₁) := by
      have e₁ : d * (L₁ + 6) = d * L₁ + 6 * d := by ring
      have e₂ : d * (2 * M₁) = 2 * (d * M₁) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  -- Density above one half forces gcd one and Lev parameter one.
  have hgcd : A'.gcd id = 1 := by
    rcases Nat.lt_or_ge (A'.gcd id) 2 with hlt | hge
    · rcases Nat.lt_or_ge (A'.gcd id) 1 with h0 | h1
      · have hall : A' ⊆ {0} := fun a ha => Finset.mem_singleton.mpr
          (Finset.gcd_eq_zero_iff.mp (Nat.lt_one_iff.mp h0) a ha)
        have := Finset.card_le_card hall
        rw [Finset.card_singleton, hcardA'] at this
        omega
      · omega
    · exfalso
      have hcnt := card_le_div_add_one (T := A') (a := 0) (b := L₁) (d := A'.gcd id)
        fun a ha => ⟨Nat.zero_le _, (Finset.mem_Icc.mp (hsubA' ha)).2,
          Nat.modEq_zero_iff_dvd.mpr (Finset.gcd_dvd ha)⟩
      rw [Nat.sub_zero, hcardA'] at hcnt
      have : L₁ / A'.gcd id ≤ L₁ / 2 := Nat.div_le_div_left hge (by norm_num)
      omega
  have hκ : 1 = (L₁ - 1) / (A'.card - 2) := by
    rw [hcardA']
    exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
  -- Lev's interval for `H ≡ h (mod d)`, with `H = h` if `h ≥ 3` and `H = h + d` otherwise.
  obtain ⟨H, hH3, hHX, hHcase⟩ : ∃ H, 3 ≤ H ∧ H * X ≡ n [MOD d] ∧
      ((H = h ∧ h * X + E < n) ∨ (H = h + d ∧ h ≤ 2)) := by
    rcases le_or_gt 3 h with h3 | h3
    · exact ⟨h, h3, hhX, Or.inl ⟨rfl, hcase'⟩⟩
    · refine ⟨h + d, by omega, ?_, Or.inr ⟨rfl, by omega⟩⟩
      have hsplitH : (h + d) * X = h * X + d * X := by ring
      rw [hsplitH]
      simpa using hhX.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d X))
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = 1 * (2 * L₁ - 2 - (1 + 1) * (A'.card - 2)) := ⟨_, rfl⟩
  have hγ : γ + 2 * M₁ = 2 * L₁ + 2 := by
    rw [hγdef, hcardA']
    omega
  have hdγ : d * γ + 2 * (d * M₁) = 2 * (d * L₁) + 2 * d := by
    calc d * γ + 2 * (d * M₁) = d * (γ + 2 * M₁) := by ring
      _ = d * (2 * L₁ + 2) := by rw [hγ]
      _ = 2 * (d * L₁) + 2 * d := by ring
  have hdM₁ : d * (M₁ - 1) ≤ E - X :=
    (Nat.mul_le_mul_left d (by omega : M₁ - 1 ≤ (E - X) / d)).trans (Nat.mul_div_le (E - X) d)
  rw [Nat.mul_sub_one] at hdM₁
  have hγE : d * γ + 2 * X + 4 * d + 1 ≤ E := by omega
  have hleft : H * X + d * γ < n := by
    rcases hHcase with ⟨rfl, hlt⟩ | ⟨rfl, hle⟩
    · omega
    · have h2X : 2 * X + 4 * d + 1 ≤ E := by omega
      have hmul := Nat.mul_le_mul_left d h2X
      have hhX2 := Nat.mul_le_mul_right X hle
      have e₁ : (h + d) * X = h * X + d * X := by ring
      have e₂ : d * (2 * X + 4 * d + 1) = 2 * (d * X) + 4 * (d * d) + d := by ring
      have e₃ : (d + 2) * E = d * E + 2 * E := by ring
      omega
  have hwidth : 2 * (d * γ) + x ≤ d * (H * L₁) + 1 := by
    have hHL : d * (H * L₁) = H * (d * L₁) := by ring
    rw [hHL]
    rcases Nat.lt_or_ge H 4 with h4 | h4
    · obtain rfl : H = 3 := by omega
      omega
    · have := Nat.mul_le_mul_right (d * L₁) h4
      omega
  -- The point `v ≡ n (mod x)` of Lev's interval lies in `S`, and padding by `x` gives `n`.
  obtain ⟨v, hv⟩ : ∃ v, v = H * X + d * γ + (n - (H * X + d * γ)) % x := ⟨_, rfl⟩
  have hv₂ : v + 1 ≤ H * X + d * γ + x := by
    have := Nat.mod_lt (n - (H * X + d * γ)) hx
    omega
  have hvn : v + x * ((n - (H * X + d * γ)) / x) = n := by
    have := Nat.mod_add_div (n - (H * X + d * γ)) x
    omega
  have hvd : v ≡ H * X [MOD d] := by
    have h₁ : v ≡ n [MOD x] := by
      rw [← hvn]
      exact (Nat.add_mul_mod_self_left v x _).symm
    exact (h₁.of_dvd hdx).trans hHX.symm
  have hvS : v ∈ S := mem_of_lev hd0 (fun a ha => (Finset.mem_filter.mp (hbackA' a ha)).2.1)
    h0A' hLA' hsubA' hgcd (by omega) hκ (by omega) hvd (by rw [← hγdef]; omega)
    (by rw [← hγdef]; omega)
  apply hn
  rw [← hvn]
  refine S.add_mem hvS ?_
  have := S.nsmul_mem hxS ((n - (H * X + d * γ)) / x)
  rwa [smul_eq_mul, Nat.mul_comm] at this

end Erdos361
