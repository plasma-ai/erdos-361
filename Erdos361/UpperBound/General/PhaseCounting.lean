module

public import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Phase counting

The phase paths at the join use the same counting argument at a general cutoff `σ`. A scheme has
`N` vertices. At the start `k`, with `0 ≤ k < x_n`, vertex `v` is the class of `o_v(n) + s_v k`
modulo `x_n`, where the sign `s_v` is `±1`. Its count is the number of members of `S_n` through
`E_n = ⌊σ n⌋` in that class. For each vertex the classes run once over the residues as `k` does,
so the counts at all starts add up to `N |S_n ∩ [1, E_n]|`.

The members of a class are its top seats. Seat `i` of vertex `v` is `o_v(n) + s_v k + i x_n`; at
the parameter `θ = k / D_n` its scale tends to `ω_v + s_v μ θ + i a`, where `o_v(n)/n → ω_v` and
`D_n/n → μ`. Two classes whose sum with a shift `g_n ∈ S_n ∪ {0}` is congruent to `n` hold few
members between them (the pair rule). A start `k` has the label `ι k` modulo `m`, and a seat has
the label of its integer.

`Scheme.Feasible` collects what the limits of these facts say about counts `c` at a parameter
`θ`: each occupied vertex has a top seat straddling `σ` whose run of `c_v` seats are limiting
scales of members, and the pair rules hold. A certificate gives, for each label, a step function
of `θ` that bounds every feasible total off finitely many parameters. `Scheme.size_mul_le`
concludes `N P(σ) ≤ (μ / m) ∑_η ∫ M_η`. The proof takes limits along the ultrafilter. If a fixed
share of the starts exceeded the bound, a sequence of them would have parameters converging away
from the exceptions, with counts feasible at the limit. The certificate thus gives seat caps for
`Scheme.Feasible`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.PhaseCounting

open Shared

/-! ## Classes modulo the least positive member -/

/-- The members of `S` in `[1, E]` congruent to `y` modulo `x`: the count of the class of
`y`. -/
noncomputable def classCount (S : AddSubmonoid ℕ) (E x : ℕ) (y : ℤ) : ℕ :=
  ((prefixMembers S E).filter fun z : ℕ => (z : ℤ) ≡ y [ZMOD x]).card

/-- The index `⌊(E - y) / x⌋` of the top seat `y + i x` through `E`. -/
def topIndex (E x : ℕ) (y : ℤ) : ℤ := ((E : ℤ) - y) / x

/-- The top seat lies through `E`. -/
theorem top_le {E x : ℕ} (hx : 0 < x) (y : ℤ) : y + topIndex E x y * x ≤ E := by
  have := Int.ediv_mul_le ((E : ℤ) - y) (b := x) (by exact_mod_cast hx.ne')
  unfold topIndex
  linarith

/-- The seat above the top lies past `E`. -/
theorem lt_top_add {E x : ℕ} (hx : 0 < x) (y : ℤ) : (E : ℤ) < y + (topIndex E x y + 1) * x := by
  have := Int.lt_ediv_add_one_mul_self ((E : ℤ) - y) (b := x) (by exact_mod_cast hx)
  unfold topIndex
  linarith

/-- **Runs.** Since `x ∈ S`, the members of a class through `E` are its top seats: if the class
of `y` holds more than `j` members, the seat `j` steps below the top is one of them. -/
theorem exists_mem_of_lt_classCount {S : AddSubmonoid ℕ} {E x : ℕ} (hx : x ∈ S) (hx0 : 0 < x)
    {y : ℤ} {j : ℕ} (hj : j < classCount S E x y) :
    ∃ z ∈ prefixMembers S E, (z : ℤ) = y + (topIndex E x y - j) * x := by
  obtain ⟨T, hT⟩ : ∃ T, T = y + topIndex E x y * x := ⟨_, rfl⟩
  have hTE : T ≤ E := hT ▸ top_le hx0 y
  have hET : (E : ℤ) < T + x := by
    have := lt_top_add (E := E) hx0 y
    rw [hT]
    linarith
  by_contra hno
  push Not at hno
  have hsub : (prefixMembers S E).filter (fun z : ℕ => (z : ℤ) ≡ y [ZMOD x]) ⊆
      (Finset.range j).image fun i : ℕ => (T - i * x).toNat := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzm, hzy⟩ := hz
    obtain ⟨⟨hz1, hzE⟩, hzS⟩ := mem_prefixMembers.1 hzm
    have hTy : T ≡ y [ZMOD x] := Int.modEq_iff_dvd.2 ⟨-topIndex E x y, by rw [hT]; ring⟩
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.1 (hTy.trans hzy.symm).symm
    have hzE' : (z : ℤ) ≤ E := by exact_mod_cast hzE
    have hx' : (0 : ℤ) < x := by exact_mod_cast hx0
    have hq0 : 0 ≤ q := by
      by_contra hneg
      push Not at hneg
      have : (x : ℤ) * q ≤ -x := by nlinarith
      linarith
    lift q to ℕ using hq0
    have hqj : q < j := by
      by_contra hqj
      push Not at hqj
      refine hno (z + (q - j) * x) (mem_prefixMembers.2 ⟨⟨by omega, ?_⟩, ?_⟩) ?_
      · have : ((z + (q - j) * x : ℕ) : ℤ) ≤ E := by
          push_cast [Nat.cast_sub hqj]
          nlinarith
        exact_mod_cast this
      · exact S.add_mem hzS (by simpa only [smul_eq_mul] using S.nsmul_mem hx (q - j))
      · push_cast [Nat.cast_sub hqj]
        linear_combination hT - hq
    refine Finset.mem_image.2 ⟨q, Finset.mem_range.2 hqj, ?_⟩
    rw [show T - (q : ℤ) * x = z by linear_combination hq]
    exact Int.toNat_natCast z
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  exact absurd hj (not_lt.2 hcard)

/-- A class holds at most `E / x + 1` members through `E`. -/
theorem classCount_le (S : AddSubmonoid ℕ) (E x : ℕ) (y : ℤ) :
    classCount S E x y ≤ E / x + 1 := by
  unfold classCount
  calc _ ≤ (Finset.range (E / x + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun z : ℕ => z / x) (fun z hz => ?_) ?_
        · rw [Finset.mem_coe, Finset.mem_filter, mem_prefixMembers] at hz
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hz.1.1.2))
        · intro z₁ h₁ z₂ h₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          have hmod : z₁ % x = z₂ % x := Int.natCast_modEq_iff.1 (h₁.2.trans h₂.2.symm)
          rw [← Nat.div_add_mod z₁ x, ← Nat.div_add_mod z₂ x]
          simp only at heq
          rw [heq, hmod]
    _ = _ := Finset.card_range _

/-- **The finite step.** Members `z₁, z₂` and a shift `g ∈ S ∪ {0}` whose sum is congruent to an
omitted target `n` modulo `x ∈ S` exceed `n` by at least `x`. -/
theorem add_le_of_omits {S : AddSubmonoid ℕ} {n x z₁ z₂ g : ℕ} (hn : n ∉ S) (hx : x ∈ S)
    (hx0 : 0 < x) (h₁ : z₁ ∈ S) (h₂ : z₂ ∈ S) (hg : g = 0 ∨ g ∈ S)
    (hdvd : (x : ℤ) ∣ z₁ + z₂ + g - n) : n + x ≤ z₁ + z₂ + g := by
  have hs : z₁ + z₂ + g ∈ S := by
    rcases hg with rfl | hg
    · simpa using S.add_mem h₁ h₂
    · exact S.add_mem (S.add_mem h₁ h₂) hg
  obtain ⟨q, hq⟩ := hdvd
  by_contra hlt
  push Not at hlt
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx0
  have hlt' : ((z₁ + z₂ + g : ℕ) : ℤ) < n + x := by exact_mod_cast hlt
  push_cast at hlt'
  have hq0 : q ≤ 0 := by
    by_contra hpos
    push Not at hpos
    nlinarith
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = -q := ⟨(-q).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hnr : n = z₁ + z₂ + g + r * x := by
    have : (n : ℤ) = z₁ + z₂ + g + r * x := by rw [hr]; linear_combination (-1 : ℤ) * hq
    exact_mod_cast this
  exact hn (hnr ▸ S.add_mem hs (by simpa only [smul_eq_mul] using S.nsmul_mem hx r))

/-- **Averaging.** Over the starts `0 ≤ k < x`, the classes of `o + s k` with `s = ±1` run once
over the residues modulo `x`, so their counts add up to all members through `E`. -/
theorem sum_classCount {S : AddSubmonoid ℕ} {E x : ℕ} (hx : 0 < x) (o s : ℤ) (hs : s * s = 1) :
    ∑ k ∈ Finset.range x, classCount S E x (o + s * k) = (prefixMembers S E).card := by
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  simp only [classCount, Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones (prefixMembers S E)]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [← Finset.card_filter, Finset.card_eq_one]
  have h₀ : 0 ≤ s * (z - o) % x := Int.emod_nonneg _ hx'.ne'
  have h₁ : s * (z - o) % x < x := Int.emod_lt_of_pos _ hx'
  refine ⟨(s * (z - o) % x).toNat, Finset.ext fun k => ?_⟩
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hmod⟩
    have h : s * (z - o) ≡ k [ZMOD x] := by
      have := (hmod.sub_right o).mul_left s
      rwa [add_sub_cancel_left, ← mul_assoc, hs, one_mul] at this
    have hk' : (k : ℤ) % x = k := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk)
    unfold Int.ModEq at h
    rw [h, hk', Int.toNat_natCast]
  · rintro rfl
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg h₀]
    have := ((Int.mod_modEq (s * (z - o)) x).mul_left s).add_left o
    rw [← mul_assoc, hs, one_mul, add_sub_cancel] at this
    exact this.symm

/-- Naturals in one class modulo `m`, inside an open interval of length `L ≥ 0`, number at
most `L / m + 1`. -/
theorem card_le_of_modEq {m : ℕ} (hm : 0 < m) {A : Finset ℕ}
    (hA : ∀ k ∈ A, ∀ k' ∈ A, k ≡ k' [MOD m]) {l L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ k ∈ A, l < k ∧ (k : ℝ) < l + L) : (A.card : ℝ) ≤ L / m + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  set k₀ := A.min' hne
  have hk₀ : k₀ ∈ A := A.min'_mem hne
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : A.card ≤ (Finset.range (⌊L / m⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun k => (k - k₀) / m) (fun k hk => ?_) ?_
    · have hle : k₀ ≤ k := A.min'_le k hk
      have hlt : ((k - k₀ : ℕ) : ℝ) < L := by
        rw [Nat.cast_sub hle]
        linarith [(hl k hk).2, (hl k₀ hk₀).1]
      refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_))
      calc (((k - k₀) / m : ℕ) : ℝ) ≤ ((k - k₀ : ℕ) : ℝ) / m := Nat.cast_div_le
        _ ≤ L / m := by gcongr
    · intro k hk k' hk' heq
      have hle : k₀ ≤ k := A.min'_le k hk
      have hle' : k₀ ≤ k' := A.min'_le k' hk'
      have hd : m ∣ k - k₀ := (Nat.modEq_iff_dvd' hle).1 (hA k₀ hk₀ k hk)
      have hd' : m ∣ k' - k₀ := (Nat.modEq_iff_dvd' hle').1 (hA k₀ hk₀ k' hk')
      simp only at heq
      have e₁ := Nat.div_mul_cancel hd
      have e₂ := Nat.div_mul_cancel hd'
      have : k - k₀ = k' - k₀ := by rw [← e₁, ← e₂, heq]
      omega
  rw [Finset.card_range] at hcard
  calc (A.card : ℝ) ≤ (⌊L / m⌋₊ + 1 : ℕ) := by exact_mod_cast hcard
    _ ≤ L / m + 1 := by
      push_cast
      linarith [Nat.floor_le (div_nonneg hL hm'.le)]

/-! ## Schemes -/

/-- `y` is the limiting scale of members `z_n` of `S_n` in `[1, σ n]` with label `χ`, where
an integer `z` has the label `ι z` modulo `m`. -/
def MemberLimit {m : ℕ} (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (σ : ℝ) (ι χ : ZMod m)
    (y : ℝ) : Prop :=
  ∃ z : ℕ → ℕ, (∀ᶠ n : ℕ in U, z n ∈ prefixMembers (S n) ⌊σ * n⌋₊ ∧ ι * (z n : ZMod m) = χ) ∧
    Tendsto (fun n => (z n : ℝ) / n) U (𝓝 y)

/-- A phase scheme with labels modulo `m`: the limits that describe its vertices, seats and pair
rules. -/
structure Scheme (m : ℕ) where
  /-- The cutoff `σ`. -/
  cutoff : ℝ
  /-- The scale `a = lim x_n / n`. -/
  scale : ℝ
  /-- The rate `μ = lim D_n / n` of the start parameter `θ = k / D_n`. -/
  rate : ℝ
  /-- The number `N` of vertices. -/
  size : ℕ
  /-- The sign `s_v = ±1` of each vertex. -/
  sign : ℕ → ℤ
  /-- The limiting scale `ω_v` of the origin of each vertex. -/
  base : ℕ → ℝ
  /-- The unit `ι`: an integer `z` has the label `ι z` modulo `m`. -/
  unit : ZMod m
  /-- The eventual label `ι o_v(n)` of the origin of each vertex. -/
  label : ℕ → ZMod m
  /-- The eventual label `ι x_n` of the least positive member. -/
  step : ZMod m
  /-- The pair rules `(v, v', G)`: shifts of scale `G` join the classes of `v` and `v'`. -/
  pairs : List (ℕ × ℕ × ℝ)

/-- The integral `∑ z (w - u)` of a step function from `u`, each segment given by its end
`w` and its value `z`. -/
def stepSum : ℝ → List (ℝ × ℕ) → ℝ
  | _, [] => 0
  | u, (w, z) :: rest => z * (w - u) + stepSum w rest

/-- The end of a step function from `u`. -/
def stepEnd : ℝ → List (ℝ × ℕ) → ℝ
  | u, [] => u
  | _, (w, _) :: rest => stepEnd w rest

namespace Scheme

variable {m : ℕ}

/-- The limiting scale `ω_v + s_v μ θ + i a` of seat `i` of vertex `v` at the parameter `θ`. -/
def seat (Φ : Scheme m) (v : ℕ) (i : ℤ) (θ : ℝ) : ℝ :=
  Φ.base v + Φ.sign v * (Φ.rate * θ) + i * Φ.scale

/-- The counts `c` are feasible at the parameter `θ` for starts of label `η`: every occupied
vertex `v` has a top seat `i` straddling `σ`, the seats `i, i - 1, …, i - c_v + 1` are limiting
scales of members of their labels, and two occupied vertices of a pair rule satisfy
`2σ - (c_v + c_{v'} - 1) a + G ≥ 1`. -/
def Feasible (Φ : Scheme m) (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (η : ZMod m) (θ : ℝ)
    (c : ℕ → ℕ) : Prop :=
  (∀ v < Φ.size, c v = 0 ∨ ∃ i : ℤ, Φ.seat v i θ ≤ Φ.cutoff ∧
    Φ.cutoff ≤ Φ.seat v (i + 1) θ ∧ ∀ j < c v, MemberLimit U S Φ.cutoff Φ.unit
      (Φ.label v + Φ.sign v * η + ((i - j : ℤ) : ZMod m) * Φ.step) (Φ.seat v (i - j) θ)) ∧
  ∀ r ∈ Φ.pairs, 0 < c r.1 → 0 < c r.2.1 →
    1 ≤ 2 * Φ.cutoff - (((c r.1 + c r.2.1 : ℕ) : ℝ) - 1) * Φ.scale + r.2.2

/-- A step function from `u` bounds the feasible totals for label `η`: on each segment
`(u, w)`, off finitely many parameters, every feasible total is at most the segment's value,
and the last end `e` has `a ≤ μ e`, so the segments cover every start. -/
def StepBelow (Φ : Scheme m) (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (η : ZMod m) :
    ℝ → List (ℝ × ℕ) → Prop
  | u, [] => Φ.scale ≤ Φ.rate * u
  | u, (w, z) :: rest => u < w ∧
      {θ : ℝ | u < θ ∧ θ < w ∧ ∃ c, Φ.Feasible U S η θ c ∧
        z < ∑ v ∈ Finset.range Φ.size, c v}.Finite ∧
      Φ.StepBelow U S η w rest

/-- The sequences realizing a scheme along `U`: origins `o v n` with `o v n / n → ω_v`, start
denominators `D n` with `D n / n → μ`, labels that are eventually as stated, and for each
pair rule `(v, v', G)` shifts `g n ∈ S n ∪ {0}` with `g n / n → G`, opposite signs and
`o v n + o v' n + g n ≡ n` modulo `x_n`. -/
structure Realized (Φ : Scheme m) (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (o : ℕ → ℕ → ℤ) (D : ℕ → ℕ) : Prop where
  cutoff_nonneg : 0 ≤ Φ.cutoff
  scale_pos : 0 < Φ.scale
  rate_pos : 0 < Φ.rate
  sign : ∀ v < Φ.size, Φ.sign v = 1 ∨ Φ.sign v = -1
  origin : ∀ v < Φ.size, Tendsto (fun n => (o v n : ℝ) / n) U (𝓝 (Φ.base v))
  rate : Tendsto (fun n => (D n : ℝ) / n) U (𝓝 Φ.rate)
  unit : IsUnit Φ.unit
  label : ∀ᶠ n : ℕ in U, ∀ v < Φ.size, Φ.unit * (o v n : ZMod m) = Φ.label v
  step : ∀ᶠ n : ℕ in U, Φ.unit * (leastPositive (S n) : ZMod m) = Φ.step
  pair : ∀ r ∈ Φ.pairs, r.1 < Φ.size ∧ r.2.1 < Φ.size ∧ Φ.sign r.1 + Φ.sign r.2.1 = 0 ∧
    ∃ g : ℕ → ℕ, (∀ᶠ n : ℕ in U, (g n = 0 ∨ g n ∈ S n) ∧
      (leastPositive (S n) : ℤ) ∣ o r.1 n + o r.2.1 n + g n - n) ∧
      Tendsto (fun n => (g n : ℝ) / n) U (𝓝 r.2.2)

/-- The count of vertex `v` at the start `k` for the target `n`. -/
noncomputable def count (Φ : Scheme m) (S : ℕ → AddSubmonoid ℕ) (o : ℕ → ℕ → ℤ) (n v k : ℕ) :
    ℕ :=
  classCount (S n) ⌊Φ.cutoff * n⌋₊ (leastPositive (S n)) (o v n + Φ.sign v * k)

/-- The total count of the vertices at the start `k` for the target `n`. -/
noncomputable def total (Φ : Scheme m) (S : ℕ → AddSubmonoid ℕ) (o : ℕ → ℕ → ℤ) (n k : ℕ) : ℕ :=
  ∑ v ∈ Finset.range Φ.size, Φ.count S o n v k

/-- The starts `k < x_n` of label `η` with parameter `k / D_n` in `(u, w)`. -/
noncomputable def starts (Φ : Scheme m) (S : ℕ → AddSubmonoid ℕ) (D : ℕ → ℕ) (n : ℕ)
    (η : ZMod m) (u w : ℝ) : Finset ℕ :=
  (Finset.range (leastPositive (S n))).filter fun k : ℕ =>
    Φ.unit * (k : ZMod m) = η ∧ u < (k : ℝ) / D n ∧ (k : ℝ) / D n < w

variable {Φ : Scheme m} {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {o : ℕ → ℕ → ℤ}
  {D : ℕ → ℕ} {P : ℝ → ℝ}

/-- The last end of a step function bounds the scale. -/
theorem StepBelow.scale_le {η : ZMod m} :
    ∀ {u : ℝ} {segs : List (ℝ × ℕ)}, Φ.StepBelow U S η u segs → Φ.scale ≤ Φ.rate * stepEnd u segs
  | _, [], h => h
  | _, (w, _) :: rest, h => (StepBelow.scale_le (u := w) (segs := rest) h.2.2 :)

/-- The facts that hold at every large target. -/
theorem Realized.eventually_basic (hP : StandingProfile U S P Φ.scale)
    (hR : Φ.Realized U S o D) :
    ∀ᶠ n : ℕ in U, 0 < n ∧ 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧ n ∉ S n ∧
      0 < D n ∧ Φ.scale / 2 * n ≤ leastPositive (S n) ∧ (D n : ℝ) ≤ 2 * Φ.rate * n := by
  have ha := hR.scale_pos
  have hμ := hR.rate_pos
  filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hP.omits,
    hP.scale.eventually (lt_mem_nhds (show Φ.scale / 2 < Φ.scale by linarith)),
    hR.rate.eventually (lt_mem_nhds (show Φ.rate / 2 < Φ.rate by linarith)),
    hR.rate.eventually (gt_mem_nhds (show Φ.rate < 2 * Φ.rate by linarith))]
    with n hn hnS hx hD₁ hD₂
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hx hD₁
  rw [div_lt_iff₀ hn'] at hD₂
  have hx0 : 0 < leastPositive (S n) := by
    have : (0 : ℝ) < leastPositive (S n) := by nlinarith [mul_pos ha hn']
    exact_mod_cast this
  have hD0 : 0 < D n := by
    have : (0 : ℝ) < D n := by nlinarith [mul_pos hμ hn']
    exact_mod_cast this
  refine ⟨hn, hx0, ?_, hnS, hD0, hx.le, hD₂.le⟩
  by_cases hne : {x : ℕ | 0 < x ∧ x ∈ S n}.Nonempty
  · exact (Nat.sInf_mem hne).2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [leastPositive, hne] at hx0

/-- Every count is eventually at most `⌊2σ / a⌋ + 1`. -/
theorem Realized.eventually_count_le (hP : StandingProfile U S P Φ.scale)
    (hR : Φ.Realized U S o D) :
    ∀ᶠ n : ℕ in U, ∀ v k, Φ.count S o n v k ≤ ⌊2 * Φ.cutoff / Φ.scale⌋₊ + 1 := by
  filter_upwards [hR.eventually_basic hP] with n hb v k
  obtain ⟨hn0, hx0, -, -, -, hxn, -⟩ := hb
  refine (classCount_le _ _ _ _).trans (Nat.add_le_add_right (Nat.le_floor ?_) 1)
  have ha := hR.scale_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hE : ((⌊Φ.cutoff * n⌋₊ : ℕ) : ℝ) ≤ Φ.cutoff * n :=
    Nat.floor_le (mul_nonneg hR.cutoff_nonneg hn'.le)
  calc ((⌊Φ.cutoff * n⌋₊ / leastPositive (S n) : ℕ) : ℝ)
      ≤ (⌊Φ.cutoff * n⌋₊ : ℝ) / leastPositive (S n) := Nat.cast_div_le
    _ ≤ Φ.cutoff * n / (Φ.scale / 2 * n) :=
      div_le_div₀ (mul_nonneg hR.cutoff_nonneg hn'.le) hE (by positivity) hxn
    _ = 2 * Φ.cutoff / Φ.scale := by field_simp

/-- Seat `i` of vertex `v` at starts `k n` with `k n / D n → θ` has scale tending to
`seat v i θ`. -/
theorem Realized.tendsto_seat (hP : StandingProfile U S P Φ.scale) (hR : Φ.Realized U S o D)
    {v : ℕ} (hv : v < Φ.size) {k : ℕ → ℕ} {θ : ℝ}
    (hk : Tendsto (fun n => (k n : ℝ) / D n) U (𝓝 θ)) (i : ℤ) :
    Tendsto (fun n => ((o v n + Φ.sign v * k n + i * leastPositive (S n) : ℤ) : ℝ) / n) U
      (𝓝 (Φ.seat v i θ)) := by
  have h : Tendsto (fun n => (o v n : ℝ) / n + Φ.sign v * ((D n : ℝ) / n * ((k n : ℝ) / D n)) +
      i * ((leastPositive (S n) : ℝ) / n)) U (𝓝 (Φ.seat v i θ)) :=
    ((hR.origin v hv).add ((hR.rate.mul hk).const_mul _)).add (hP.scale.const_mul _)
  refine h.congr' ((hR.eventually_basic hP).mono fun n hb => ?_)
  obtain ⟨hn, -, -, -, hD, -, -⟩ := hb
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hD' : (D n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The index of the top seat of vertex `v` is eventually constant along starts with
converging parameters. -/
theorem Realized.exists_topIndex (hP : StandingProfile U S P Φ.scale)
    (hR : Φ.Realized U S o D) {v : ℕ} (hv : v < Φ.size) {k : ℕ → ℕ} {θ : ℝ}
    (hk : Tendsto (fun n => (k n : ℝ) / D n) U (𝓝 θ)) :
    ∃ i : ℤ, ∀ᶠ n : ℕ in U,
      topIndex ⌊Φ.cutoff * n⌋₊ (leastPositive (S n)) (o v n + Φ.sign v * k n) = i := by
  have ha := hR.scale_pos
  have hy : Tendsto (fun n : ℕ =>
      ((⌊Φ.cutoff * n⌋₊ : ℝ) - ((o v n + Φ.sign v * k n : ℤ) : ℝ)) / n) U
      (𝓝 (Φ.cutoff - Φ.seat v 0 θ)) := by
    have hE := ((tendsto_nat_floor_mul_div_atTop hR.cutoff_nonneg).comp
      tendsto_natCast_atTop_atTop).mono_left hP.le_atTop
    refine (hE.sub (hR.tendsto_seat hP hv hk 0)).congr fun n => ?_
    simp only [Function.comp_apply, zero_mul, add_zero, sub_div]
  set C := |Φ.cutoff - Φ.seat v 0 θ| + 1
  have hC : 0 ≤ C := by positivity
  have hbd : ∀ᶠ n : ℕ in U,
      |((⌊Φ.cutoff * n⌋₊ : ℝ) - ((o v n + Φ.sign v * k n : ℤ) : ℝ)) / n| < C :=
    hy.abs.eventually (gt_mem_nhds (lt_add_one _))
  set M : ℤ := ⌈2 * C / Φ.scale⌉
  have hev : ∀ᶠ n : ℕ in U, ∃ i ∈ Set.Icc (-M - 1) M,
      topIndex ⌊Φ.cutoff * n⌋₊ (leastPositive (S n)) (o v n + Φ.sign v * k n) = i := by
    filter_upwards [hR.eventually_basic hP, hbd] with n hb hbn
    obtain ⟨hn0, hx0, -, -, -, hxn, -⟩ := hb
    set y : ℤ := o v n + Φ.sign v * k n
    set x := leastPositive (S n)
    set T := topIndex ⌊Φ.cutoff * n⌋₊ x y
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx0
    have h₁ : ((y + T * x : ℤ) : ℝ) ≤ ⌊Φ.cutoff * n⌋₊ := by exact_mod_cast top_le hx0 y
    have h₂ : (⌊Φ.cutoff * n⌋₊ : ℝ) < ((y + (T + 1) * x : ℤ) : ℝ) := by
      exact_mod_cast lt_top_add hx0 y
    push_cast at h₁ h₂
    rw [abs_lt, lt_div_iff₀ hn', div_lt_iff₀ hn'] at hbn
    have hCn : C * n ≤ 2 * C / Φ.scale * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [mul_nonneg hC (sub_nonneg.2 hxn)]
    have hM : 2 * C / Φ.scale ≤ (M : ℝ) := Int.le_ceil _
    have hMx := mul_le_mul_of_nonneg_right hM hx'.le
    have hup : (T : ℝ) < M + 1 := by
      by_contra hle
      push Not at hle
      have : ((M : ℝ) + 1) * x ≤ T * x := mul_le_mul_of_nonneg_right hle hx'.le
      nlinarith
    have hlo : ((-M - 1 : ℤ) : ℝ) < T + 1 := by
      push_cast
      by_contra hle
      push Not at hle
      have : ((T : ℝ) + 1) * x ≤ (-M) * x := mul_le_mul_of_nonneg_right (by linarith) hx'.le
      nlinarith
    exact ⟨T, ⟨Int.lt_add_one_iff.1 (by exact_mod_cast hlo),
      Int.lt_add_one_iff.1 (by exact_mod_cast hup)⟩, rfl⟩
  obtain ⟨i, -, hi⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Icc _ _)).1 hev
  exact ⟨i, hi⟩

/-- **In the limit.** Along starts `k n` of label `η` whose parameters `k n / D n` tend to `θ`,
with counts eventually `c`, the counts are feasible at `θ`. -/
theorem Realized.feasible (hP : StandingProfile U S P Φ.scale) (hR : Φ.Realized U S o D)
    {η : ZMod m} {k : ℕ → ℕ} {θ : ℝ} {c : ℕ → ℕ}
    (hk : ∀ᶠ n : ℕ in U, Φ.unit * (k n : ZMod m) = η)
    (hθ : Tendsto (fun n => (k n : ℝ) / D n) U (𝓝 θ))
    (hc : ∀ᶠ n : ℕ in U, ∀ v < Φ.size, Φ.count S o n v (k n) = c v) :
    Φ.Feasible U S η θ c := by
  have hi : ∀ v < Φ.size, ∃ i : ℤ, ∀ᶠ n : ℕ in U,
      topIndex ⌊Φ.cutoff * n⌋₊ (leastPositive (S n)) (o v n + Φ.sign v * k n) = i :=
    fun v hv => hR.exists_topIndex hP hv hθ
  choose! i hi using hi
  -- Runs: the seats `j < c v` below the top are members.
  have hrun : ∀ v < Φ.size, ∀ j < c v, ∀ᶠ n : ℕ in U,
      ∃ z ∈ prefixMembers (S n) ⌊Φ.cutoff * n⌋₊,
        (z : ℤ) = o v n + Φ.sign v * k n + (i v - j) * leastPositive (S n) := by
    intro v hv j hj
    filter_upwards [hi v hv, hc, hR.eventually_basic hP] with n hn hcn hb
    rw [← hn]
    refine exists_mem_of_lt_classCount hb.2.2.1 hb.2.1 ?_
    change j < Φ.count S o n v (k n)
    rw [hcn v hv]
    exact hj
  -- The top seat straddles the cutoff.
  have htop : ∀ v < Φ.size, Φ.seat v (i v) θ ≤ Φ.cutoff ∧ Φ.cutoff ≤ Φ.seat v (i v + 1) θ := by
    intro v hv
    refine ⟨le_of_tendsto (hR.tendsto_seat hP hv hθ (i v)) ?_,
      ge_of_tendsto (hR.tendsto_seat hP hv hθ (i v + 1)) ?_⟩
    · filter_upwards [hi v hv, hR.eventually_basic hP] with n hn hb
      have hn' : (0 : ℝ) < n := by exact_mod_cast hb.1
      have h₁ := top_le (E := ⌊Φ.cutoff * n⌋₊) hb.2.1 (o v n + Φ.sign v * k n)
      rw [hn] at h₁
      have h₂ : ((⌊Φ.cutoff * n⌋₊ : ℕ) : ℝ) ≤ Φ.cutoff * n :=
        Nat.floor_le (mul_nonneg hR.cutoff_nonneg hn'.le)
      have h₃ : ((o v n + Φ.sign v * k n + i v * leastPositive (S n) : ℤ) : ℝ) ≤
          ⌊Φ.cutoff * n⌋₊ := by
        exact_mod_cast h₁
      rw [div_le_iff₀ hn']
      linarith
    · filter_upwards [hi v hv, hR.eventually_basic hP] with n hn hb
      have hn' : (0 : ℝ) < n := by exact_mod_cast hb.1
      have h₁ := lt_top_add (E := ⌊Φ.cutoff * n⌋₊) hb.2.1 (o v n + Φ.sign v * k n)
      rw [hn] at h₁
      have h₂ : Φ.cutoff * n < ⌊Φ.cutoff * n⌋₊ + 1 := Nat.lt_floor_add_one _
      have h₃ : ((⌊Φ.cutoff * n⌋₊ : ℕ) : ℝ) + 1 ≤
          ((o v n + Φ.sign v * k n + (i v + 1) * leastPositive (S n) : ℤ) : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.2 h₁
      rw [le_div_iff₀ hn']
      linarith
  refine ⟨fun v hv => ?_, fun r hr h₁ h₂ => ?_⟩
  · rcases Nat.eq_zero_or_pos (c v) with h | h
    · exact Or.inl h
    refine Or.inr ⟨i v, (htop v hv).1, (htop v hv).2, fun j hj => ?_⟩
    refine ⟨fun n => (o v n + Φ.sign v * k n + (i v - j) * leastPositive (S n)).toNat, ?_, ?_⟩
    · filter_upwards [hrun v hv j hj, hk, hR.label, hR.step] with n hz hkn hl hs
      obtain ⟨z, hzm, hze⟩ := hz
      rw [← hze, Int.toNat_natCast]
      refine ⟨hzm, ?_⟩
      have hcast : ((z : ℕ) : ZMod m) =
          ((o v n + Φ.sign v * k n + (i v - j) * leastPositive (S n) : ℤ) : ZMod m) := by
        rw [← hze, Int.cast_natCast]
      rw [hcast, ← hl v hv, ← hkn, ← hs]
      push_cast
      ring
    · refine (hR.tendsto_seat hP hv hθ (i v - j)).congr' ?_
      filter_upwards [hrun v hv j hj] with n hz
      obtain ⟨z, -, hze⟩ := hz
      rw [← hze, Int.toNat_natCast, Int.cast_natCast]
  · obtain ⟨hv, hv', hsum, g, hg, hgG⟩ := hR.pair r hr
    have hlow : ∀ w < Φ.size, 0 < c w → ∀ᶠ n : ℕ in U,
        ∃ z ∈ prefixMembers (S n) ⌊Φ.cutoff * n⌋₊,
          (z : ℤ) = o w n + Φ.sign w * k n + (i w - (c w - 1 : ℕ)) * leastPositive (S n) :=
      fun w hw hcw => hrun w hw (c w - 1) (by omega)
    -- The least members of the two classes and the shift sum past `n + x_n`.
    have hlim : 1 + Φ.scale ≤ Φ.seat r.1 (i r.1 - (c r.1 - 1 : ℕ)) θ +
        Φ.seat r.2.1 (i r.2.1 - (c r.2.1 - 1 : ℕ)) θ + r.2.2 := by
      have hL : Tendsto (fun n : ℕ => ((n + leastPositive (S n) : ℕ) : ℝ) / n) U
          (𝓝 (1 + Φ.scale)) := by
        refine (tendsto_const_nhds.add hP.scale).congr' ((hR.eventually_basic hP).mono
          fun n hb => ?_)
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hb.1.ne'
        push_cast
        field_simp
      refine le_of_tendsto_of_tendsto hL (((hR.tendsto_seat hP hv hθ _).add
        (hR.tendsto_seat hP hv' hθ _)).add hgG) ?_
      filter_upwards [hlow r.1 hv h₁, hlow r.2.1 hv' h₂, hg, hR.eventually_basic hP]
        with n hz₁ hz₂ hgn hb
      obtain ⟨z₁, hz₁m, hz₁e⟩ := hz₁
      obtain ⟨z₂, hz₂m, hz₂e⟩ := hz₂
      obtain ⟨q, hq⟩ := hgn.2
      have hle := add_le_of_omits hb.2.2.2.1 hb.2.2.1 hb.2.1 (mem_prefixMembers.1 hz₁m).2
        (mem_prefixMembers.1 hz₂m).2 hgn.1
        ⟨q + (i r.1 - (c r.1 - 1 : ℕ)) + (i r.2.1 - (c r.2.1 - 1 : ℕ)), by
          rw [hz₁e, hz₂e]
          linear_combination hq + (k n : ℤ) * hsum⟩
      have hn' : (0 : ℝ) < n := by exact_mod_cast hb.1
      rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hn', ← hz₁e, ← hz₂e]
      push_cast
      exact_mod_cast hle
    have ht₁ := (htop r.1 hv).1
    have ht₂ := (htop r.2.1 hv').1
    simp only [seat] at hlim ht₁ ht₂
    push_cast [Nat.cast_sub (show 1 ≤ c r.1 from h₁), Nat.cast_sub (show 1 ≤ c r.2.1 from h₂)]
      at hlim ⊢
    linarith

/-- **The exceptional starts.** If off finitely many parameters in `(u, w)` every feasible total
for label `η` is at most `z`, then for every `δ > 0` eventually at most `δ n` starts of label
`η` with parameter in `(u, w)` have a total above `z`. -/
theorem Realized.eventually_bad_le (hP : StandingProfile U S P Φ.scale)
    (hR : Φ.Realized U S o D) {η : ZMod m} {u w : ℝ} {z : ℕ}
    (hfin : {θ : ℝ | u < θ ∧ θ < w ∧ ∃ c, Φ.Feasible U S η θ c ∧
      z < ∑ v ∈ Finset.range Φ.size, c v}.Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in U,
      (((Φ.starts S D n η u w).filter fun k : ℕ => z < Φ.total S o n k).card : ℝ) ≤ δ * n := by
  classical
  by_contra hcon
  have hbig : ∀ᶠ n : ℕ in U,
      δ * n < (((Φ.starts S D n η u w).filter fun k : ℕ => z < Φ.total S o n k).card : ℝ) :=
    (Ultrafilter.eventually_not.2 hcon).mono fun n hn => lt_of_not_ge hn
  set B : Finset ℝ := hfin.toFinset ∪ {u, w} with hB
  have hμ := hR.rate_pos
  set ε : ℝ := δ / (8 * Φ.rate * (B.card + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεμ : 8 * ε * Φ.rate * (B.card + 1) = δ := by
    rw [hε]
    field_simp
  -- Few starts lie within `ε` of a point of `B`.
  have hnear : ∀ᶠ n : ℕ in U, ((B.biUnion fun b => (Finset.range (leastPositive (S n))).filter
      fun k : ℕ => |(k : ℝ) / D n - b| < ε).card : ℝ) < δ * n := by
    filter_upwards [hR.eventually_basic hP,
      hP.le_atTop (eventually_gt_atTop ⌈2 * B.card / δ⌉₊)] with n hb hN
    obtain ⟨hn0, -, -, -, hD0, -, hDn⟩ := hb
    have hD' : (0 : ℝ) < D n := by exact_mod_cast hD0
    have hone : ∀ b ∈ B, (((Finset.range (leastPositive (S n))).filter
        fun k : ℕ => |(k : ℝ) / D n - b| < ε).card : ℝ) ≤ 2 * ε * D n + 1 := by
      intro b _
      have h := card_le_of_modEq one_pos
        (A := (Finset.range (leastPositive (S n))).filter fun k : ℕ => |(k : ℝ) / D n - b| < ε)
        (fun _ _ _ _ => Nat.modEq_one) (l := (b - ε) * D n) (L := 2 * ε * D n) (by positivity)
        fun k hk => by
          rw [Finset.mem_filter, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add] at hk
          obtain ⟨-, h₁, h₂⟩ := hk
          rw [lt_div_iff₀ hD'] at h₁
          rw [div_lt_iff₀ hD'] at h₂
          constructor <;> linarith
      simpa using h
    have hK : (2 * B.card : ℝ) < δ * n := by
      have h₁ : 2 * (B.card : ℝ) / δ < n :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hN)
      rw [div_lt_iff₀ hδ] at h₁
      linarith
    have hDK := mul_le_mul_of_nonneg_left hDn (by positivity : (0 : ℝ) ≤ 2 * ε * B.card)
    have hδn : δ * n = 8 * ε * Φ.rate * (B.card + 1) * n := by rw [hεμ]
    have hεn : 0 ≤ ε * Φ.rate * n := by positivity
    calc ((B.biUnion fun b => (Finset.range (leastPositive (S n))).filter
          fun k : ℕ => |(k : ℝ) / D n - b| < ε).card : ℝ)
        ≤ ∑ b ∈ B, (((Finset.range (leastPositive (S n))).filter
          fun k : ℕ => |(k : ℝ) / D n - b| < ε).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, (2 * ε * D n + 1) := Finset.sum_le_sum hone
      _ = B.card * (2 * ε * D n + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < δ * n := by linarith
  have hpick : ∀ᶠ n : ℕ in U, ∃ k ∈ (Φ.starts S D n η u w).filter
      (fun k : ℕ => z < Φ.total S o n k), ∀ b ∈ B, ε ≤ |(k : ℝ) / D n - b| := by
    filter_upwards [hbig, hnear] with n h₁ h₂
    obtain ⟨k, hk, hkn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by exact_mod_cast h₂.trans h₁ :
        (B.biUnion fun b => (Finset.range (leastPositive (S n))).filter
          fun k : ℕ => |(k : ℝ) / D n - b| < ε).card <
        ((Φ.starts S D n η u w).filter fun k : ℕ => z < Φ.total S o n k).card)
    refine ⟨k, hk, fun b hb => not_lt.1 fun hlt => hkn (Finset.mem_biUnion.2 ⟨b, hb,
      Finset.mem_filter.2 ⟨?_, hlt⟩⟩)⟩
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℕ, ∀ᶠ n : ℕ in U, k n ∈ (Φ.starts S D n η u w).filter
      (fun k : ℕ => z < Φ.total S o n k) ∧ ∀ b ∈ B, ε ≤ |(k n : ℝ) / D n - b| := by
    refine ⟨fun n => if h : ∃ k ∈ (Φ.starts S D n η u w).filter
      (fun k : ℕ => z < Φ.total S o n k), ∀ b ∈ B, ε ≤ |(k : ℝ) / D n - b| then h.choose else 0,
      hpick.mono fun n hn => ?_⟩
    dsimp only
    simp only [hn, ↓reduceDIte]
    exact hn.choose_spec
  have hks : ∀ᶠ n : ℕ in U, Φ.unit * (k n : ZMod m) = η ∧ u < (k n : ℝ) / D n ∧
      (k n : ℝ) / D n < w :=
    hk.mono fun n hn => (Finset.mem_filter.1 (Finset.mem_filter.1 hn.1).1).2
  obtain ⟨θ, hθu, hθw, hθ⟩ := boundedTendsto U (fun n => (k n : ℝ) / D n) u w
    (hks.mono fun n hn => ⟨hn.2.1.le, hn.2.2.le⟩)
  have hfar : ∀ b ∈ B, ε ≤ |θ - b| := fun b hb =>
    ge_of_tendsto ((hθ.sub_const b).abs) (hk.mono fun n hn => hn.2 b hb)
  have hne : ∀ b ∈ B, θ ≠ b := fun b hb h => by
    have := hfar b hb
    rw [h, sub_self, abs_zero] at this
    linarith
  have hθu' : u < θ := lt_of_le_of_ne hθu (hne u (by simp [hB])).symm
  have hθw' : θ < w := lt_of_le_of_ne hθw (hne w (by simp [hB]))
  -- The counts are eventually constant.
  have hQ := hR.eventually_count_le hP
  have hcv : ∀ v ∈ Finset.range Φ.size, ∃ c, ∀ᶠ n : ℕ in U, Φ.count S o n v (k n) = c :=
    fun v _ => by
      obtain ⟨c, -, hc⟩ := boundedEventuallyConst U (fun n => Φ.count S o n v (k n)) _
        (hQ.mono fun n hn => hn v (k n))
      exact ⟨c, hc⟩
  choose! c hc using hcv
  have hcall : ∀ᶠ n : ℕ in U, ∀ v < Φ.size, Φ.count S o n v (k n) = c v :=
    ((Filter.eventually_all_finset (Finset.range Φ.size)).2 hc).mono
      fun n hn v hv => hn v (Finset.mem_range.2 hv)
  have hfeas : Φ.Feasible U S η θ c := hR.feasible hP (hks.mono fun n hn => hn.1) hθ hcall
  have hsum : z < ∑ v ∈ Finset.range Φ.size, c v := by
    obtain ⟨n, hn, hcn⟩ := (hk.and hcall).exists
    have h := (Finset.mem_filter.1 hn.1).2
    unfold total at h
    rwa [Finset.sum_congr rfl fun v hv => hcn v (Finset.mem_range.1 hv)] at h
  exact hne θ (Finset.mem_union_left _ (hfin.mem_toFinset.2 ⟨hθu', hθw', c, hfeas, hsum⟩)) rfl

/-- At the target `n`, at most `δ n` starts of label `η` in each segment from `u` exceed its
value. -/
private def SmallAt (Φ : Scheme m) (S : ℕ → AddSubmonoid ℕ) (o : ℕ → ℕ → ℤ) (D : ℕ → ℕ)
    (n : ℕ) (δ : ℝ) (η : ZMod m) : ℝ → List (ℝ × ℕ) → Prop
  | _, [] => True
  | u, (w, z) :: rest =>
    (((Φ.starts S D n η u w).filter fun k : ℕ => z < Φ.total S o n k).card : ℝ) ≤ δ * n ∧
      SmallAt Φ S o D n δ η w rest

private theorem Realized.eventually_smallAt (hP : StandingProfile U S P Φ.scale)
    (hR : Φ.Realized U S o D) {η : ZMod m} {δ : ℝ} (hδ : 0 < δ) :
    ∀ (segs : List (ℝ × ℕ)) (u : ℝ), Φ.StepBelow U S η u segs →
      ∀ᶠ n : ℕ in U, SmallAt Φ S o D n δ η u segs
  | [], _, _ => Eventually.of_forall fun _ => trivial
  | (_, _) :: rest, _, h =>
    (hR.eventually_bad_le hP h.2.1 hδ).and (Realized.eventually_smallAt hP hR hδ rest _ h.2.2)

private theorem sum_union_le_add {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ s ∪ t, f k ≤ ∑ k ∈ s, f k + ∑ k ∈ t, f k := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hf k)

/-- The starts of one label in `(u, w)` number at most `(w - u) D_n / m + 1`. -/
private theorem card_starts_le [NeZero m] (hu : IsUnit Φ.unit) {n : ℕ} (hD : 0 < D n)
    {η : ZMod m} {u w : ℝ} (huw : u ≤ w) :
    ((Φ.starts S D n η u w).card : ℝ) ≤ (w - u) * D n / m + 1 := by
  have hD' : (0 : ℝ) < D n := by exact_mod_cast hD
  refine card_le_of_modEq (Nat.pos_of_ne_zero (NeZero.ne m)) (fun k hk k' hk' => ?_)
    (l := u * D n) (mul_nonneg (sub_nonneg.2 huw) hD'.le) (fun k hk => ?_)
  · rw [starts, Finset.mem_filter] at hk hk'
    rw [← ZMod.natCast_eq_natCast_iff]
    exact hu.mul_left_cancel (hk.2.1.trans hk'.2.1.symm)
  · rw [starts, Finset.mem_filter] at hk
    obtain ⟨-, -, h₁, h₂⟩ := hk
    rw [lt_div_iff₀ hD'] at h₁
    rw [div_lt_iff₀ hD'] at h₂
    constructor <;> linarith

/-- At one target, the totals at the starts of label `η` from `u` on are at most the
integral of the step function times `D_n / m`, plus `Q` for each start that is bad, at the
start of a segment, or past the end. -/
private theorem sum_le_segments [NeZero m] (hu : IsUnit Φ.unit) {n : ℕ} (hD : 0 < D n)
    {Q : ℕ} (hQ : ∀ k, Φ.total S o n k ≤ Q) {δ : ℝ} {η : ZMod m} :
    ∀ (segs : List (ℝ × ℕ)) (u : ℝ), Φ.StepBelow U S η u segs → SmallAt Φ S o D n δ η u segs →
      ∑ k ∈ (Finset.range (leastPositive (S n))).filter
          (fun k : ℕ => Φ.unit * (k : ZMod m) = η ∧ u ≤ (k : ℝ) / D n), (Φ.total S o n k : ℝ) ≤
        D n / m * stepSum u segs +
          ((((segs.map Prod.snd).sum : ℕ) : ℝ) + Q * (δ * n + 1) * segs.length) +
          Q * ((Finset.range (leastPositive (S n))).filter
            fun k : ℕ => stepEnd u segs ≤ (k : ℝ) / D n).card
  | [], u, _, _ => by
    have h : ∑ k ∈ (Finset.range (leastPositive (S n))).filter
        (fun k : ℕ => Φ.unit * (k : ZMod m) = η ∧ u ≤ (k : ℝ) / D n), (Φ.total S o n k : ℝ) ≤
        Q * ((Finset.range (leastPositive (S n))).filter fun k : ℕ => u ≤ (k : ℝ) / D n).card := by
      calc _ ≤ ∑ _k ∈ (Finset.range (leastPositive (S n))).filter
            (fun k : ℕ => Φ.unit * (k : ZMod m) = η ∧ u ≤ (k : ℝ) / D n), (Q : ℝ) :=
            Finset.sum_le_sum fun k _ => by exact_mod_cast hQ k
        _ = Q * ((Finset.range (leastPositive (S n))).filter
            (fun k : ℕ => Φ.unit * (k : ZMod m) = η ∧ u ≤ (k : ℝ) / D n)).card := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Q)
            exact_mod_cast Finset.card_le_card fun k hk => by
              simp only [Finset.mem_filter] at hk ⊢
              exact ⟨hk.1, hk.2.2⟩
    have hend : ((Finset.range (leastPositive (S n))).filter
        fun k : ℕ => stepEnd u [] ≤ (k : ℝ) / D n).card =
        ((Finset.range (leastPositive (S n))).filter fun k : ℕ => u ≤ (k : ℝ) / D n).card := rfl
    rw [hend]
    simp only [stepSum, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero]
    linarith
  | (w, z) :: rest, u, hs, hsm => by
    have ih := sum_le_segments hu hD hQ rest w hs.2.2 hsm.2
    have hD' : (0 : ℝ) < D n := by exact_mod_cast hD
    have hF0 : ∀ k, (0 : ℝ) ≤ Φ.total S o n k := fun k => Nat.cast_nonneg _
    set A₀ := (Finset.range (leastPositive (S n))).filter fun k : ℕ => (k : ℝ) / D n = u
    set A₂ := (Finset.range (leastPositive (S n))).filter
      fun k : ℕ => Φ.unit * (k : ZMod m) = η ∧ w ≤ (k : ℝ) / D n
    have hsub : (Finset.range (leastPositive (S n))).filter
        (fun k : ℕ => Φ.unit * (k : ZMod m) = η ∧ u ≤ (k : ℝ) / D n) ⊆
        A₀ ∪ (Φ.starts S D n η u w ∪ A₂) := by
      intro k hk
      simp only [A₀, A₂, starts, Finset.mem_filter, Finset.mem_union] at hk ⊢
      obtain ⟨hkx, hη, hku⟩ := hk
      rcases hku.eq_or_lt with h | h
      · exact Or.inl ⟨hkx, h.symm⟩
      · rcases lt_or_ge ((k : ℝ) / D n) w with h' | h'
        · exact Or.inr (Or.inl ⟨hkx, hη, h, h'⟩)
        · exact Or.inr (Or.inr ⟨hkx, hη, h'⟩)
    have h₀ : ∑ k ∈ A₀, (Φ.total S o n k : ℝ) ≤ Q := by
      have hcard : A₀.card ≤ 1 := Finset.card_le_one.2 fun k hk k' hk' => by
        simp only [A₀, Finset.mem_filter] at hk hk'
        have : (k : ℝ) / D n = k' / D n := hk.2.trans hk'.2.symm
        rw [div_left_inj₀ hD'.ne'] at this
        exact_mod_cast this
      calc ∑ k ∈ A₀, (Φ.total S o n k : ℝ) ≤ ∑ _k ∈ A₀, (Q : ℝ) :=
            Finset.sum_le_sum fun k _ => by exact_mod_cast hQ k
        _ = A₀.card * Q := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * Q := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg Q)
        _ = Q := one_mul _
    have h₁ : ∑ k ∈ Φ.starts S D n η u w, (Φ.total S o n k : ℝ) ≤
        z * ((w - u) * D n / m + 1) + Q * (δ * n) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Φ.starts S D n η u w)
        (fun k => z < Φ.total S o n k)]
      have hb : ∑ k ∈ (Φ.starts S D n η u w).filter (fun k : ℕ => z < Φ.total S o n k),
          (Φ.total S o n k : ℝ) ≤ Q * (δ * n) := by
        calc _ ≤ ∑ _k ∈ (Φ.starts S D n η u w).filter (fun k : ℕ => z < Φ.total S o n k),
              (Q : ℝ) := Finset.sum_le_sum fun k _ => by exact_mod_cast hQ k
          _ = Q * ((Φ.starts S D n η u w).filter (fun k : ℕ => z < Φ.total S o n k)).card := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ Q * (δ * n) := mul_le_mul_of_nonneg_left hsm.1 (Nat.cast_nonneg Q)
      have hg : ∑ k ∈ (Φ.starts S D n η u w).filter (fun k : ℕ => ¬ z < Φ.total S o n k),
          (Φ.total S o n k : ℝ) ≤ z * ((w - u) * D n / m + 1) := by
        calc _ ≤ ∑ _k ∈ (Φ.starts S D n η u w).filter (fun k : ℕ => ¬ z < Φ.total S o n k),
              (z : ℝ) := Finset.sum_le_sum fun k hk => by
                have h := (Finset.mem_filter.1 hk).2
                push Not at h
                exact_mod_cast h
          _ = z * ((Φ.starts S D n η u w).filter (fun k : ℕ => ¬ z < Φ.total S o n k)).card := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ z * (Φ.starts S D n η u w).card :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le _ _)
                (Nat.cast_nonneg z)
          _ ≤ z * ((w - u) * D n / m + 1) :=
              mul_le_mul_of_nonneg_left (card_starts_le hu hD hs.1.le) (Nat.cast_nonneg z)
      linarith
    have hunion := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hF0 k).trans
      ((sum_union_le_add hF0).trans (add_le_add le_rfl (sum_union_le_add hF0)))
    have hend : ((Finset.range (leastPositive (S n))).filter
        fun k : ℕ => stepEnd u ((w, z) :: rest) ≤ (k : ℝ) / D n).card =
        ((Finset.range (leastPositive (S n))).filter
          fun k : ℕ => stepEnd w rest ≤ (k : ℝ) / D n).card := rfl
    have hmass : ((((w, z) :: rest).map Prod.snd).sum : ℕ) = z + (rest.map Prod.snd).sum := by
      simp only [List.map_cons, List.sum_cons]
    rw [hend, hmass, List.length_cons, stepSum]
    simp only [Nat.cast_add, Nat.cast_one]
    refine hunion.trans ((add_le_add h₀ (add_le_add h₁ ih)).trans_eq ?_)
    ring

/-- **Averaging and integration.** If for each label `η` a step function from `0` bounds the
feasible totals (`Scheme.StepBelow`), then `N P(σ) ≤ (μ / m) ∑_η ∫ M_η`. -/
theorem size_mul_le [NeZero m] (hP : StandingProfile U S P Φ.scale) (hR : Φ.Realized U S o D)
    (segs : ZMod m → List (ℝ × ℕ)) (hsegs : ∀ η, Φ.StepBelow U S η 0 (segs η)) :
    Φ.size * P Φ.cutoff ≤ Φ.rate / m * ∑ η, stepSum 0 (segs η) := by
  classical
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  set Q : ℕ := Φ.size * (⌊2 * Φ.cutoff / Φ.scale⌋₊ + 1)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = ∑ η, ((segs η).length : ℝ) := ⟨_, rfl⟩
  have hL : 0 ≤ L := hLdef ▸ Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (Q * L + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  -- The bound for one label at one target.
  set R : ZMod m → ℕ → ℝ := fun η n =>
    (D n : ℝ) / n / m * stepSum 0 (segs η) +
      ((((segs η).map Prod.snd).sum : ℕ) + Q * (segs η).length + 2 * Q) / n +
      Q * δ * (segs η).length +
      Q * max 0 ((leastPositive (S n) : ℝ) / n - stepEnd 0 (segs η) * ((D n : ℝ) / n))
    with hRdef
  have hsmall : ∀ᶠ n : ℕ in U, ∀ η, SmallAt Φ S o D n δ η 0 (segs η) :=
    Filter.eventually_all.2 fun η => hR.eventually_smallAt hP hδ0 (segs η) 0 (hsegs η)
  have hbound : ∀ᶠ n : ℕ in U,
      (Φ.size * (prefixMembers (S n) ⌊Φ.cutoff * n⌋₊).card : ℝ) / n ≤ ∑ η, R η n := by
    filter_upwards [hR.eventually_basic hP, hR.eventually_count_le hP, hsmall]
      with n hb hc hs
    obtain ⟨hn0, hx0, -, -, hD0, -, -⟩ := hb
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hD' : (0 : ℝ) < D n := by exact_mod_cast hD0
    have hQ : ∀ k, Φ.total S o n k ≤ Q := fun k => by
      unfold total
      calc ∑ v ∈ Finset.range Φ.size, Φ.count S o n v k
          ≤ ∑ _v ∈ Finset.range Φ.size, (⌊2 * Φ.cutoff / Φ.scale⌋₊ + 1) :=
            Finset.sum_le_sum fun v _ => hc v k
        _ = Q := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    -- Averaging.
    have havg : Φ.size * (prefixMembers (S n) ⌊Φ.cutoff * n⌋₊).card =
        ∑ k ∈ Finset.range (leastPositive (S n)), Φ.total S o n k := by
      simp only [total, count]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun v hv => sum_classCount hx0 (o v n)
        (Φ.sign v) (by rcases hR.sign v (Finset.mem_range.1 hv) with h | h <;> rw [h] <;> norm_num)]
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    -- Split the starts by label.
    have hfib : ∑ k ∈ Finset.range (leastPositive (S n)), (Φ.total S o n k : ℝ) =
        ∑ η, ∑ k ∈ (Finset.range (leastPositive (S n))).filter
          (fun k : ℕ => Φ.unit * (k : ZMod m) = η ∧ (0 : ℝ) ≤ (k : ℝ) / D n),
            (Φ.total S o n k : ℝ) := by
      rw [← Finset.sum_fiberwise (Finset.range (leastPositive (S n)))
        (fun k : ℕ => Φ.unit * (k : ZMod m))]
      refine Finset.sum_congr rfl fun η _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, and_congr_right_iff]
      exact fun _ => (and_iff_left_of_imp fun _ => by positivity).symm
    have hlab : ∀ η, ∑ k ∈ (Finset.range (leastPositive (S n))).filter
        (fun k : ℕ => Φ.unit * (k : ZMod m) = η ∧ (0 : ℝ) ≤ (k : ℝ) / D n),
          (Φ.total S o n k : ℝ) ≤ n * R η n := by
      intro η
      have h := sum_le_segments hR.unit hD0 hQ (segs η) 0 (hsegs η) (hs η)
      have hend : (((Finset.range (leastPositive (S n))).filter
          fun k : ℕ => stepEnd 0 (segs η) ≤ (k : ℝ) / D n).card : ℝ) ≤
          max 0 ((leastPositive (S n) : ℝ) - stepEnd 0 (segs η) * D n) + 2 := by
        have h' := card_le_of_modEq one_pos
          (A := (Finset.range (leastPositive (S n))).filter
            fun k : ℕ => stepEnd 0 (segs η) ≤ (k : ℝ) / D n)
          (fun _ _ _ _ => Nat.modEq_one) (l := stepEnd 0 (segs η) * D n - 1)
          (L := max 0 ((leastPositive (S n) : ℝ) - stepEnd 0 (segs η) * D n) + 1)
          (add_nonneg (le_max_left _ _) zero_le_one) fun k hk => by
            rw [Finset.mem_filter, Finset.mem_range, le_div_iff₀ hD'] at hk
            have hk' : (k : ℝ) < leastPositive (S n) := by exact_mod_cast hk.1
            have := le_max_right 0 ((leastPositive (S n) : ℝ) - stepEnd 0 (segs η) * D n)
            constructor <;> linarith [hk.2]
        simp only [Nat.cast_one, div_one] at h'
        linarith
      have hmax : (n : ℝ) *
          max 0 ((leastPositive (S n) : ℝ) / n - stepEnd 0 (segs η) * ((D n : ℝ) / n)) =
          max 0 ((leastPositive (S n) : ℝ) - stepEnd 0 (segs η) * D n) := by
        rw [mul_max_of_nonneg _ _ hn'.le, mul_zero]
        congr 1
        field_simp
      have hR' : (n : ℝ) * R η n = D n / m * stepSum 0 (segs η) +
          ((((segs η).map Prod.snd).sum : ℕ) + Q * (segs η).length + 2 * Q) +
          Q * δ * (segs η).length * n + Q * ((n : ℝ) *
            max 0 ((leastPositive (S n) : ℝ) / n - stepEnd 0 (segs η) * ((D n : ℝ) / n))) := by
        simp only [hRdef]
        generalize max 0 ((leastPositive (S n) : ℝ) / n -
          stepEnd 0 (segs η) * ((D n : ℝ) / n)) = M
        field_simp
      rw [hR', hmax]
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
      linarith [mul_le_mul_of_nonneg_left hend hQ0]
    rw [div_le_iff₀ hn', mul_comm (∑ η, R η n), Finset.mul_sum]
    calc (Φ.size * (prefixMembers (S n) ⌊Φ.cutoff * n⌋₊).card : ℝ)
        = ∑ k ∈ Finset.range (leastPositive (S n)), (Φ.total S o n k : ℝ) := by
          exact_mod_cast havg
      _ = _ := hfib
      _ ≤ _ := Finset.sum_le_sum fun η _ => hlab η
  -- Limits.
  have hlim₁ : Tendsto (fun n : ℕ => (Φ.size * (prefixMembers (S n) ⌊Φ.cutoff * n⌋₊).card : ℝ) / n)
      U (𝓝 (Φ.size * P Φ.cutoff)) := by
    refine ((hP.tendsto Φ.cutoff).const_mul (Φ.size : ℝ)).congr fun n => ?_
    simp only [prefixDensity, card_prefixMembers, mul_div_assoc]
  have hzero : ∀ η, max 0 (Φ.scale - stepEnd 0 (segs η) * Φ.rate) = 0 := fun η =>
    max_eq_left (by linarith [(hsegs η).scale_le, mul_comm (stepEnd 0 (segs η)) Φ.rate])
  have hlim₂ : Tendsto (fun n => ∑ η, R η n) U
      (𝓝 (∑ η, (Φ.rate / m * stepSum 0 (segs η) + 0 + Q * δ * (segs η).length +
        Q * max 0 (Φ.scale - stepEnd 0 (segs η) * Φ.rate)))) :=
    tendsto_finsetSum _ fun η _ => ((((hR.rate.div_const _).mul_const _).add
      ((tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop)).add
      tendsto_const_nhds).add
      ((tendsto_const_nhds.max (hP.scale.sub (hR.rate.const_mul _))).const_mul _)
  have := le_of_tendsto_of_tendsto hlim₁ hlim₂ hbound
  have hQδL : (Q : ℝ) * δ * L ≤ ε := by
    have hQL : 0 ≤ (Q : ℝ) * L := mul_nonneg (Nat.cast_nonneg Q) hL
    calc (Q : ℝ) * δ * L = Q * L / (Q * L + 1) * ε := by rw [hδ]; ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith))
          hε.le
      _ = ε := one_mul ε
  simp only [hzero, mul_zero, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← hLdef] at this
  linarith

end Scheme

end Erdos361.PhaseCounting
