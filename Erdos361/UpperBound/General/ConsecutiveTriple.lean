module

public import Erdos361.UpperBound.General.LeastWindows
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The consecutive triple

In the four-window range the three consecutive least windows `(t₀, t₁, t₂)` carry at most `a`.
If they carried `a + δ`, `Shared.saturatedTriple` would give an order `e ≥ 8`, nested supports
`Γ₀ ⊇ Γ₁ ⊇ Γ₂ ∋ 0` of total rank `e + 1` whose sum misses only the target label `b`, and fewer
holes than one label period `φ = x/e`. Two occupied fibers of sizes adding to more than `φ` fill
their sum label above the sum of their cutoffs minus `x`. Within the budgets `2 t₀ < 1 + a` and
`3 t₁ < 1 + a` this forbids two slot-0 fibers, or two slot-1 fibers and a third, whose labels
sum to `b`.

* If `Γ₂` has a nonzero label, purity puts more than half a period of holes in its slot-2
  fiber. All other fibers are then more than half full, `Γ₂ = {0, α}`, and the half-word
  bound forces `e` odd and `Γ₀ = Γ₁` of rank `(e-1)/2`, whose triple sums reach `b`.
* If `Γ₂ = {0}`, the two-slot bound `z₀ ≤ a/2` bounds `|Γ₀|`, and the half-word bound again
  forces `e` odd with `|Γ₁| = (e-1)/2`. Kneser's theorem then gives at least two labels
  `γ ∈ Γ₁` with `b - γ ∈ 2Γ₁`, and their slot-1 fibers reach the target. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared
open OpenMathAgents (sumFinset)

/-- A sum of three sets is their pointwise sum. -/
theorem sumFinset_three {G : Type} [AddCommMonoid G] [DecidableEq G] (A : Fin 3 → Finset G) :
    sumFinset A = A 0 + A 1 + A 2 := by
  ext x
  rw [OpenMathAgents.mem_sumFinset_iff, Finset.mem_add]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0 + f 1, Finset.mem_add.mpr ⟨f 0, hf 0, f 1, hf 1, rfl⟩, f 2, hf 2,
      (Fin.sum_univ_three f).symm⟩
  · rintro ⟨c, hc, d, hd, rfl⟩
    obtain ⟨c₀, hc₀, c₁, hc₁, rfl⟩ := Finset.mem_add.mp hc
    exact ⟨![c₀, c₁, d], fun i => by fin_cases i; exacts [hc₀, hc₁, hd],
      Fin.sum_univ_three _⟩

/-- **Many triple hits from a maximal half-word set.** In `ZMod e` with `e` odd, if
`2 |Γ| + 1 = e` and `b ∉ Γ + Γ`, then `Γ + Γ` is aperiodic, and at least `(e - 5)/2` labels
`γ ∈ Γ` have `b - γ ∈ Γ + Γ`. -/
theorem le_card_hits_of_halfWord {e : ℕ} [NeZero e] (hodd : Odd e) {Γ : Finset (ZMod e)}
    {b : ZMod e} (hcard : 2 * Γ.card + 1 = e) (hb : b ∉ Γ + Γ) :
    e ≤ 2 * (Γ.filter fun γ => b - γ ∈ Γ + Γ).card + 5 := by
  classical
  rcases Γ.eq_empty_or_nonempty with hΓ | hΓ
  · rw [hΓ, Finset.card_empty] at hcard
    omega
  obtain ⟨e', he'e, he'0, hiff, -, hpart, hmiss, hcap⟩ :=
    kneserZModQuotient e 2 ![Γ, Γ] (by norm_num) (fun i => by fin_cases i <;> exact hΓ)
  simp only [sumFinset_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_two] at hiff hmiss hcap
  have hmiss' := hmiss b hb
  have hcap' := hcap 0
  simp only [Matrix.cons_val_zero] at hcap'
  -- The quotient has the full order.
  have hodd' : Odd e' := Odd.of_dvd_nat hodd he'e
  obtain ⟨k, hk⟩ := hodd'
  have hle : e ≤ e' := by
    have h₁ : 2 * (Γ.image (ZMod.cast : ZMod e → ZMod e')).card ≤ 2 * k := by omega
    nlinarith
  have he' : e' = e := le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne e)) he'e) hle
  subst he'
  have himage : Γ.image (ZMod.cast : ZMod e' → ZMod e') = Γ := by
    simp [ZMod.cast_id']
  obtain ⟨-, hgrow⟩ := hpart 2 le_rfl (by norm_num)
  simp only [Fin.castLE_refl, sumFinset_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_two, himage] at hgrow
  -- Count the labels whose complement to `b` is a double.
  have hsplit := Finset.card_filter_add_card_filter_not (s := Γ) (fun γ => b - γ ∈ Γ + Γ)
  have hmiss_card : (Γ.filter fun γ => ¬ b - γ ∈ Γ + Γ).card ≤ e' - (Γ + Γ).card := by
    have hinj : Set.InjOn (fun γ : ZMod e' => b - γ) (Γ.filter fun γ => ¬ b - γ ∈ Γ + Γ) :=
      fun x _ y _ h => sub_right_injective h
    have hsub := Finset.card_le_card_of_injOn (fun γ : ZMod e' => b - γ)
      (t := Finset.univ \ (Γ + Γ)) (fun γ hγ => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hγ
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hγ.2⟩)) hinj
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ZMod.card] at hsub
    exact hsub
  have hdouble := Finset.card_le_univ (Γ + Γ)
  rw [ZMod.card] at hdouble
  omega

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The holes of two distinct fibers of the supports are at most the total. -/
private theorem holes_pair_le {e : ℕ} {A : Fin 3 → Finset (ZMod e)} (f : Fin 3 → ZMod e → ℕ)
    {i j : Fin 3} {α β : ZMod e} (hα : α ∈ A i) (hβ : β ∈ A j)
    (hne : (⟨i, α⟩ : Σ _ : Fin 3, ZMod e) ≠ ⟨j, β⟩) :
    f i α + f j β ≤ ∑ i, ∑ γ ∈ A i, f i γ := by
  classical
  rw [← Finset.sum_sigma Finset.univ A (fun p => f p.1 p.2)]
  have hsub : ({⟨i, α⟩, ⟨j, β⟩} : Finset (Σ _ : Fin 3, ZMod e)) ⊆ Finset.univ.sigma A := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hα⟩
    · rw [Finset.mem_singleton.mp hp]
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hβ⟩
  have := Finset.sum_le_sum_of_subset (f := fun p : Σ _ : Fin 3, ZMod e => f p.1 p.2) hsub
  rwa [Finset.sum_pair hne] at this

/-- The holes of one fiber of the supports are at most the total. -/
private theorem holes_le {e : ℕ} {A : Fin 3 → Finset (ZMod e)} (f : Fin 3 → ZMod e → ℕ)
    {i : Fin 3} {α : ZMod e} (hα : α ∈ A i) : f i α ≤ ∑ i, ∑ γ ∈ A i, f i γ := by
  classical
  rw [← Finset.sum_sigma Finset.univ A (fun p => f p.1 p.2)]
  exact Finset.single_le_sum (f := fun p : Σ _ : Fin 3, ZMod e => f p.1 p.2)
    (fun _ _ => Nat.zero_le _) (show (⟨i, α⟩ : Σ _ : Fin 3, ZMod e) ∈ Finset.univ.sigma A from
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hα⟩)

/-- **Finite core.** At one target `n ∉ S` with least member `x`, take window cutoffs `T i`,
supports `A i` modulo an order `e ≥ 8` dividing `x` with the saturated triple structure, budgets
`2 T₀ < n + x` and `3 T₁ < n + x`, and fewer holes than `x/e` in all. If every nonzero slot-2
fiber is less than half full, and `2 |A₀| ≤ e + 1` when `A₂ = {0}`, the configuration is
impossible. -/
theorem consecutiveTriple_finite {S : AddSubmonoid ℕ} {n x e : ℕ} [NeZero e] {T : Fin 3 → ℕ}
    {A : Fin 3 → Finset (ZMod e)} (hxS : x ∈ S) (hx : 0 < x) (hnS : n ∉ S) (hex : e ∣ x)
    (he8 : 8 ≤ e) (heven : Even e → Even n) (h0 : ∀ i, (0 : ZMod e) ∈ A i)
    (h10 : A 1 ⊆ A 0) (hcard : ∑ i, (A i).card = e + 1)
    (hsum : ∀ y, y ∈ A 0 + A 1 + A 2 ↔ y ≠ (n : ZMod e)) (hbud₀ : T 0 + T 0 < n + x)
    (hbud₁ : 3 * T 1 < n + x) (hT₁ : T 1 ≤ n)
    (hN : ∑ i, ∑ α ∈ A i, windowHoles S x e (T i) α < x / e)
    (hpure : ∀ β ∈ A 2, β ≠ 0 → 2 * (windowFiber S x e (T 2) β).card < x / e)
    (hzero : (∀ β ∈ A 2, β = 0) → 2 * (A 0).card ≤ e + 1) : False := by
  classical
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  set φ := x / e with hφ
  set b : ZMod e := (n : ZMod e) with hbdef
  set N := ∑ i, ∑ α ∈ A i, windowHoles S x e (T i) α with hNdef
  have hF (i : Fin 3) (α : ZMod e) : (windowFiber S x e (T i) α).card ≤ φ :=
    card_windowFiber_le_div he hex _ _
  have hH (i : Fin 3) (α : ZMod e) :
      windowHoles S x e (T i) α + (windowFiber S x e (T i) α).card = φ := by
    unfold windowHoles
    have := hF i α
    omega
  have hpair {i j : Fin 3} {α β : ZMod e} (hα : α ∈ A i) (hβ : β ∈ A j)
      (hne : (⟨i, α⟩ : Σ _ : Fin 3, ZMod e) ≠ ⟨j, β⟩) :
      windowHoles S x e (T i) α + windowHoles S x e (T j) β ≤ N :=
    holes_pair_le (fun i α => windowHoles S x e (T i) α) hα hβ hne
  have hone {i : Fin 3} {α : ZMod e} (hα : α ∈ A i) : windowHoles S x e (T i) α ≤ N :=
    holes_le (fun i α => windowHoles S x e (T i) α) hα
  have hTn : T 0 ≤ n ∨ True := Or.inr trivial
  clear hTn
  -- Two slot-0 fibers of sizes above `φ` cannot have labels summing to `b`.
  have hslot₀ {β γ : ZMod e} (hβγ : β + γ = b)
      (hsize : φ < (windowFiber S x e (T 0) β).card + (windowFiber S x e (T 0) γ).card) :
      False :=
    hnS (mem_of_halfFull_windowFibers hxS hx he hex hsize hβγ.symm hbud₀)
  -- Three slot-1 labels summing to `b`, two of them of sizes above `φ` and one occupied.
  have hslot₁ {β γ ζ : ZMod e} (hsum₃ : β + γ + ζ = b)
      (hsize : φ < (windowFiber S x e (T 1) β).card + (windowFiber S x e (T 1) γ).card)
      (hocc : 0 < (windowFiber S x e (T 1) ζ).card) : False := by
    obtain ⟨g, hg⟩ := Finset.card_pos.mp hocc
    obtain ⟨hgT, hgζ, hgS⟩ := Finset.mem_filter.mp hg
    have hgle := (mem_lastWindow.mp hgT).1
    have hgn : g ≤ n := hgle.trans hT₁
    have hlabel : ((n - g : ℕ) : ZMod e) = β + γ := by
      rw [Nat.cast_sub hgn, hgζ, ← hbdef, ← hsum₃, add_sub_cancel_right]
    have hmem := mem_of_halfFull_windowFibers hxS hx he hex hsize hlabel
      (show T 1 + T 1 < n - g + x by omega)
    exact hnS (by simpa [Nat.sub_add_cancel hgn] using S.add_mem hmem hgS)
  have hb : b ∉ A 0 + A 1 + A 2 := fun h => (hsum b).mp h rfl
  by_cases hcase : ∃ α ∈ A 2, α ≠ 0
  · -- Case 1: a nonzero slot-2 label has more than half a period of holes.
    obtain ⟨α, hα, hα0⟩ := hcase
    have hαh : φ < 2 * windowHoles S x e (T 2) α := by
      have := hpure α hα hα0
      have := hH 2 α
      omega
    -- Every other fiber of the supports is more than half full.
    have hhalf {i : Fin 3} {β : ZMod e} (hβ : β ∈ A i)
        (hne : (⟨i, β⟩ : Σ _ : Fin 3, ZMod e) ≠ ⟨2, α⟩) :
        φ < 2 * (windowFiber S x e (T i) β).card := by
      have := hpair hβ hα hne
      have := hH i β
      omega
    have hne₀ {β : ZMod e} : (⟨0, β⟩ : Σ _ : Fin 3, ZMod e) ≠ ⟨2, α⟩ := fun h => by
      have := congrArg Sigma.fst h
      simp at this
    have hne₁ {β : ZMod e} : (⟨1, β⟩ : Σ _ : Fin 3, ZMod e) ≠ ⟨2, α⟩ := fun h => by
      have := congrArg Sigma.fst h
      simp at this
    -- `Γ₂ = {0, α}`.
    have hA2 : A 2 = {0, α} := by
      refine Finset.Subset.antisymm (fun β hβ => ?_) ?_
      · by_cases hβ0 : β = 0
        · simp [hβ0]
        by_contra hβα
        have hβα' : β ≠ α := fun h => hβα (by simp [h])
        have hβh : φ < 2 * windowHoles S x e (T 2) β := by
          have := hpure β hβ hβ0
          have := hH 2 β
          omega
        have := hpair hβ hα (fun h => hβα' (eq_of_heq (Sigma.mk.inj h).2))
        omega
      · intro β hβ
        rcases Finset.mem_insert.mp hβ with rfl | hβ
        · exact h0 2
        · rw [Finset.mem_singleton.mp hβ]
          exact hα
    have hcard₂ : (A 2).card = 2 := by
      rw [hA2, Finset.card_pair (Ne.symm hα0)]
    rw [Fin.sum_univ_three, hcard₂] at hcard
    -- No two slot-0 labels sum to `b`.
    have hb₀ : (n : ZMod e) ∉ A 0 + A 0 := by
      intro h
      obtain ⟨β, hβ, γ, hγ, hβγ⟩ := Finset.mem_add.mp h
      have h₁ := hhalf hβ hne₀
      have h₂ := hhalf hγ hne₀
      exact hslot₀ hβγ (by omega)
    obtain ⟨hodd₀, heven₀⟩ := halfWordZMod e n (A 0) hb₀
    have hle₁₀ := Finset.card_le_card h10
    rcases Nat.even_or_odd e with he2 | he2
    · have := heven₀ he2 (heven he2)
      omega
    · have h₀ := hodd₀ he2
      have hA10 : A 1 = A 0 := Finset.eq_of_subset_of_card_le h10 (by omega)
      have hb₁ : b ∉ A 1 + A 1 := by
        intro h
        obtain ⟨β, hβ, γ, hγ, hβγ⟩ := Finset.mem_add.mp h
        refine hb (Finset.mem_add.mpr ⟨β + γ, Finset.mem_add.mpr
          ⟨β, hA10 ▸ hβ, γ, hγ, rfl⟩, 0, h0 2, ?_⟩)
        rw [add_zero, hβγ]
      have hhits := le_card_hits_of_halfWord he2 (Γ := A 1) (b := b) (by omega) hb₁
      obtain ⟨γ, hγ⟩ : (A 1 |>.filter fun γ => b - γ ∈ A 1 + A 1).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨hγ₁, hγ₂⟩ := Finset.mem_filter.mp hγ
      obtain ⟨β, hβ, ζ, hζ, hβζ⟩ := Finset.mem_add.mp hγ₂
      have h₁ := hhalf hβ hne₁
      have h₂ := hhalf hζ hne₁
      have h₃ := hhalf hγ₁ hne₁
      exact hslot₁ (β := β) (γ := ζ) (ζ := γ) (by rw [hβζ, sub_add_cancel]) (by omega)
        (by omega)
  · -- Case 2: `Γ₂ = {0}`.
    push Not at hcase
    have h₀ := hzero hcase
    have hA2 : A 2 = {0} := by
      refine Finset.Subset.antisymm (fun β hβ => ?_) ?_
      · rw [hcase β hβ]
        exact Finset.mem_singleton_self 0
      · exact Finset.singleton_subset_iff.mpr (h0 2)
    rw [Fin.sum_univ_three, hA2, Finset.card_singleton] at hcard
    have hb₁ : (n : ZMod e) ∉ A 1 + A 1 := by
      intro h
      obtain ⟨β, hβ, γ, hγ, hβγ⟩ := Finset.mem_add.mp h
      refine hb (Finset.mem_add.mpr ⟨β + γ, Finset.mem_add.mpr ⟨β, h10 hβ, γ, hγ, rfl⟩, 0,
        h0 2, ?_⟩)
      rw [add_zero, hβγ]
    obtain ⟨hodd₁, heven₁⟩ := halfWordZMod e n (A 1) hb₁
    rcases Nat.even_or_odd e with he2 | he2
    · have := heven₁ he2 (heven he2)
      obtain ⟨k, hk⟩ := he2
      omega
    · have h₁ := hodd₁ he2
      have hhits := le_card_hits_of_halfWord he2 (Γ := A 1) (b := b) (by omega) hb₁
      set M := (A 1).filter fun γ => b - γ ∈ A 1 + A 1
      by_cases hmixed : ∃ γ ∈ M, ∃ β ∈ A 1, ∃ ζ ∈ A 1, γ + β + ζ = b ∧ ¬ (β = γ ∧ ζ = γ)
      · -- A representation with two distinct labels: their fibers are distinct.
        obtain ⟨γ, hγ, β, hβ, ζ, hζ, hsum₃, hmix⟩ := hmixed
        have hγ₁ := (Finset.mem_filter.mp hγ).1
        have hocc {δ : ZMod e} (hδ : δ ∈ A 1) : 0 < (windowFiber S x e (T 1) δ).card := by
          have := hone hδ
          have := hH 1 δ
          omega
        have hsize {u v : ZMod e} (hu : u ∈ A 1) (hv : v ∈ A 1) (huv : u ≠ v) :
            φ < (windowFiber S x e (T 1) u).card + (windowFiber S x e (T 1) v).card := by
          have := hpair hu hv (fun h => huv (eq_of_heq (Sigma.mk.inj h).2))
          have := hH 1 u
          have := hH 1 v
          omega
        by_cases hβγ : β = γ
        · have hζγ : ζ ≠ γ := fun h => hmix ⟨hβγ, h⟩
          exact hslot₁ (β := γ) (γ := ζ) (ζ := β) (by rw [← hsum₃]; abel)
            (hsize hγ₁ hζ (Ne.symm hζγ)) (hocc hβ)
        · exact hslot₁ (β := γ) (γ := β) (ζ := ζ) hsum₃ (hsize hγ₁ hβ (Ne.symm hβγ))
            (hocc hζ)
      · -- Every hit is constant, and two hit labels have triples equal to `b`.
        push Not at hmixed
        obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := Finset.one_lt_card.mp (show 1 < M.card by omega)
        have htriple {γ : ZMod e} (hγ : γ ∈ M) : γ ∈ A 1 ∧ γ + γ + γ = b := by
          obtain ⟨hγA, hγ'⟩ := Finset.mem_filter.mp hγ
          obtain ⟨β, hβ, ζ, hζ, hβζ⟩ := Finset.mem_add.mp hγ'
          have hsum₃ : γ + β + ζ = b := by rw [add_assoc, hβζ, add_sub_cancel]
          obtain ⟨rfl, rfl⟩ := hmixed γ hγ β hβ ζ hζ hsum₃
          exact ⟨hγA, hsum₃⟩
        obtain ⟨hA₁, h₁⟩ := htriple hγ₁
        obtain ⟨hA₂, h₂⟩ := htriple hγ₂
        have hholes := hpair hA₁ hA₂ (fun h => hne (eq_of_heq (Sigma.mk.inj h).2))
        -- One of the two fibers is more than half full.
        obtain ⟨γ, hγA, hγb, hγhalf⟩ : ∃ γ ∈ A 1, γ + γ + γ = b ∧
            φ < 2 * (windowFiber S x e (T 1) γ).card := by
          have := hH 1 γ₁
          have := hH 1 γ₂
          by_cases hhalf : φ < 2 * (windowFiber S x e (T 1) γ₁).card
          · exact ⟨γ₁, hA₁, h₁, hhalf⟩
          · exact ⟨γ₂, hA₂, h₂, by omega⟩
        exact hslot₁ (β := γ) (γ := γ) (ζ := γ) hγb (by omega) (by omega)

/-- **The two-slot rank bound.** Let the slot cutoffs `T n` have limit `s ≥ 0` with
`2 s ≤ 1 + a`, and let the support of their rows modulo `e` be `Γ`. If the holes of these fibers
are at most `N n` with `N n / n → a/e - δ` for some `δ > 0`, then `2 |Γ| < e + 2`, by the
two-slot bound `z(s) ≤ a/2`. -/
theorem two_mul_card_lt_of_holes (hP : StandingProfile U S P a) (ha : 0 < a) {e : ℕ}
    (he : 0 < e) {Γ : Finset (ZMod e)} {T : ℕ → ℕ} {N : ℕ → ℝ} {s δ : ℝ} (hs : 0 ≤ s)
    (hs1 : 2 * s ≤ 1 + a) (hδ : 0 < δ)
    (hev : ∀ᶠ n in U, e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Γ)
    (hR : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n) U
      (𝓝 (windowMass P a s)))
    (hN : Tendsto (fun n => N n / n) U (𝓝 (a / e - δ)))
    (hle : ∀ᶠ n in U,
      (∑ α ∈ Γ, (windowHoles (S n) (leastPositive (S n)) e (T n) α : ℝ)) ≤ N n) :
    2 * Γ.card < e + 2 := by
  have hy := leastPositive_actualPeriod hP ha
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have htwo := twoSlots U S P a _ a hP hy s s hs hs (by linarith)
  have hφlim : Tendsto (fun n => ((leastPositive (S n) / e : ℕ) : ℝ) / n) U (𝓝 (a / e)) := by
    refine (hy.tendsto.div_const (e : ℝ)).congr' ?_
    filter_upwards [hev] with n hn
    rw [Nat.cast_div hn.1 he'.ne']
    ring
  have hslot : Tendsto (fun n =>
      (∑ α ∈ Γ, (windowHoles (S n) (leastPositive (S n)) e (T n) α : ℝ)) / n)
      U (𝓝 (Γ.card * (a / e) - windowMass P a s)) := by
    refine ((hφlim.const_mul (Γ.card : ℝ)).sub hR).congr' ?_
    filter_upwards [hev, hy.mem, hy.tendsto.eventually (lt_mem_nhds ha)] with n hn hyS hyn
    have hy0 : 0 < leastPositive (S n) := by
      have := (div_pos_iff.mp hyn).resolve_right fun h => (Nat.cast_nonneg n).not_gt h.2
      exact_mod_cast this.1
    have h := sum_windowHoles (T := T n) hyS hy0 he hn.1
    rw [hn.2] at h
    rw [h, sub_div, mul_div_assoc]
  have hle' := le_of_tendsto_of_tendsto hslot hN (hle.mono fun n hn =>
    div_le_div_of_nonneg_right hn (Nat.cast_nonneg n))
  have hcardlt : (Γ.card : ℝ) * (a / e) < a / 2 + a / e := by linarith
  have hcardlt' : 2 * (Γ.card : ℝ) < e + 2 := by
    rw [mul_div_assoc', div_lt_iff₀ he'] at hcardlt
    have : 2 * (Γ.card : ℝ) * a < (e + 2) * a := by
      field_simp at hcardlt
      nlinarith
    exact lt_of_mul_lt_mul_right this ha.le
  exact_mod_cast hcardlt'

/-- **Consecutive triple.** On eventual multiples of 420, if `2 a ≤ s`, `3 s - 3 a < 1 + a`,
`4 s - 1 - 7 a < a/2` and `2 s < 1 + a`, the three consecutive least windows below `s` carry at
most `a`. -/
theorem consecutiveTriple (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) {s : ℝ} (h2a : 2 * a ≤ s) (hF2 : 3 * s - 3 * a < 1 + a)
    (hF3 : 4 * s - 1 - 7 * a < a / 2) (hF4 : 2 * s < 1 + a) :
    leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 ≤ a := by
  classical
  by_contra! hgt
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  set y : ℕ → ℕ := fun n => leastPositive (S n)
  set t : Fin 3 → ℝ := ![s, s - a, s - 2 * a] with htdef
  have ht0 : t 0 = s := rfl
  have ht1 : t 1 = s - a := rfl
  have ht2 : t 2 = s - 2 * a := rfl
  have hsumt : ∑ i, t i = 3 * s - 3 * a := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    ring
  obtain ⟨T, hTle, hTlim, hTbud, hTnest, hR⟩ := inwardTrim U S P y a (fun n => n) 1 3 t
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp [htdef] <;> linarith) (by rw [hsumt]; linarith)
  set δ := leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 - a with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : ∑ i, windowMass P a (t i) = a + δ := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    simp only [δ, leastWindow, leastWindowTop, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_mul, one_mul, sub_zero]
    ring
  obtain ⟨e, b, A, θ, he, -, hθ, hev, ⟨-, he8⟩, ⟨h0, hcardA, hsumA, hnest⟩, ⟨hholes, -⟩, -,
    hpure⟩ := saturatedTriple U S P a y a δ t T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [hsumt] at hpure
  rw [sumFinset_three] at hsumA
  have h10 : A 1 ⊆ A 0 := hnest 1 0 (by rw [ht0, ht1]; linarith)
  -- The period of a label, normalized, tends to `a / e`.
  have hφlim : Tendsto (fun n => ((y n / e : ℕ) : ℝ) / n) U (𝓝 (a / e)) := by
    refine (hy.tendsto.div_const (e : ℝ)).congr' ?_
    filter_upwards [hev] with n hn
    rw [Nat.cast_div hn.1 he'.ne']
    ring
  -- Case 2: the two-slot bound limits the rank of the top slot.
  have hzero : (∀ β ∈ A 2, β = 0) → 2 * (A 0).card ≤ e + 1 := by
    intro _
    have := two_mul_card_lt_of_holes hP ha he (T := T 0) (s := s) (by linarith) (by linarith) hδ
      (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 0⟩) (by rw [← ht0]; exact hR 0) hholes
      (Eventually.of_forall fun n => by
        rw [Fin.sum_univ_three]
        have h₁ : (0 : ℝ) ≤ ∑ α ∈ A 1, (windowHoles (S n) (y n) e (T 1 n) α : ℝ) := by positivity
        have h₂ : (0 : ℝ) ≤ ∑ α ∈ A 2, (windowHoles (S n) (y n) e (T 2 n) α : ℝ) := by positivity
        linarith)
    omega
  -- Case 1: purity caps every nonzero slot-2 fiber below half a period.
  set η := 1 - (3 * s - 3 * a) + 2 * a + e * δ with hηdef
  have hcap : ∀ᶠ n in U, 2 * (max 0 ((s - 2 * a - η) * n + θ n) + e) < (y n : ℝ) := by
    have hlim : Tendsto (fun n => (2 * (max 0 ((s - 2 * a - η) * n + θ n) + e)) / n) U
        (𝓝 (2 * (max 0 (s - 2 * a - η + 0) + 0))) := by
      have h₁ : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
      refine ((((tendsto_const_nhds (x := (0 : ℝ))).max
        (tendsto_const_nhds.add hθ)).add h₁).const_mul 2).congr' ?_
      filter_upwards [hl (eventually_gt_atTop 0)] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [mul_div_assoc, add_div, ← max_div_div_right hn'.le, zero_div, add_div,
        mul_div_cancel_right₀ _ hn'.ne']
    have hlt : 2 * (max 0 (s - 2 * a - η + 0) + 0) < a := by
      have heδ : 0 < (e : ℝ) * δ := mul_pos he' hδ
      rw [add_zero, add_zero]
      have : max 0 (s - 2 * a - η) < a / 2 := max_lt (by linarith) (by rw [hηdef]; linarith)
      linarith
    set L := 2 * (max 0 (s - 2 * a - η + 0) + 0)
    filter_upwards [hlim.eventually (gt_mem_nhds (show L < (a + L) / 2 by linarith)),
      hy.tendsto.eventually (lt_mem_nhds (show (a + L) / 2 < a by linarith)),
      hl (eventually_gt_atTop 0)] with n h₁ h₂ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn'] at h₁
    rw [lt_div_iff₀ hn'] at h₂
    linarith
  -- The finite configuration at one good target.
  have hNlim : ∀ᶠ n in U, (∑ i, ∑ α ∈ A i, (windowHoles (S n) (y n) e (T i n) α : ℝ)) <
      ((y n / e : ℕ) : ℝ) := by
    filter_upwards [hholes.eventually (gt_mem_nhds (show a / e - δ < a / e - δ / 2 by linarith)),
      hφlim.eventually (lt_mem_nhds (show a / e - δ / 2 < a / e by linarith)),
      hl (eventually_gt_atTop 0)] with n h₁ h₂ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn'] at h₁
    rw [lt_div_iff₀ hn'] at h₂
    linarith
  have hbud (c : ℝ) (hc : c < 1 + a) : ∀ᶠ n in U, c * n < n + y n := by
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds (show c - 1 < a by linarith)),
      hl (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ hn'] at h
    linarith
  obtain ⟨n, hn⟩ := (hev.and (hy.mem.and (hP.omits.and (h420.and (hpure.and (hcap.and
    (hNlim.and ((hbud (2 * s) hF4).and ((hbud (3 * s - 3 * a) hF2).and
      (hy.tendsto.eventually (lt_mem_nhds ha))))))))))).exists
  obtain ⟨⟨hey, hnb, -, -⟩, hyS, hnS, h420n, hpn, hcn, hNn, hb₀, hb₁, hyn⟩ := hn
  have hy0 : 0 < y n := by
    have := (div_pos_iff.mp hyn).resolve_right fun h => (Nat.cast_nonneg n).not_gt h.2
    exact_mod_cast this.1
  have hT (i : Fin 3) : (T i n : ℝ) ≤ t i * n := hTle i n
  have hT₀ := hT 0
  have hT₁ := hT 1
  have hT₂ := hT 2
  rw [ht0] at hT₀
  rw [ht1] at hT₁
  rw [ht2] at hT₂
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine consecutiveTriple_finite (S := S n) (n := n) (x := y n) (T := fun i => T i n) (A := A)
    hyS hy0 hnS hey he8 (fun _ => ?_) h0 h10 hcardA (fun z => by rw [hsumA, hnb])
    ?_ ?_ ?_ ?_ (fun β hβ hβ0 => ?_) hzero
  · exact (even_iff_two_dvd).mpr ((by norm_num : 2 ∣ 420).trans h420n)
  · have : ((T 0 n + T 0 n : ℕ) : ℝ) < ((n + y n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((3 * T 1 n : ℕ) : ℝ) < ((n + y n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · have : (T 1 n : ℝ) ≤ n := hT₁.trans (by nlinarith)
    exact_mod_cast this
  · exact_mod_cast hNn
  · -- The slot-2 fiber of a nonzero label lies above the purity height.
    have hcount := card_mul_le_of_same_label he (windowFiber (S n) (y n) e (T 2 n) β) β
      (lo := ⌈η * n - θ n⌉₊) (hi := T 2 n) fun z hz => by
        obtain ⟨hzW, hzβ, hzS⟩ := Finset.mem_filter.mp hz
        have hzT := (mem_lastWindow.mp hzW).1
        have hzn : z ≤ n := by
          have : (z : ℝ) ≤ n := (Nat.cast_le.mpr hzT).trans (hT₂.trans (by nlinarith))
          exact_mod_cast this
        exact ⟨Nat.ceil_le.mpr (hpn z hzS hzn (hzβ ▸ hβ0)).le, hzT, hzβ⟩
    have hreal : (e : ℝ) * (windowFiber (S n) (y n) e (T 2 n) β).card ≤
        max 0 ((s - 2 * a - η) * n + θ n) + e := by
      have h₁ : ((e * (windowFiber (S n) (y n) e (T 2 n) β).card : ℕ) : ℝ) ≤
          ((T 2 n - ⌈η * n - θ n⌉₊ : ℕ) : ℝ) + e := by exact_mod_cast hcount
      push_cast at h₁
      have h₂ := natSub_ceil_le (T 2 n) (η * n - θ n)
      have h₃ : max 0 ((T 2 n : ℝ) - (η * n - θ n)) ≤ max 0 ((s - 2 * a - η) * n + θ n) :=
        max_le_max le_rfl (by nlinarith)
      linarith
    have hyφ : (y n : ℝ) = e * ((y n / e : ℕ) : ℝ) := by
      rw [Nat.cast_div hey he'.ne']
      field_simp
    have : (2 * (windowFiber (S n) (y n) e (T 2 n) β).card : ℝ) < ((y n / e : ℕ) : ℝ) := by
      have h := hcn
      rw [hyφ] at h
      nlinarith
    exact_mod_cast this

end Erdos361
