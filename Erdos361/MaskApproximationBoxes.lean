module

public import Erdos361.CyclicRegularity
public import Erdos361.ReflectedMasks

@[expose] public section

namespace Erdos361

/-- Negation acts coordinatewise on the label of a phase box. -/
def boxReflection {β γ : Type*} (s : Equiv.Perm β) (t : Equiv.Perm γ) (d : ℕ) :
    Equiv.Perm (β × (Fin d → γ)) :=
  s.prodCongr (Equiv.piCongrRight fun _ => t)

/-- One bounded list of frequencies both controls every restricted Fourier error
and supports a heavy-cell mask of comparable mass with disjoint reflected cells. -/
theorem exists_regular_reflected_mask {n : ℕ} [NeZero n] {β γ : Type*}
    [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (π : ZMod n → β) (bins : ZMod n → ZMod n → γ) (center : γ → ℂ)
    (hcenter : ∀ b, ‖center b‖ ≤ 1) {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (hbins : ∀ r x, ‖ZMod.stdAddChar (-(x * r)) - center (bins r x)‖ ≤ η / 4)
    (hzero : ∀ x, bins 0 x = bins 0 0)
    (s : Equiv.Perm β) (t : Equiv.Perm γ) (hs : Function.Involutive s)
    (ht : Function.Involutive t) (hπ : ∀ x, π (-x) = s (π x))
    (hneg : ∀ r x, bins r (-x) = t (bins r x))
    (eligible : Finset β) (hfree : ∀ i ∈ eligible, s i ≠ i)
    (A : Finset (ZMod n)) (hA : ∀ x ∈ A, π x ∈ eligible)
    (havoid : ∀ x ∈ A, -x ∉ A) :
    ∃ (ξ : Fin ⌈4 / η^2⌉₊ → ZMod n) (M : Finset (β × (Fin ⌈4 / η^2⌉₊ → γ))),
      (∀ p ∈ M, p.1 ∈ eligible) ∧
      (∀ p ∈ M, boxReflection s t _ p ∉ M) ∧
      (let ρ := fun x => (π x, fun i => bins (ξ i) x)
       let B := Finset.univ.filter fun x => ρ x ∈ M
       let f := fun x => if x ∈ A then (1 : ℝ) else 0
       (∀ x ∈ B, -x ∉ B) ∧ (A.card : ℝ) ≤ B.card + θ * n ∧
       (∀ x, (if x ∈ B then (1 : ℝ) else 0) ≤ cellMean ρ f x / θ) ∧
       ∀ b r, ‖fourierCoeff (restrictToLabel π b f - restrictToLabel π b (cellMean ρ f)) r‖ ≤ η) := by
  classical
  let d := ⌈4 / η^2⌉₊
  let f := fun x => if x ∈ A then (1 : ℝ) else 0
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := by
    by_cases h : x ∈ A <;> simp [f, h]
  obtain ⟨ξ, hξ⟩ := exists_cyclic_regular_dim π bins center hcenter hη hbins hzero f hf
  let ρ (x) := (π x, fun i => bins (ξ i) x)
  let reflect := boxReflection s t d
  have hreflect : Function.Involutive reflect := by
    intro p
    apply Prod.ext (hs p.1)
    exact funext fun i => ht (p.2 i)
  have hequiv (x) : ρ (-x) = reflect (ρ x) :=
    Prod.ext (hπ x) (funext fun i => hneg (ξ i) x)
  let boxes := (Finset.univ : Finset (β × (Fin d → γ))).filter fun p => p.1 ∈ eligible
  have hbox (p) (hp : p ∈ boxes) : reflect p ≠ p :=
    fun heq => hfree p.1 (Finset.mem_filter.mp hp).2 (congrArg Prod.fst heq)
  let negation : Equiv.Perm (ZMod n) := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  obtain ⟨M, hsub, hsep, hB, hsize, hdom⟩ :=
    round_reflected_cells ρ negation reflect hreflect hequiv boxes hbox A havoid hθ
  have hex : A.filter (fun x => ρ x ∉ boxes) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxA, hxbox⟩ := Finset.mem_filter.mp hx
    exact hxbox (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA x hxA⟩)
  refine ⟨ξ, M, fun p hp => (Finset.mem_filter.mp (hsub hp)).2, hsep, hB, ?_, hdom, hξ⟩
  simpa only [hex, Finset.card_empty, Nat.cast_zero, add_zero, ZMod.card] using hsize

end Erdos361
